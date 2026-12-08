//! Step 13: liquidity, proved. `ausweg prove` writes a Halmos proof for an
//! ERC-4626 vault and runs it with the integer back end (`smt.rs`).
//!
//! The proof is an induction over a world of three users, alice, bob and
//! carol, the same world the fuzz harness drives:
//! - init: a fresh deployment satisfies the invariant;
//! - keeps: from any state that satisfies it, every state-changing call, by any
//!   user with any arguments, leads to a state that satisfies it;
//! - exit: from any state that satisfies it, each user can redeem every share
//!   they hold, with none left, and withdraw what `maxWithdraw` quotes, and gets
//!   what the previews promise. A preview or max view that reverts is a failure.
//!
//! All three proved means: from every reachable state, every user can get out.
//!
//! The invariant: the users (and any address the constructor takes, such as a
//! fee treasury) hold all the shares and all the asset tokens; the asset's
//! supply stays at or below 2^96; and the share price is at least 1, that is
//! `totalAssets() >= totalSupply()`.

use crate::abi::{Abi, Item, Param};
use crate::baseline::{Sandbox, Target};
use crate::forge::{Forge, TestResult};
use crate::mutate;
use crate::plan::{self, CtorValue};
use crate::scaffold;
use anyhow::{Context, Result, bail};
use serde::Serialize;
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub struct ProveOptions {
    pub halmos: String,
    pub forge_bin: String,
    /// Seconds the solver may spend on one query.
    pub solver_timeout: u64,
    /// Include "share price >= 1" in the invariant.
    pub price: bool,
    /// Limit every unsigned integer argument to 2^128.
    pub bound_amounts: bool,
    pub mutation: bool,
    pub max_mutants: usize,
    /// `halmos --loop`: how far loops are unrolled. A check whose paths were
    /// cut at the bound is reported as incomplete, not proved.
    pub loop_bound: Option<u32>,
    /// Which of the integer rewrite's answers to check against the original
    /// bit-vector query (Step 17).
    pub check: crate::smt::CheckMode,
    /// Seconds all the checks of one answer may take together, within the
    /// query's own time (`--check-timeout`).
    pub check_timeout: u64,
}

#[derive(Debug, Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Proved,
    Counterexample,
    Timeout,
    /// Every path was cut by an assumption or reverted: nothing was checked.
    Vacuous,
    /// Halmos passed the check without saying it explored every path: it cut
    /// paths at the loop unrolling bound (`--loop`), or its result leaves the
    /// count of such cuts out. Not a proof.
    Incomplete,
    Error,
}

#[derive(Debug, Serialize, Clone)]
pub struct Check {
    pub name: String,
    pub verdict: Verdict,
    pub seconds: f64,
    pub paths: u64,
    /// Named values of the first counterexample, e.g. ("i", "bob").
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub counterexample: Vec<(String, String)>,
    /// Why an `incomplete` check is not a proof.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incomplete: Option<String>,
    /// For a counterexample: where its state starts. Only `check_init`
    /// starts at deployment; every other witness is a state the solver chose
    /// within the check's starting constraint, not shown reachable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<String>,
}

/// Where a counterexample to `name` starts, for ausweg's own proofs.
pub(crate) fn witness_start(name: &str, async_vault: bool) -> String {
    if name == "check_init" {
        "deployment".to_string()
    } else if async_vault && name.starts_with("check_fair_") {
        "a state with the shares accounted for; not shown reachable from deployment".to_string()
    } else {
        "a state that satisfies the invariant; not shown reachable from deployment".to_string()
    }
}

#[derive(Debug, Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum ProofOutcome {
    /// A check proved on clean code has a counterexample on the mutant.
    Caught,
    /// No counterexample, but a check proved on clean code timed out.
    Unknown,
    Survived,
    Invalid,
}

#[derive(Debug, Serialize)]
pub struct ProofMutant {
    pub line: usize,
    pub change: String,
    pub outcome: ProofOutcome,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub caught_by: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub timed_out: Vec<String>,
}

#[derive(Debug, Serialize)]
pub struct ProofMutation {
    pub mutants: usize,
    pub caught: usize,
    pub unknown: usize,
    pub survived: usize,
    pub invalid: usize,
    /// caught / valid mutants.
    pub kill_rate: Option<f64>,
    pub detail: Vec<ProofMutant>,
}

#[derive(Debug, Serialize)]
pub struct ProveReport {
    pub contract: String,
    pub test_file: String,
    /// Addresses the invariant counts as holders, besides the three users.
    pub other_holders: Vec<String>,
    /// The constructor argument taken as the asset because the vault's
    /// asset() returned it, deployed with a mock token at each address
    /// argument; set only when the arguments' names and types did not settle it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub asset_argument: Option<String>,
    pub price_at_least_one: bool,
    /// Amount arguments limited to 2^128 (`--bound-amounts`).
    pub amounts_bounded: bool,
    /// For an ERC-7540 vault: how a request becomes claimable, and what the
    /// probe saw the vault do with one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exit: Option<AsyncExit>,
    /// State-changing functions the model leaves out on purpose, with why.
    pub left_out: Vec<String>,
    /// State-changing entry points with no full keeps check; any of them
    /// withholds liquidity_proved.
    pub unchecked: Vec<Unchecked>,
    pub checks: Vec<Check>,
    /// ERC-4626: each exit property on its own (full redemption, redemption at
    /// maxRedeem, withdrawal at maxWithdraw).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub properties: Vec<Property>,
    /// Every check proved, a result for every obligation, and a keeps check for
    /// every state-changing entry point; as in 0.6, except that an incomplete
    /// check now counts as not proved. For ERC-7540 this is the verdict.
    pub liquidity_proved: bool,
    /// Why liquidity_proved is false: checks not proved, obligations with no
    /// result, entry points with no keeps check.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub withheld: Vec<String>,
    /// ERC-4626 only: the full-exit verdict, that is init, every keeps check
    /// and full redemption proved, with every entry point checked. Unlike
    /// liquidity_proved it leaves out the two advertised-limit checks, so it
    /// can be true while `exit withdraw` fails.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub full_exit_proved: Option<bool>,
    /// Why full_exit_proved is false.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub full_exit_withheld: Vec<String>,
    /// Step 17: how many of the integer rewrite's answers were checked
    /// against the original query, and what the checks found. The verdicts
    /// above do not depend on it: a contradicted answer is replaced before
    /// Halmos sees it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rewrite_check: Option<crate::smt::RewriteCheck>,
    pub seconds: f64,
    pub mutation: Option<ProofMutation>,
}

/// Functions the proof needs on the vault.
const NEEDED: [&str; 13] = [
    "asset",
    "totalAssets",
    "totalSupply",
    "balanceOf",
    "deposit",
    "mint",
    "withdraw",
    "redeem",
    "maxRedeem",
    "maxWithdraw",
    "previewRedeem",
    "previewWithdraw",
    "transfer",
];

/// Calls the model leaves out, and why: a signed call changes allowances,
/// which the invariant does not mention.
const SKIP: &[(&str, &str)] = &[("permit", "needs a signature")];

/// A state-changing entry point the proof has no keeps check for, and why.
/// The induction needs one for every transition, so any of these withholds
/// "liquidity: proved".
#[derive(Debug, Serialize, Clone, PartialEq, Eq)]
pub struct Unchecked {
    pub function: String,
    pub reason: String,
}

/// `sweep(address[])`, `setFees(FeeConfig)`: a function's name and argument types.
pub(crate) fn short_signature(item: &Item) -> String {
    let tys: Vec<String> = item.inputs.iter().map(display_type).collect();
    format!("{}({})", item.name, tys.join(", "))
}

/// A parameter's declared type, without `contract `/`struct `/`enum ` or the
/// declaring contract: `struct Vault.FeeConfig[]` -> `FeeConfig[]`.
fn display_type(p: &Param) -> String {
    let t = if p.internal_type.is_empty() {
        p.ty.as_str()
    } else {
        p.internal_type.as_str()
    };
    let t = ["contract ", "struct ", "enum "]
        .iter()
        .find_map(|pre| t.strip_prefix(pre))
        .unwrap_or(t);
    t.rsplit('.').next().unwrap_or(t).to_string()
}

/// Why the proof cannot call `item`, if it cannot: an argument it has no way
/// to fill in.
pub(crate) fn no_check_reason(item: &Item) -> Option<String> {
    let odd: Vec<String> = item
        .inputs
        .iter()
        .filter(|p| !p.is_supported())
        .map(display_type)
        .collect();
    if odd.is_empty() {
        None
    } else {
        Some(format!(
            "takes {}, which the proof cannot fill in",
            odd.join(" and ")
        ))
    }
}

/// Sorts the vault's state-changing functions into what the model leaves out
/// (`skip`, with reasons), and what gets no full check: an argument the proof
/// cannot fill in, ether a payable call is never sent, and a fallback or
/// receive function, which runs on calls no check makes. `checked` says
/// whether a function got its checks.
pub(crate) fn coverage(
    abi: &Abi,
    skip: &[(&str, &str)],
    checked: &dyn Fn(&Item) -> bool,
) -> (Vec<String>, Vec<Unchecked>) {
    let mut left_out = Vec::new();
    let mut unchecked = Vec::new();
    for item in abi.mutating() {
        if let Some((_, why)) = skip.iter().find(|(n, _)| *n == item.name) {
            let entry = format!("{} ({why})", item.name);
            if !left_out.contains(&entry) {
                left_out.push(entry);
            }
        } else if !checked(item) {
            unchecked.push(Unchecked {
                function: short_signature(item),
                reason: no_check_reason(item)
                    .unwrap_or_else(|| "the proof does not call it".to_string()),
            });
        } else if item.mutability == "payable" {
            unchecked.push(Unchecked {
                function: short_signature(item),
                reason: "payable, and its check sends no ether".to_string(),
            });
        }
    }
    for item in &abi.items {
        let reason = match item.kind.as_str() {
            "fallback" => "runs on any call the ABI does not name",
            "receive" => "runs on plain ether transfers",
            _ => continue,
        };
        unchecked.push(Unchecked {
            function: format!("{}()", item.kind),
            reason: reason.to_string(),
        });
    }
    (left_out, unchecked)
}

pub fn supports(abi: &Abi) -> Result<()> {
    let missing: Vec<&str> = NEEDED
        .iter()
        .copied()
        .filter(|n| !abi.items.iter().any(|i| i.is_function() && i.name == *n))
        .collect();
    if !missing.is_empty() {
        bail!(
            "not an ERC-4626 vault ausweg can prove: missing {}",
            missing.join(", ")
        );
    }
    Ok(())
}

const RESERVED: &[&str] = &[
    "target", "asset", "alice", "bob", "carol", "svm", "vm", "CAP", "PRICE", "callerI", "u", "i",
];

pub(crate) fn ident(name: &str, fallback: String, taken: &[String]) -> String {
    let n = name.trim_matches('_');
    let ok = !n.is_empty()
        && n.starts_with(|c: char| c.is_ascii_alphabetic())
        && n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !RESERVED.contains(&n)
        && !taken.iter().any(|t| t == n);
    if ok { n.to_string() } else { fallback }
}

pub(crate) fn typed(p: &Param, address_expr: &str) -> String {
    match p.contract_type() {
        Some(c) => format!("{c}({address_expr})"),
        None => address_expr.to_string(),
    }
}

/// The proof file, its check names, and the addresses counted as holders
/// besides the users.
pub struct Proof {
    pub source: String,
    pub checks: Vec<String>,
    /// State-changing functions the model leaves out on purpose, with why.
    pub left_out: Vec<String>,
    /// State-changing entry points with no full keeps check.
    pub unchecked: Vec<Unchecked>,
    pub other_holders: Vec<String>,
    /// For an ERC-7540 vault: how a request becomes claimable, and what the
    /// probe saw the vault do with one.
    pub exit: Option<AsyncExit>,
    /// The constructor argument taken as the asset because asset() returned
    /// it, when its name and type did not settle it.
    pub asset_argument: Option<String>,
}

#[derive(Debug, Serialize, Clone)]
pub struct AsyncExit {
    pub progress: crate::asyncproof::Progress,
    pub style: crate::asyncproof::Style,
    /// The vault's running totals and price rule, as the probe read them.
    pub learned: crate::asyncproof::Learned,
}

fn keeps_check(item: &Item, name: &str, bound: bool) -> Option<String> {
    let mut params = vec!["uint256 callerI".to_string()];
    let mut assumes = vec!["callerI < 3".to_string()];
    let mut args = Vec::new();
    let mut taken: Vec<String> = Vec::new();
    for (i, p) in item.inputs.iter().enumerate() {
        if !p.is_supported() {
            return None;
        }
        let n = ident(&p.name, format!("a{i}"), &taken);
        taken.push(n.clone());
        if p.is_address() {
            params.push(format!("uint256 {n}I"));
            assumes.push(format!("{n}I < 3"));
            args.push(typed(p, &format!("_user({n}I)")));
        } else {
            params.push(format!("{} {n}", p.ty));
            if bound && p.ty.starts_with("uint") {
                assumes.push(format!("{n} <= MAX_AMOUNT"));
            }
            args.push(n);
        }
    }
    Some(format!(
        "    /// {sig}: keeps the invariant, for any caller and arguments.\n    function {name}({params}) public {{\n        vm.assume({assumes});\n        vm.assume(_inv());\n        _witness();\n        vm.prank(_user(callerI));\n        try target.{f}({args}) {{\n            assert(_holds());\n        }} catch {{}}\n    }}\n",
        sig = item.signature(),
        params = params.join(", "),
        assumes = assumes.join(" && "),
        f = item.name,
        args = args.join(", "),
    ))
}

/// The constructor's arguments in the proof's deployment, and the fixed
/// addresses made for its non-token address parameters (a fee treasury).
/// The asset is the argument the asset probe found (`abi.asset_arg`) or,
/// with no probe, the one its name or type marks as a token.
pub(crate) fn ctor_args(abi: &Abi) -> Result<(String, Vec<String>)> {
    let params = abi.constructor();
    let mut ctor = Vec::new();
    let mut passive: Vec<String> = Vec::new();
    let mut tokens = 0;
    for (i, p) in params.iter().enumerate() {
        let v = match abi.asset_arg {
            Some(a) if p.is_address() && i == a => CtorValue::MockToken,
            Some(_) if p.is_address() => CtorValue::NewAddress,
            _ => plan::default_ctor_value(i, p).with_context(|| {
                format!("constructor parameter {} ({}) has no default", p.name, p.ty)
            })?,
        };
        ctor.push(match v {
            CtorValue::MockToken => {
                tokens += 1;
                if tokens > 1 {
                    bail!("the proof supports one asset token; the constructor takes more");
                }
                typed(p, "address(asset)")
            }
            CtorValue::User => typed(p, "alice"),
            CtorValue::NewAddress => {
                let n = ident(&p.name, format!("holder{i}"), &passive);
                passive.push(n.clone());
                typed(p, &n)
            }
            CtorValue::Number(n) => n,
            CtorValue::Bool(b) => b.to_string(),
            CtorValue::Str(s) => str_literal(&s),
        });
    }
    if tokens == 0 {
        bail!("no constructor parameter takes the asset token");
    }
    Ok((ctor.join(", "), passive))
}

/// A constructor's string argument as Solidity source, kept to letters,
/// digits and spaces.
fn str_literal(s: &str) -> String {
    format!(
        "\"{}\"",
        s.chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == ' ')
            .collect::<String>()
    )
}

/// How many constructor arguments the name rule takes as the asset: an
/// address argument named for a token (asset, token, underlying), or a first
/// argument typed as a contract.
fn named_assets(abi: &Abi) -> usize {
    abi.constructor()
        .iter()
        .enumerate()
        .filter(|(i, p)| matches!(plan::default_ctor_value(*i, p), Some(CtorValue::MockToken)))
        .count()
}

/// Test names in the asset probe: `test_asset_is_<i>` passes when the vault's
/// `asset()` returns constructor argument i.
const ASSET_PROBE_TEST: &str = "test_asset_is_";

pub(crate) fn asset_probe_file(contract: &str) -> String {
    format!("{contract}.asset.t.sol")
}

/// A forge test that deploys the vault with a mock token of its own at every
/// address argument, and every other argument as the proof sets it, then
/// asks `asset()`: `test_asset_is_<i>` passes for the argument whose token
/// comes back. Err says why there is no probe to run.
pub(crate) fn asset_probe_source(
    contract: &str,
    import_path: &str,
    abi: &Abi,
) -> std::result::Result<String, String> {
    let mut decls = String::new();
    let mut deploys = String::new();
    let mut tests = String::new();
    let mut args = Vec::new();
    for (i, p) in abi.constructor().iter().enumerate() {
        if p.is_address() {
            decls.push_str(&format!("    AuswegToken internal m{i};\n"));
            deploys.push_str(&format!("        m{i} = new AuswegToken();\n"));
            args.push(typed(p, &format!("address(m{i})")));
            tests.push_str(&format!(
                "\n    function {ASSET_PROBE_TEST}{i}() public {{\n        assertEq(address(target.asset()), address(m{i}));\n    }}\n"
            ));
            continue;
        }
        args.push(match plan::default_ctor_value(i, p) {
            Some(CtorValue::Number(n)) => n,
            Some(CtorValue::Bool(b)) => b.to_string(),
            Some(CtorValue::Str(s)) => str_literal(&s),
            _ => {
                return Err(format!(
                    "ausweg has no value for constructor parameter {} ({})",
                    p.name, p.ty
                ));
            }
        });
    }
    if tests.is_empty() {
        return Err("the constructor takes no address".to_string());
    }
    Ok(format!(
        r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Written by ausweg: which constructor argument {contract} takes as its asset.
// Each address argument gets a mock token of its own, and the test that passes
// names the argument whose token asset() returns. ausweg deletes this file
// once it has read the result.

import {{Test}} from "forge-std/Test.sol";
import "{import_path}";
import {{AuswegToken}} from "./{token_file}";

contract {contract}AssetProbe is Test {{
{decls}    {contract} internal target;

    function setUp() public {{
{deploys}        target = new {contract}({args});
    }}
{tests}}}
"#,
        token_file = scaffold::TOKEN_FILE,
        args = args.join(", "),
    ))
}

/// The argument whose token `asset()` returned, from the probe's result;
/// Err says why the probe did not tell.
fn probed_asset(r: &TestResult) -> std::result::Result<usize, String> {
    let passed: Vec<usize> = r
        .passed
        .iter()
        .filter_map(|t| t.strip_prefix(ASSET_PROBE_TEST)?.parse().ok())
        .collect();
    if let [i] = passed[..] {
        return Ok(i);
    }
    if !r.ran {
        return Err(format!(
            "the probe did not compile or run:\n{}",
            log_tail(&r.output)
        ));
    }
    if let Some(f) = r.failed.iter().find(|f| f.name == "setUp") {
        return Err(format!(
            "the vault did not deploy with a mock token at each address argument ({})",
            f.reason
        ));
    }
    let why = r.failed.first().map(|f| f.reason.as_str()).unwrap_or("");
    Err(format!(
        "asset() returned none of the constructor's address arguments ({why})"
    ))
}

/// Settles which constructor argument is the asset when the name rule does
/// not pick exactly one, as with LoopFi's `address _liquidityPool`: deploys
/// the vault in a forge test with a mock token at every address argument and
/// takes the one `asset()` returns. Returns that argument, for the report.
fn find_asset(
    repo: &Path,
    forge: &dyn Forge,
    contract: &str,
    import_path: &str,
    abi: &mut Abi,
) -> Result<Option<String>> {
    if named_assets(abi) == 1 {
        return Ok(None);
    }
    let found = match asset_probe_source(contract, import_path, abi) {
        Err(why) => Err(why),
        Ok(source) => {
            let rel = PathBuf::from("test/generated").join(asset_probe_file(contract));
            fs::write(repo.join(&rel), source)?;
            // Built as Halmos builds, or Halmos would compile everything again.
            let result = forge.test_with_halmos_build(repo, &rel.display().to_string());
            // Halmos builds every file in the project: the probe must not stay.
            let _ = fs::remove_file(repo.join(&rel));
            probed_asset(&result?)
        }
    };
    match found {
        Ok(i) => {
            abi.asset_arg = Some(i);
            let name = &abi.constructor()[i].name;
            let label = if name.is_empty() {
                format!("argument {i}")
            } else {
                format!("{name} (argument {i})")
            };
            eprintln!(
                "note: deployed with a mock token at each address argument, the vault's asset() \
                 returned {label}; the proof takes it as the asset"
            );
            Ok(Some(label))
        }
        Err(why) => match ctor_args(abi) {
            Ok(_) => Ok(None),
            Err(e) => bail!("{e}, and deploying the vault did not settle it: {why}"),
        },
    }
}

pub fn render(
    contract: &str,
    import_path: &str,
    abi: &Abi,
    price: bool,
    bound: bool,
) -> Result<Proof> {
    let (ctor, passive) = ctor_args(abi)?;
    let c = contract;

    let passive_decls: String = passive
        .iter()
        .enumerate()
        // A fixed address: Halmos models `makeAddr` as an unknown function, so
        // the solver could make a treasury equal to a user.
        .map(|(k, n)| {
            format!(
                "    address internal constant {n} = address(0x{:X});\n",
                0x7EA50 + k
            )
        })
        .collect();
    let mut token_holders = vec!["alice", "bob", "carol", "address(target)"];
    token_holders.extend(passive.iter().map(String::as_str));
    let mut share_holders = vec!["alice", "bob", "carol"];
    share_holders.extend(passive.iter().map(String::as_str));
    // Three locals however many holders there are. One per holder's balance
    // put Concrete's ProtectStrategy (pilot 1), with four constructor
    // addresses, at 16: past what solc's code generator reaches without via-IR.
    let mut inv = String::from(
        "        uint256 supply = asset.totalSupply();\n        if (supply > CAP) return false;\n        uint256 b;\n        uint256 held;\n",
    );
    for (token, total, holders) in [
        ("asset", "supply", &token_holders),
        ("target", "target.totalSupply()", &share_holders),
    ] {
        for (k, h) in holders.iter().enumerate() {
            let add = if k == 0 { "held = b" } else { "held += b" };
            inv.push_str(&format!(
                "        b = {token}.balanceOf({h});\n        if (b > CAP) return false;\n        {add};\n"
            ));
        }
        inv.push_str(&format!("        if (held != {total}) return false;\n"));
    }
    if price {
        inv.push_str("        if (target.totalAssets() < target.totalSupply()) return false;\n");
    }
    inv.push_str("        return true;\n");

    let mut checks = vec!["check_init".to_string()];
    let mut keeps = String::new();
    let mut got: Vec<String> = Vec::new();
    for item in abi.mutating() {
        if SKIP.iter().any(|(n, _)| *n == item.name) {
            continue;
        }
        let base = format!("check_keeps_{}", item.name);
        let mut name = base.clone();
        let mut k = 2;
        while checks.contains(&name) {
            name = format!("{base}_{k}");
            k += 1;
        }
        if let Some(f) = keeps_check(item, &name, bound) {
            keeps.push_str(&f);
            keeps.push('\n');
            checks.push(name);
            got.push(short_signature(item));
        }
    }
    let (left_out, unchecked) = coverage(abi, SKIP, &|item| got.contains(&short_signature(item)));
    for n in [
        "check_keeps_asset_transfer",
        "check_keeps_asset_transferFrom",
        "check_keeps_asset_approve",
        "check_keeps_asset_mint",
        "check_exit_redeem",
        "check_exit_max_redeem",
        "check_exit_withdraw",
    ] {
        checks.push(n.to_string());
    }

    let price_const = if price { "true" } else { "false" };
    let amount_bound = |v: &str| {
        if bound {
            format!(" && {v} <= MAX_AMOUNT")
        } else {
            String::new()
        }
    };
    let (b_transfer, b_from, b_approve) = (
        amount_bound("amount"),
        amount_bound("amount"),
        amount_bound("amount"),
    );
    let source = format!(
        r#"// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

// Written by ausweg (Step 13): a Halmos proof that every user can always get out.
// Run with `ausweg prove`, which gives Halmos ausweg's integer solver back end.
//
// World: three users (alice, bob, carol) act; {others}.
// Invariant (_inv): the users{and_others} hold every share and every asset
// token, the vault holding its own assets; the asset's supply is at most 2^96;
// {price_line}{amounts_line}
//
// check_init: a fresh deployment satisfies the invariant.
// check_keeps_*: every state-changing call keeps it, for any caller and arguments.
// check_exit_redeem: from any state that satisfies it, each user with shares
// redeems all of them in one call. check_exit_max_redeem and
// check_exit_withdraw: each user redeems what maxRedeem quotes, and withdraws
// what maxWithdraw quotes, when the quote is positive. A preview or max view
// that reverts fails the check.

import {{Test}} from "forge-std/Test.sol";
import "{import_path}";
import {{AuswegToken}} from "./{token_file}";

interface AuswegSVM {{
    function enableSymbolicStorage(address) external;
    function createUint256(string memory) external returns (uint256);
}}

contract {c}Proof is Test {{
    AuswegSVM internal constant svm = AuswegSVM(address(uint160(uint256(keccak256("svm cheat code")))));
    uint256 internal constant CAP = 2 ** 96;
    // Amount arguments are limited to this with --bound-amounts.
    uint256 internal constant MAX_AMOUNT = 2 ** 128;
    bool internal constant PRICE = {price_const};
    address internal constant alice = address(0xA11CE);
    address internal constant bob = address(0xB0B);
    address internal constant carol = address(0xCA201);
{passive_decls}    AuswegToken internal asset;
    {c} internal target;

    // Any state at all: Halmos makes every storage slot of both contracts symbolic.
    function setUp() public {{
        asset = new AuswegToken();
        target = new {c}({ctor});
        svm.enableSymbolicStorage(address(asset));
        svm.enableSymbolicStorage(address(target));
    }}

    function _user(uint256 i) internal pure returns (address) {{
        return i == 0 ? alice : i == 1 ? bob : carol;
    }}

    function _holder(uint256 i) internal view returns (address) {{
        return i < 3 ? _user(i) : address(target);
    }}

    function _inv() internal view returns (bool) {{
{inv}    }}

    /// The invariant, called from outside so that a revert can be caught.
    function auswegInvariant() external view returns (bool) {{
        return _inv();
    }}

    /// Whether the invariant holds after a call. A view that reverts counts
    /// as breaking it: Halmos drops a path that reverts.
    function _holds() internal view returns (bool) {{
        try this.auswegInvariant() returns (bool ok) {{
            return ok;
        }} catch {{
            return false;
        }}
    }}

    // Names for a counterexample's numbers.
    function _witness() internal {{
        vm.assume(target.totalSupply() == svm.createUint256("totalSupply"));
        vm.assume(target.totalAssets() == svm.createUint256("totalAssets"));
    }}

    function check_init() public {{
        asset = new AuswegToken();
        target = new {c}({ctor});
        assert(_holds());
    }}

{keeps}    /// The asset token moves between holders, the vault included: a donation.
    function check_keeps_asset_transfer(uint256 callerI, uint256 toI, uint256 amount) public {{
        vm.assume(callerI < 3 && toI < 4{b_transfer});
        vm.assume(_inv());
        _witness();
        vm.prank(_user(callerI));
        asset.transfer(_holder(toI), amount);
        assert(_holds());
    }}

    function check_keeps_asset_transferFrom(uint256 callerI, uint256 fromI, uint256 toI, uint256 amount) public {{
        vm.assume(callerI < 3 && fromI < 3 && toI < 4{b_from});
        vm.assume(_inv());
        _witness();
        vm.prank(_user(callerI));
        asset.transferFrom(_user(fromI), _holder(toI), amount);
        assert(_holds());
    }}

    function check_keeps_asset_approve(uint256 callerI, uint256 spenderI, uint256 amount) public {{
        vm.assume(callerI < 3 && spenderI < 4{b_approve});
        vm.assume(_inv());
        vm.prank(_user(callerI));
        asset.approve(_holder(spenderI), amount);
        assert(_holds());
    }}

    /// New asset tokens, to a user or to the vault (yield), up to the supply cap.
    function check_keeps_asset_mint(uint256 toI, uint256 amount) public {{
        vm.assume(toI < 4);
        vm.assume(_inv());
        _witness();
        vm.assume(amount <= CAP && asset.totalSupply() + amount <= CAP);
        asset.mint(_holder(toI), amount);
        assert(_holds());
    }}

    /// From any state that satisfies the invariant, user i redeems every share
    /// they hold, not just what maxRedeem quotes, and keeps none.
    function check_exit_redeem(uint256 i) public {{
        vm.assume(i < 3);
        address u = _user(i);
        vm.assume(_inv());
        _witness();
        uint256 shares = target.balanceOf(u);
        vm.assume(shares == svm.createUint256("userShares"));
        vm.assume(shares > 0);
        // A revert here would drop the state from the check: count it as a failure.
        uint256 promised;
        try target.previewRedeem(shares) returns (uint256 p) {{
            promised = p;
        }} catch {{
            assert(false);
        }}
        uint256 before = asset.balanceOf(u);
        vm.prank(u);
        try target.redeem(shares, u, u) returns (uint256 paid) {{
            assert(paid >= promised);
            assert(asset.balanceOf(u) == before + paid);
            assert(target.balanceOf(u) == 0);
        }} catch {{
            assert(false);
        }}
    }}

    /// From any state that satisfies the invariant, user i redeems what
    /// maxRedeem quotes, when the quote is positive: the advertised limit is
    /// honored. It may be less than the balance; a quote of 0 promises nothing.
    function check_exit_max_redeem(uint256 i) public {{
        vm.assume(i < 3);
        address u = _user(i);
        vm.assume(_inv());
        _witness();
        uint256 held = target.balanceOf(u);
        vm.assume(held == svm.createUint256("userShares"));
        uint256 shares;
        try target.maxRedeem(u) returns (uint256 m) {{
            shares = m;
        }} catch {{
            assert(false);
        }}
        vm.assume(shares > 0);
        uint256 promised;
        try target.previewRedeem(shares) returns (uint256 p) {{
            promised = p;
        }} catch {{
            assert(false);
        }}
        uint256 before = asset.balanceOf(u);
        vm.prank(u);
        try target.redeem(shares, u, u) returns (uint256 paid) {{
            assert(paid >= promised);
            assert(asset.balanceOf(u) == before + paid);
            assert(target.balanceOf(u) + shares == held);
        }} catch {{
            assert(false);
        }}
    }}

    /// From any state that satisfies the invariant, user i withdraws what
    /// maxWithdraw quotes.
    function check_exit_withdraw(uint256 i) public {{
        vm.assume(i < 3);
        address u = _user(i);
        vm.assume(_inv());
        _witness();
        vm.assume(target.balanceOf(u) == svm.createUint256("userShares"));
        uint256 assets;
        try target.maxWithdraw(u) returns (uint256 a) {{
            assets = a;
        }} catch {{
            assert(false);
        }}
        vm.assume(assets > 0);
        uint256 cost;
        try target.previewWithdraw(assets) returns (uint256 c) {{
            cost = c;
        }} catch {{
            assert(false);
        }}
        uint256 sharesBefore = target.balanceOf(u);
        uint256 before = asset.balanceOf(u);
        vm.prank(u);
        try target.withdraw(assets, u, u) returns (uint256 burned) {{
            assert(burned <= cost);
            assert(target.balanceOf(u) + burned == sharesBefore);
            assert(asset.balanceOf(u) == before + assets);
        }} catch {{
            assert(false);
        }}
    }}
}}
"#,
        others = if passive.is_empty() {
            "nobody else holds anything".to_string()
        } else {
            format!("{} only receives", passive.join(", "))
        },
        and_others = if passive.is_empty() {
            String::new()
        } else {
            format!(" and {}", passive.join(", "))
        },
        price_line = if price {
            "and the share price is at least 1: totalAssets() >= totalSupply()."
        } else {
            "the share price is not constrained (--no-price)."
        },
        token_file = scaffold::TOKEN_FILE,
        amounts_line = if bound {
            "\n// Amount arguments are at most 2^128 (--bound-amounts)."
        } else {
            ""
        },
    );
    Ok(Proof {
        source,
        checks,
        left_out,
        unchecked,
        other_holders: passive,
        exit: None,
        asset_argument: None,
    })
}

/// The ERC-4626 exit properties: each has its own check and is reported on its
/// own. The full-exit verdict rests on the first.
pub const EXIT_PROPERTIES: [(&str, &str); 3] = [
    (
        "check_exit_redeem",
        "full redemption (the whole balance, in one call)",
    ),
    (
        "check_exit_max_redeem",
        "redemption at a positive maxRedeem quote",
    ),
    (
        "check_exit_withdraw",
        "withdrawal at a positive maxWithdraw quote",
    ),
];

/// Why a verdict is withheld; empty when it holds. The verdict needs every
/// check `part` picks out to be proved, every obligation the proof wrote to
/// have a result, and a keeps check for every state-changing entry point.
pub(crate) fn withheld(
    checks: &[Check],
    proof: &Proof,
    part: &dyn Fn(&str) -> bool,
) -> Vec<String> {
    let mut why = Vec::new();
    if checks.is_empty() {
        why.push("Halmos reported no checks".to_string());
    }
    for n in proof.checks.iter().filter(|n| part(n)) {
        match checks.iter().find(|c| &c.name == n) {
            None => why.push(format!("{}: no result", label(n))),
            Some(c) if c.verdict != Verdict::Proved => why.push(format!(
                "{}: {}",
                label(n),
                match c.verdict {
                    Verdict::Counterexample => "counterexample".to_string(),
                    Verdict::Timeout => "timeout".to_string(),
                    Verdict::Vacuous => "vacuous".to_string(),
                    Verdict::Incomplete => format!(
                        "incomplete ({})",
                        c.incomplete.as_deref().unwrap_or("not every path explored")
                    ),
                    Verdict::Error => "error".to_string(),
                    Verdict::Proved => unreachable!(),
                }
            )),
            Some(_) => {}
        }
    }
    for u in &proof.unchecked {
        why.push(format!("{}: no keeps check", u.function));
    }
    why
}

/// The checks every ERC-4626 verdict rests on: the induction (init and keeps),
/// not the exit properties.
fn induction(name: &str) -> bool {
    !EXIT_PROPERTIES.iter().any(|(c, _)| *c == name)
}

/// What a run concludes. Each list says why a verdict is withheld, and is
/// empty when it holds.
#[derive(Debug)]
pub(crate) struct Verdicts {
    /// ERC-4626: each exit property on its own.
    pub properties: Vec<Property>,
    /// Every check proved, every obligation with a result, every
    /// state-changing entry point checked (`liquidity_proved`, as in 0.6).
    pub liquidity: Vec<String>,
    /// ERC-4626 only: the full-exit verdict, which rests on the induction and
    /// full redemption and leaves out the two advertised-limit checks.
    pub full_exit: Option<Vec<String>>,
}

pub(crate) fn verdicts(checks: &[Check], proof: &Proof) -> Verdicts {
    let liquidity = withheld(checks, proof, &|_| true);
    if proof.exit.is_some() {
        return Verdicts {
            properties: Vec::new(),
            liquidity,
            full_exit: None,
        };
    }
    let properties = EXIT_PROPERTIES
        .iter()
        .map(|(check, property)| Property {
            property: property.to_string(),
            check: check.to_string(),
            verdict: checks.iter().find(|c| c.name == *check).map(|c| c.verdict),
            proved: withheld(checks, proof, &|n| induction(n) || n == *check).is_empty(),
        })
        .collect();
    let full = withheld(checks, proof, &|n| {
        induction(n) || n == EXIT_PROPERTIES[0].0
    });
    Verdicts {
        properties,
        liquidity,
        full_exit: Some(full),
    }
}

/// One ERC-4626 exit property: its own check's verdict, and whether it is
/// proved, that is its check proved and the induction and coverage hold.
#[derive(Debug, Serialize, Clone)]
pub struct Property {
    pub property: String,
    pub check: String,
    /// The property's own check; None if Halmos gave it no result.
    pub verdict: Option<Verdict>,
    pub proved: bool,
}

// ---------------------------------------------------------------- running

/// What a run of Halmos says about each check; None when the build failed.
/// Where `ausweg smt` logs what it did with each query of the proof run.
fn smt_log(proof_contract: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "ausweg-smt-{}-{proof_contract}.jsonl",
        std::process::id()
    ))
}

fn run_halmos(
    repo: &Path,
    out: &Path,
    proof_contract: &str,
    opts: &ProveOptions,
    early_exit: bool,
) -> Result<(Option<Vec<Check>>, String)> {
    let exe = std::env::current_exe().context("finding the ausweg executable")?;
    let json = std::env::temp_dir().join(format!(
        "ausweg-halmos-{}-{proof_contract}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&json);
    let mut cmd = Command::new(&opts.halmos);
    // A mutant needs no second opinion on the solver: checks there only cost time.
    if early_exit {
        cmd.env("AUSWEG_CHECK", "off").env_remove("AUSWEG_SMT_LOG");
    } else {
        let log = smt_log(proof_contract);
        let _ = fs::remove_file(&log);
        cmd.env("AUSWEG_CHECK", opts.check.to_env())
            .env("AUSWEG_CHECK_TIMEOUT", opts.check_timeout.to_string())
            .env("AUSWEG_SMT_LOG", &log)
            .env(
                "AUSWEG_SMT_SAVE_DIR",
                repo.join("test/generated/rewrite-checks"),
            );
    }
    cmd.arg("--root")
        .arg(repo)
        .args(["--contract", proof_contract])
        .arg("--forge-build-out")
        .arg(out)
        .arg("--solver-command")
        .arg(format!("{} smt", exe.display()))
        .arg("--solver-timeout-assertion")
        .arg(format!("{}s", opts.solver_timeout + 5))
        .arg("--json-output")
        .arg(&json)
        .env("FOUNDRY_DYNAMIC_TEST_LINKING", "false")
        .env("AUSWEG_SMT_TIMEOUT", opts.solver_timeout.to_string())
        .current_dir(repo);
    if early_exit {
        cmd.arg("--early-exit");
    }
    if let Some(n) = opts.loop_bound {
        cmd.args(["--loop", &n.to_string()]);
    }
    // Halmos calls `forge` itself: make the one ausweg was given come first.
    let forge = Path::new(&opts.forge_bin);
    if let Some(dir) = forge.parent().filter(|d| !d.as_os_str().is_empty()) {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut dirs = vec![dir.to_path_buf()];
        dirs.extend(std::env::split_paths(&path));
        cmd.env("PATH", std::env::join_paths(dirs)?);
    }
    if early_exit {
        // On a mutant one counterexample settles it: stop at the first [FAIL].
        cmd.stdout(Stdio::piped()).stderr(Stdio::null());
        own_group(&mut cmd);
        let mut child = cmd
            .spawn()
            .with_context(|| format!("running {} (install Halmos: see the README)", opts.halmos))?;
        let stdout = child.stdout.take().context("reading Halmos's output")?;
        let mut log = String::new();
        let mut failed = None;
        for line in BufReader::new(stdout).lines() {
            let line = strip_ansi(&line?);
            log.push_str(&line);
            log.push('\n');
            if let Some(rest) = line.trim_start().strip_prefix("[FAIL]") {
                failed = rest
                    .split_whitespace()
                    .next()
                    .map(|f| f.split('(').next().unwrap_or(f).to_string());
                break;
            }
        }
        if let Some(name) = failed {
            stop_group(&mut child);
            let _ = fs::remove_file(&json);
            let check = Check {
                name,
                verdict: Verdict::Counterexample,
                seconds: 0.0,
                paths: 0,
                counterexample: Vec::new(),
                incomplete: None,
                witness: None,
            };
            return Ok((Some(vec![check]), log));
        }
        let _ = child.wait();
        let Ok(text) = fs::read_to_string(&json) else {
            return Ok((None, log));
        };
        let _ = fs::remove_file(&json);
        return Ok((parse_results(&text, proof_contract)?, log));
    }
    let out = cmd
        .output()
        .with_context(|| format!("running {} (install Halmos: see the README)", opts.halmos))?;
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let Ok(text) = fs::read_to_string(&json) else {
        return Ok((None, log));
    };
    let _ = fs::remove_file(&json);
    Ok((parse_results(&text, proof_contract)?, log))
}

/// The end of Halmos's output, without forge's lint warnings.
fn log_tail(log: &str) -> String {
    let lines: Vec<&str> = log
        .lines()
        .filter(|l| {
            let t = l.trim();
            !t.is_empty()
                && !t.starts_with("warning[")
                && !t.starts_with(|c: char| "│╭╰━|".contains(c))
                && !t.chars().next().is_some_and(|c| c.is_ascii_digit()) | !t.contains('│')
        })
        .collect();
    lines[lines.len().saturating_sub(30)..].join("\n")
}

/// Halmos colours its result lines.
fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            for d in chars.by_ref() {
                if d.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn user_name(v: u64) -> String {
    match v {
        0 => "alice".into(),
        1 => "bob".into(),
        2 => "carol".into(),
        3 => "the vault".into(),
        other => other.to_string(),
    }
}

/// Halmos's `--json-output`, for the checks of one proof contract.
pub fn parse_results(text: &str, proof_contract: &str) -> Result<Option<Vec<Check>>> {
    let v: serde_json::Value = serde_json::from_str(text).context("reading Halmos's JSON")?;
    let Some(results) = v.get("test_results").and_then(|r| r.as_object()) else {
        return Ok(None);
    };
    let suffix = format!(":{proof_contract}");
    let matching: Vec<(&String, &serde_json::Value)> = results
        .iter()
        .filter(|(k, _)| k.ends_with(&suffix))
        .collect();
    // Another contract of the same name runs too (Halmos selects by name):
    // the one ausweg wrote is in test/generated/.
    let chosen = matching
        .iter()
        .find(|(k, _)| k.contains("test/generated/"))
        .or_else(|| matching.first());
    if matching.len() > 1
        && let Some((k, _)) = chosen
    {
        eprintln!(
            "note: {} contracts named {proof_contract} ran; ausweg reads {k}",
            matching.len()
        );
    }
    let Some(list) = chosen.and_then(|(_, l)| l.as_array()) else {
        return Ok(None);
    };
    let mut checks = Vec::new();
    for r in list {
        let full = r.get("name").and_then(|n| n.as_str()).unwrap_or("");
        let name = full.split('(').next().unwrap_or(full).to_string();
        // Halmos 0.3 passes a check even when it cut paths at the loop
        // unrolling bound, and counts the cuts only in `num_bounded_loops`. A
        // pass is a proof only when that count is there and is 0.
        let bounded = r.get("num_bounded_loops").map(|n| n.as_u64());
        let incomplete = match bounded {
            Some(Some(0)) => None,
            Some(Some(k)) => Some(format!(
                "Halmos's loop bound cut {k} path{} short; rerun with a higher --loop",
                if k == 1 { "" } else { "s" }
            )),
            Some(None) => Some("Halmos's num_bounded_loops is not a count".to_string()),
            None => {
                Some("Halmos's result does not say whether its loop bound cut any path".to_string())
            }
        };
        let verdict = match r.get("exitcode").and_then(|e| e.as_i64()) {
            Some(0) if incomplete.is_some() => Verdict::Incomplete,
            Some(0) => Verdict::Proved,
            Some(1) => Verdict::Counterexample,
            Some(2) => Verdict::Timeout,
            Some(4) => Verdict::Vacuous,
            _ => Verdict::Error,
        };
        let seconds = r
            .get("time")
            .and_then(|t| t.get(0))
            .and_then(|t| t.as_f64())
            .unwrap_or(0.0);
        let paths = r
            .get("num_paths")
            .and_then(|t| t.get(0))
            .and_then(|t| t.as_u64())
            .unwrap_or(0);
        let mut counterexample = Vec::new();
        if let Some(model) = r
            .get("models")
            .and_then(|m| m.get(0))
            .and_then(|m| m.get("model"))
            .and_then(|m| m.as_object())
        {
            let mut vars: Vec<(String, String)> = model
                .values()
                .filter_map(|var| {
                    let name = var.get("variable_name")?.as_str()?.to_string();
                    let value = var.get("value")?;
                    let n = value.as_u64();
                    let shown = if name == "callerI" && n == Some(3) {
                        // ERC-7540 proofs: the fourth caller is the owner.
                        "the owner".to_string()
                    } else if name == "i" || name.ends_with('I') {
                        n.map(user_name).unwrap_or_else(|| value.to_string())
                    } else {
                        n.map(|n| n.to_string())
                            .unwrap_or_else(|| value.to_string())
                    };
                    Some((name, shown))
                })
                .collect();
            vars.sort();
            counterexample = vars;
        }
        let incomplete = incomplete.filter(|_| verdict == Verdict::Incomplete);
        checks.push(Check {
            name,
            verdict,
            seconds,
            paths,
            counterexample,
            incomplete,
            witness: None,
        });
    }
    Ok(Some(checks))
}

/// The proof file written into the project, ready for Halmos.
struct Prepared {
    target: Target,
    proof: Proof,
    proof_contract: String,
    test_rel: PathBuf,
    /// The build output directory, relative to the repo unless absolute:
    /// where the vault's artifact was read, and what Halmos is told.
    out: PathBuf,
}

fn prepare(
    repo: &Path,
    contract: &Path,
    forge: &dyn Forge,
    price: bool,
    bound_amounts: bool,
) -> Result<Prepared> {
    let target = Target::open(repo, contract)?;
    let file_name = contract
        .file_name()
        .and_then(|f| f.to_str())
        .context("contract path has no file name")?;
    let gen_dir = repo.join("test/generated");
    fs::create_dir_all(&gen_dir)?;
    let test_rel = PathBuf::from("test/generated").join(format!("{}.proof.t.sol", target.name));
    let test_abs = repo.join(&test_rel);
    let _ = fs::remove_file(&test_abs);
    fs::write(gen_dir.join(scaffold::TOKEN_FILE), scaffold::TOKEN_SOURCE)?;

    let build = forge.build_json(repo)?;
    if !build.ok {
        bail!(
            "the project does not compile before ausweg adds anything:\n{}",
            build.output
        );
    }
    let out = forge.out_dir(repo)?;
    let mut abi = Abi::load(&repo.join(&out), file_name, &target.name)?;
    let import_path = format!("../../{}", contract.display());
    let kind = crate::asyncproof::kind(&abi);
    match kind {
        Some(_) => crate::asyncproof::supports(&abi)?,
        None => supports(&abi)?,
    }
    let asset_argument = find_asset(repo, forge, &target.name, &import_path, &mut abi)?;
    let mut proof = match kind {
        Some(progress) => {
            let stored = crate::abi::load_stored_totals(&repo.join(&out), file_name, &target.name);
            let (style, learned) = probe(
                repo,
                forge,
                &target.name,
                &import_path,
                &abi,
                progress,
                &stored,
            )?;
            for u in &learned.unread {
                eprintln!(
                    "note: ausweg could not tell which requests {u} counts; the invariant leaves it out"
                );
            }
            for u in &learned.idle {
                eprintln!(
                    "note: {u} stayed 0 through the request, and its name is not about requests; the invariant leaves it out rather than pin it to 0"
                );
            }
            if progress == crate::asyncproof::Progress::Time && !stored.is_empty() {
                eprintln!(
                    "note: ausweg reads running totals of owner-fulfilled vaults only; the invariant leaves {} out",
                    stored
                        .iter()
                        .map(|s| s.label.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
            let mut p = crate::asyncproof::render(
                &target.name,
                &import_path,
                &abi,
                progress,
                style,
                &learned,
                price,
                bound_amounts,
            )?;
            p.exit = Some(AsyncExit {
                progress,
                style,
                learned,
            });
            p
        }
        None => render(&target.name, &import_path, &abi, price, bound_amounts)?,
    };
    proof.asset_argument = asset_argument;
    fs::write(&test_abs, &proof.source)?;
    let proof_contract = format!("{}Proof", target.name);
    Ok(Prepared {
        target,
        proof,
        proof_contract,
        test_rel,
        out,
    })
}

/// Walks one request through an ERC-7540 vault in a forge test and reads off
/// where its shares and assets go, what its running totals count, and how it
/// prices a share.
fn probe(
    repo: &Path,
    forge: &dyn Forge,
    contract: &str,
    import_path: &str,
    abi: &Abi,
    progress: crate::asyncproof::Progress,
    stored: &[crate::abi::Stored],
) -> Result<(crate::asyncproof::Style, crate::asyncproof::Learned)> {
    use crate::asyncproof as a;
    let rel = PathBuf::from("test/generated").join(a::probe_file(contract));
    fs::write(
        repo.join(&rel),
        a::probe_source(contract, import_path, abi, progress, stored)?,
    )?;
    let result = forge.test(repo, &rel.display().to_string())?;
    if !result.ran {
        bail!(
            "the request probe {} did not run:\n{}",
            rel.display(),
            log_tail(&result.output)
        );
    }
    if !result.passed.iter().any(|t| t == a::PROBE_RUNS) {
        // A request with another id is invisible at id 0: say so, rather than
        // that the request never became claimable.
        if let Some(f) = result.failed.iter().find(|f| f.name == a::PROBE_ID_ZERO) {
            let id = f
                .reason
                .trim_start_matches("assertion failed: ")
                .split(" != ")
                .next()
                .unwrap_or("")
                .trim();
            bail!(
                "the vault gave a request the id {id}, but ausweg reads every request at id 0, \
                 one per controller, as ERC-7540's controller-only requests do; a vault that \
                 numbers its requests is not supported yet ({})",
                rel.display()
            );
        }
        let why = result
            .failed
            .iter()
            .find(|f| f.name == a::PROBE_RUNS)
            .map(|f| f.reason.clone())
            .unwrap_or_default();
        bail!(
            "ausweg could not take a request from request to claimable in {} ({}): {why}",
            rel.display(),
            match progress {
                a::Progress::Owner => "deposit, requestRedeem, then fulfillRedeem by the owner",
                a::Progress::Time => "deposit, requestRedeem, then ten years pass",
            }
        );
    }
    let stored = if progress == a::Progress::Owner {
        stored
    } else {
        &[]
    };
    Ok((
        a::style_from(&result.passed),
        a::learned_from(&result.passed, stored),
    ))
}

pub fn run(
    repo: &Path,
    contract: &Path,
    forge: &dyn Forge,
    opts: &ProveOptions,
) -> Result<ProveReport> {
    let started = Instant::now();
    let Prepared {
        target,
        proof,
        proof_contract,
        test_rel,
        out,
    } = prepare(repo, contract, forge, opts.price, opts.bound_amounts)?;

    let (checks, log) = run_halmos(repo, &out, &proof_contract, opts, false)?;
    let Some(mut checks) = checks else {
        bail!("Halmos did not run the proof:\n{}", log_tail(&log));
    };
    let rewrite_check = (opts.check != crate::smt::CheckMode::Off).then(|| {
        let log = smt_log(&proof_contract);
        let r = crate::smt::RewriteCheck::from_log(
            opts.check,
            &fs::read_to_string(&log).unwrap_or_default(),
        );
        let _ = fs::remove_file(&log);
        r
    });
    for c in checks
        .iter_mut()
        .filter(|c| c.verdict == Verdict::Counterexample)
    {
        c.witness = Some(witness_start(&c.name, proof.exit.is_some()));
    }
    let v = verdicts(&checks, &proof);

    let mut report = ProveReport {
        contract: contract.display().to_string(),
        test_file: test_rel.display().to_string(),
        other_holders: proof.other_holders,
        asset_argument: proof.asset_argument,
        price_at_least_one: opts.price,
        amounts_bounded: opts.bound_amounts,
        exit: proof.exit,
        left_out: proof.left_out,
        unchecked: proof.unchecked,
        checks,
        properties: v.properties,
        liquidity_proved: v.liquidity.is_empty(),
        withheld: v.liquidity,
        full_exit_proved: v.full_exit.as_ref().map(Vec::is_empty),
        full_exit_withheld: v.full_exit.unwrap_or_default(),
        rewrite_check,
        seconds: 0.0,
        mutation: None,
    };
    let proved: Vec<String> = report
        .checks
        .iter()
        .filter(|c| c.verdict == Verdict::Proved)
        .map(|c| c.name.clone())
        .collect();
    if opts.mutation && !proved.is_empty() {
        report.mutation = Some(score(repo, &out, &target, &proof_contract, &proved, opts)?);
    }
    report.seconds = started.elapsed().as_secs_f64();
    Ok(report)
}

fn score(
    repo: &Path,
    out: &Path,
    target: &Target,
    proof_contract: &str,
    proved: &[String],
    opts: &ProveOptions,
) -> Result<ProofMutation> {
    let ms = mutate::mutants(&target.source, opts.max_mutants);
    // Mutants go to a copy of the project: the vault itself is never edited.
    let sandbox = Sandbox::new(repo)?;
    let file = sandbox.root.join(&target.rel);
    let mut detail = Vec::with_capacity(ms.len());
    for (k, m) in ms.iter().enumerate() {
        eprintln!(
            "  mutant {}/{}: line {}: {}",
            k + 1,
            ms.len(),
            m.line,
            m.change
        );
        fs::write(&file, &m.source)?;
        let (checks, _) = run_halmos(&sandbox.root, out, proof_contract, opts, true)?;
        let (outcome, caught_by, timed_out) = match checks {
            None => (ProofOutcome::Invalid, Vec::new(), Vec::new()),
            Some(checks) => {
                let pick = |v: &[Verdict]| -> Vec<String> {
                    checks
                        .iter()
                        .filter(|c| proved.contains(&c.name) && v.contains(&c.verdict))
                        .map(|c| c.name.clone())
                        .collect()
                };
                let caught = pick(&[Verdict::Counterexample]);
                let timed = pick(&[Verdict::Timeout, Verdict::Error, Verdict::Incomplete]);
                let outcome = if !caught.is_empty() {
                    ProofOutcome::Caught
                } else if !timed.is_empty() {
                    ProofOutcome::Unknown
                } else {
                    ProofOutcome::Survived
                };
                (outcome, caught, timed)
            }
        };
        detail.push(ProofMutant {
            line: m.line,
            change: m.change.clone(),
            outcome,
            caught_by,
            timed_out,
        });
    }
    let count = |o: ProofOutcome| detail.iter().filter(|d| d.outcome == o).count();
    let (caught, unknown) = (count(ProofOutcome::Caught), count(ProofOutcome::Unknown));
    let (survived, invalid) = (count(ProofOutcome::Survived), count(ProofOutcome::Invalid));
    let valid = caught + unknown + survived;
    Ok(ProofMutation {
        mutants: ms.len(),
        caught,
        unknown,
        survived,
        invalid,
        kill_rate: (valid > 0).then(|| caught as f64 / valid as f64),
        detail,
    })
}

/// Runs a command in a process group of its own, so it can be stopped with
/// everything it starts: Halmos starts each solver as its child, and a checker
/// may be a script around one. Killing the command alone leaves them running,
/// still using CPU and memory.
pub(crate) fn own_group(cmd: &mut Command) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
}

/// Stops a command started with `own_group`, and everything still running in
/// its group. Only that group is signalled, never the caller's.
pub(crate) fn stop_group(child: &mut std::process::Child) {
    #[cfg(unix)]
    // SAFETY: killpg only sends a signal, to the group `own_group` made.
    unsafe {
        libc::killpg(child.id() as libc::pid_t, libc::SIGKILL);
    }
    let _ = child.kill();
    let _ = child.wait();
}

// ---------------------------------------------------------------- benchmark

pub struct BenchOptions {
    pub halmos: String,
    pub forge_bin: String,
    /// Seconds per solver query, the same for every solver.
    pub solver_timeout: u64,
    /// Wall-clock seconds one check may take with one solver.
    pub cap: u64,
    pub price: bool,
    pub bound_amounts: bool,
    /// `ausweg` for the integer back end; anything else is passed to
    /// `halmos --solver` (yices, bitwuzla, z3, cvc5, ...).
    pub solvers: Vec<String>,
    /// Checks whose name starts with this, e.g. `check_exit` or `test_RT`.
    pub checks: String,
    /// `halmos --loop`, for suites with loops (a16z's needs 4).
    pub loop_bound: Option<u32>,
}

/// What to benchmark.
pub enum BenchTarget {
    /// A vault: ausweg writes its liquidity proof and runs those checks.
    Proof(PathBuf),
    /// Halmos tests already in the project, e.g. a16z's ERC-4626 suite.
    Suite { file: PathBuf, contract: String },
}

impl BenchTarget {
    /// `test/OZVault.a16z.t.sol:OZVaultA16z`
    pub fn suite(spec: &str) -> Result<Self> {
        let (file, contract) = spec
            .rsplit_once(':')
            .context("a suite is <test file>:<contract>, e.g. test/Vault.t.sol:VaultTest")?;
        Ok(Self::Suite {
            file: PathBuf::from(file),
            contract: contract.to_string(),
        })
    }
}

#[derive(Debug, Serialize)]
pub struct BenchCell {
    pub solver: String,
    /// None: still running when the cap was reached.
    pub verdict: Option<Verdict>,
    pub seconds: f64,
}

impl BenchCell {
    /// `proved 3s`, `unfinished at 300s`.
    pub fn text(&self) -> String {
        match self.verdict {
            Some(Verdict::Proved) => format!("proved {:.0}s", self.seconds),
            Some(Verdict::Counterexample) => format!("counterexample {:.0}s", self.seconds),
            Some(Verdict::Timeout) => format!("timeout {:.0}s", self.seconds),
            Some(Verdict::Vacuous) => format!("vacuous {:.0}s", self.seconds),
            Some(Verdict::Incomplete) => format!("incomplete {:.0}s", self.seconds),
            Some(Verdict::Error) => format!("error {:.0}s", self.seconds),
            None => format!("unfinished at {:.0}s", self.seconds),
        }
    }
}

#[derive(Debug, Serialize)]
pub struct BenchRow {
    pub check: String,
    pub cells: Vec<BenchCell>,
}

#[derive(Debug, Serialize)]
pub struct BenchReport {
    pub contract: String,
    pub test_file: String,
    pub solver_timeout: u64,
    pub cap: u64,
    pub rows: Vec<BenchRow>,
}

/// One check with one solver, stopped at the cap.
fn bench_one(
    repo: &Path,
    out: &Path,
    test_contract: &str,
    check: &str,
    solver: &str,
    opts: &BenchOptions,
) -> Result<BenchCell> {
    let exe = std::env::current_exe().context("finding the ausweg executable")?;
    let json = std::env::temp_dir().join(format!(
        "ausweg-bench-{}-{test_contract}-{check}-{solver}.json",
        std::process::id()
    ));
    let _ = fs::remove_file(&json);
    let mut cmd = Command::new(&opts.halmos);
    cmd.arg("--root")
        .arg(repo)
        .args(["--contract", test_contract])
        .arg("--forge-build-out")
        .arg(out)
        .arg("--match-test")
        .arg(format!("^{check}\\("))
        .arg("--solver-timeout-assertion")
        .arg(format!("{}s", opts.solver_timeout))
        .arg("--json-output")
        .arg(&json)
        .env("FOUNDRY_DYNAMIC_TEST_LINKING", "false")
        .env("HALMOS_ALLOW_DOWNLOAD", "1")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .current_dir(repo);
    if let Some(n) = opts.loop_bound {
        cmd.args(["--loop", &n.to_string()]);
    }
    if solver == "ausweg" {
        // The checks would add a second solver's time to ausweg's.
        cmd.arg("--solver-command")
            .arg(format!("{} smt", exe.display()))
            .env("AUSWEG_CHECK", "off")
            .env(
                "AUSWEG_SMT_TIMEOUT",
                opts.solver_timeout.saturating_sub(5).max(1).to_string(),
            );
    } else {
        cmd.args(["--solver", solver]);
    }
    let forge = Path::new(&opts.forge_bin);
    if let Some(dir) = forge.parent().filter(|d| !d.as_os_str().is_empty()) {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut dirs = vec![dir.to_path_buf()];
        dirs.extend(std::env::split_paths(&path));
        cmd.env("PATH", std::env::join_paths(dirs)?);
    }
    own_group(&mut cmd);
    let started = Instant::now();
    let mut child = cmd
        .spawn()
        .with_context(|| format!("running {} (install Halmos: see the README)", opts.halmos))?;
    let cap = std::time::Duration::from_secs(opts.cap);
    loop {
        if child.try_wait()?.is_some() {
            // A solver Halmos left behind would slow the next cell down.
            stop_group(&mut child);
            break;
        }
        if started.elapsed() >= cap {
            stop_group(&mut child);
            let _ = fs::remove_file(&json);
            return Ok(BenchCell {
                solver: solver.to_string(),
                verdict: None,
                seconds: started.elapsed().as_secs_f64(),
            });
        }
        std::thread::sleep(std::time::Duration::from_millis(500));
    }
    let seconds = started.elapsed().as_secs_f64();
    let verdict = fs::read_to_string(&json)
        .ok()
        .and_then(|t| parse_results(&t, test_contract).ok().flatten())
        .and_then(|cs| cs.into_iter().find(|c| c.name == check))
        .map(|c| c.verdict)
        .unwrap_or(Verdict::Error);
    let _ = fs::remove_file(&json);
    Ok(BenchCell {
        solver: solver.to_string(),
        verdict: Some(verdict),
        seconds,
    })
}

/// The same checks, run once per solver.
pub fn bench(
    repo: &Path,
    target: &BenchTarget,
    forge: &dyn Forge,
    opts: &BenchOptions,
) -> Result<BenchReport> {
    let (name, test_contract, test_file, all, out) = match target {
        BenchTarget::Proof(contract) => {
            let p = prepare(repo, contract, forge, opts.price, opts.bound_amounts)?;
            (
                contract.display().to_string(),
                p.proof_contract,
                p.test_rel,
                p.proof.checks,
                p.out,
            )
        }
        BenchTarget::Suite { file, contract } => {
            let build = forge.build_json(repo)?;
            if !build.ok {
                bail!("the project does not compile:\n{}", build.output);
            }
            let file_name = file
                .file_name()
                .and_then(|f| f.to_str())
                .context("suite path has no file name")?;
            let out = forge.out_dir(repo)?;
            let abi = Abi::load(&repo.join(&out), file_name, contract)?;
            let mut names: Vec<String> = abi
                .items
                .iter()
                .filter(|i| i.is_function())
                .map(|i| i.name.clone())
                .collect();
            names.dedup();
            (
                format!("{}:{contract}", file.display()),
                contract.clone(),
                file.clone(),
                names,
                out,
            )
        }
    };
    let checks: Vec<&String> = all.iter().filter(|c| c.starts_with(&opts.checks)).collect();
    if checks.is_empty() {
        bail!("no check starts with {}", opts.checks);
    }
    let mut rows = Vec::new();
    for check in checks {
        let mut cells = Vec::new();
        for solver in &opts.solvers {
            let cell = bench_one(repo, &out, &test_contract, check, solver, opts)?;
            eprintln!("  {} with {solver}: {}", label(check), cell.text());
            cells.push(cell);
        }
        rows.push(BenchRow {
            check: check.clone(),
            cells,
        });
    }
    Ok(BenchReport {
        contract: name,
        test_file: test_file.display().to_string(),
        solver_timeout: opts.solver_timeout,
        cap: opts.cap,
        rows,
    })
}

/// `check_keeps_deposit` -> `keeps deposit`.
pub fn label(check: &str) -> String {
    match check.strip_prefix("check_") {
        Some(rest) => rest.replacen('_', " ", 1),
        None => check.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::OZ_VAULT_ABI;

    #[test]
    fn renders_init_keeps_and_exit_checks() {
        let abi = Abi::parse(OZ_VAULT_ABI).unwrap();
        let p = render("OZVault", "../../src/OZVault.sol", &abi, true, false).unwrap();
        assert!(p.source.contains("contract OZVaultProof is Test"));
        assert!(
            p.source
                .contains("target = new OZVault(IERC20(address(asset)));")
        );
        assert!(p.source.contains(
            "function check_keeps_deposit(uint256 callerI, uint256 assets, uint256 receiverI)"
        ));
        // The call is made in a try: only a call that succeeds is checked.
        assert!(
            p.source
                .contains("try target.deposit(assets, _user(receiverI)) {")
        );
        assert!(
            p.source
                .contains("if (target.totalAssets() < target.totalSupply()) return false;")
        );
        for c in [
            "check_init",
            "check_keeps_deposit",
            "check_exit_redeem",
            "check_exit_withdraw",
        ] {
            assert!(p.checks.iter().any(|n| n == c), "{c}");
        }
        assert!(!p.checks.iter().any(|n| n.contains("permit")));
        assert!(!p.source.contains("assets <= MAX_AMOUNT"));
        assert!(!p.source.contains("makeAddr"));
        let p = render("OZVault", "../../src/OZVault.sol", &abi, false, true).unwrap();
        assert!(
            !p.source
                .contains("if (target.totalAssets() < target.totalSupply()) return false;")
        );
        assert!(
            p.source
                .contains("vm.assume(callerI < 3 && assets <= MAX_AMOUNT && receiverI < 3);")
        );
    }

    #[test]
    fn lists_what_the_proof_does_not_check() {
        let abi = Abi::parse(
            r#"{"abi":[
              {"type":"function","name":"deposit","inputs":[{"name":"assets","type":"uint256","internalType":"uint256"},{"name":"receiver","type":"address","internalType":"address"}],"outputs":[],"stateMutability":"nonpayable"},
              {"type":"function","name":"permit","inputs":[{"name":"owner","type":"address","internalType":"address"}],"outputs":[],"stateMutability":"nonpayable"},
              {"type":"function","name":"sweep","inputs":[{"name":"to","type":"address[]","internalType":"address[]"}],"outputs":[],"stateMutability":"nonpayable"},
              {"type":"function","name":"setFees","inputs":[{"name":"c","type":"tuple","internalType":"struct Vault.FeeConfig"}],"outputs":[],"stateMutability":"nonpayable"},
              {"type":"function","name":"depositEth","inputs":[],"outputs":[],"stateMutability":"payable"},
              {"type":"function","name":"totalAssets","inputs":[],"outputs":[{"name":"","type":"uint256","internalType":"uint256"}],"stateMutability":"view"},
              {"type":"receive","stateMutability":"payable"}
            ]}"#,
        )
        .unwrap();
        let (left_out, unchecked) = coverage(&abi, SKIP, &|i| no_check_reason(i).is_none());
        assert_eq!(left_out, vec!["permit (needs a signature)"]);
        let got: Vec<(&str, &str)> = unchecked
            .iter()
            .map(|u| (u.function.as_str(), u.reason.as_str()))
            .collect();
        assert_eq!(
            got,
            vec![
                (
                    "sweep(address[])",
                    "takes address[], which the proof cannot fill in"
                ),
                (
                    "setFees(FeeConfig)",
                    "takes FeeConfig, which the proof cannot fill in"
                ),
                ("depositEth()", "payable, and its check sends no ether"),
                ("receive()", "runs on plain ether transfers"),
            ]
        );
    }

    #[test]
    fn a_function_without_a_check_withholds_the_verdict() {
        let mut abi = Abi::parse(OZ_VAULT_ABI).unwrap();
        let sweep: crate::abi::Item = serde_json::from_str(
            r#"{"type":"function","name":"sweep","inputs":[{"name":"to","type":"address[]","internalType":"address[]"}],"outputs":[],"stateMutability":"nonpayable"}"#,
        )
        .unwrap();
        abi.items.push(sweep);
        let mut p = render("OZVault", "../../src/OZVault.sol", &abi, true, false).unwrap();
        assert!(!p.checks.iter().any(|n| n.contains("sweep")));
        // The fixture's own batch(uint256[]) has no check either.
        let names: Vec<&str> = p.unchecked.iter().map(|u| u.function.as_str()).collect();
        assert_eq!(names, vec!["batch(uint256[])", "sweep(address[])"]);
        assert_eq!(p.left_out, vec!["permit (needs a signature)"]);
        // Halmos proves every check the proof wrote: still no verdict.
        let all_proved: Vec<Check> = p
            .checks
            .iter()
            .map(|n| Check {
                name: n.clone(),
                verdict: Verdict::Proved,
                seconds: 0.0,
                paths: 1,
                counterexample: vec![],
                incomplete: None,
                witness: None,
            })
            .collect();
        let v = verdicts(&all_proved, &p);
        let why = vec![
            "batch(uint256[]): no keeps check",
            "sweep(address[]): no keeps check",
        ];
        assert_eq!(v.liquidity, why);
        assert_eq!(
            v.full_exit,
            Some(why.iter().map(|w| w.to_string()).collect())
        );
        // Each property's own check proved, yet none is proved: the induction
        // misses two transitions.
        assert!(
            v.properties
                .iter()
                .all(|q| q.verdict == Some(Verdict::Proved) && !q.proved)
        );
        p.unchecked.clear();
        let v = verdicts(&all_proved, &p);
        assert!(v.liquidity.is_empty());
        assert_eq!(v.full_exit, Some(vec![]));
        assert!(v.properties.iter().all(|q| q.proved));
    }

    /// Every check of `p` proved, except those named, with these verdicts.
    fn results(p: &Proof, except: &[(&str, Verdict)]) -> Vec<Check> {
        p.checks
            .iter()
            .filter_map(|n| {
                let verdict = match except.iter().find(|(m, _)| m == n) {
                    Some((_, v)) if *v == Verdict::Error => return None,
                    Some((_, v)) => *v,
                    None => Verdict::Proved,
                };
                Some(Check {
                    name: n.clone(),
                    verdict,
                    seconds: 0.0,
                    paths: 1,
                    counterexample: vec![],
                    incomplete: (verdict == Verdict::Incomplete)
                        .then(|| "Halmos's loop bound cut 1 path short".to_string()),
                    witness: None,
                })
            })
            .collect()
    }

    #[test]
    fn each_exit_property_stands_alone_and_the_verdict_fails_closed() {
        let abi = Abi::parse(OZ_VAULT_ABI).unwrap();
        let mut p = render("OZVault", "../../src/OZVault.sol", &abi, true, false).unwrap();
        p.unchecked.clear(); // the fixture's batch(uint256[]), covered elsewhere
        // A vault with a valid partial limit: the whole balance cannot go in one
        // call, but both advertised quotes are honored.
        let partial = results(&p, &[("check_exit_redeem", Verdict::Counterexample)]);
        let v = verdicts(&partial, &p);
        let got: Vec<(&str, bool)> = v
            .properties
            .iter()
            .map(|q| (q.check.as_str(), q.proved))
            .collect();
        assert_eq!(
            got,
            vec![
                ("check_exit_redeem", false),
                ("check_exit_max_redeem", true),
                ("check_exit_withdraw", true)
            ]
        );
        assert_eq!(
            v.full_exit,
            Some(vec!["exit redeem: counterexample".into()])
        );
        assert_eq!(v.liquidity, vec!["exit redeem: counterexample"]);
        // A broken withdraw quote leaves the full-exit verdict standing, but not
        // liquidity_proved, which keeps its 0.6 meaning: every check proved.
        let quote = results(&p, &[("check_exit_withdraw", Verdict::Counterexample)]);
        let v = verdicts(&quote, &p);
        assert_eq!(v.full_exit, Some(vec![]));
        assert_eq!(v.liquidity, vec!["exit withdraw: counterexample"]);
        // A keeps check cut short by a loop bound withholds everything.
        let cut = results(&p, &[("check_keeps_deposit", Verdict::Incomplete)]);
        let v = verdicts(&cut, &p);
        let why = vec!["keeps deposit: incomplete (Halmos's loop bound cut 1 path short)"];
        assert_eq!(v.liquidity, why);
        assert_eq!(
            v.full_exit,
            Some(why.iter().map(|w| w.to_string()).collect())
        );
        assert!(v.properties.iter().all(|q| !q.proved));
        // So does an obligation Halmos gave no result for (Error here drops it).
        let missing = results(&p, &[("check_keeps_redeem", Verdict::Error)]);
        let v = verdicts(&missing, &p);
        assert_eq!(v.liquidity, vec!["keeps redeem: no result"]);
        assert_eq!(v.full_exit, Some(vec!["keeps redeem: no result".into()]));
        // An ERC-7540 proof has no full-exit verdict: every check counts.
        p.exit = Some(AsyncExit {
            progress: crate::asyncproof::Progress::Owner,
            style: Default::default(),
            learned: Default::default(),
        });
        let v = verdicts(&quote, &p);
        assert_eq!(v.full_exit, None);
        assert!(v.properties.is_empty());
        assert_eq!(v.liquidity, vec!["exit withdraw: counterexample"]);
    }

    #[test]
    fn exit_redeem_takes_the_whole_position() {
        let abi = Abi::parse(OZ_VAULT_ABI).unwrap();
        let p = render("OZVault", "../../src/OZVault.sol", &abi, true, false).unwrap();
        // Every share the user holds, not what maxRedeem quotes, and none left.
        let body = |f: &str| {
            let start = p.source.find(&format!("function {f}(")).unwrap();
            let end = p.source[start..].find("\n    }\n").unwrap();
            p.source[start..start + end].to_string()
        };
        let full = body("check_exit_redeem");
        assert!(full.contains("uint256 shares = target.balanceOf(u);"));
        assert!(!full.contains("maxRedeem"));
        assert!(full.contains("assert(target.balanceOf(u) == 0);"));
        // A positive preview is not required: a balance whose value rounds to
        // 0 must still redeem and clear.
        assert!(!full.contains("promised > 0"));
        // The advertised limit has a check of its own: a positive quote, honored.
        let limit = body("check_exit_max_redeem");
        assert!(limit.contains("try target.maxRedeem(u) returns (uint256 m) {"));
        assert!(limit.contains("vm.assume(shares > 0);"));
        assert!(limit.contains("assert(target.balanceOf(u) + shares == held);"));
        // A view that reverts fails the check instead of dropping the state.
        for view in [
            "try target.previewRedeem(shares) returns (uint256 p) {",
            "try target.maxWithdraw(u) returns (uint256 a) {",
            "try target.previewWithdraw(assets) returns (uint256 c) {",
        ] {
            assert!(p.source.contains(view), "{view}");
        }
    }

    #[test]
    fn reads_halmos_results_and_names_users() {
        let json = r#"{"exitcode": 1, "test_results": {"test/generated/V.proof.t.sol:VProof": [
            {"name": "check_exit_redeem(uint256)", "exitcode": 1, "num_models": 1,
             "models": [{"model": {
                "p_i_uint256_a_00": {"variable_name": "i", "value": 1},
                "halmos_totalSupply_uint256_b_01": {"variable_name": "totalSupply", "value": 2}}, "is_valid": true}],
             "num_paths": [30, 6, 0], "time": [1.5, 1.4, 0.1], "num_bounded_loops": 0},
            {"name": "check_init()", "exitcode": 0, "num_models": 0, "models": [],
             "num_paths": [1, 1, 0], "time": [0.1, 0.1, 0.0], "num_bounded_loops": 0},
            {"name": "check_keeps_mint(uint256,uint256,uint256)", "exitcode": 2, "models": [],
             "num_paths": [9, 9, 0], "time": [70.0, 1.0, 69.0]}]}}"#;
        let checks = parse_results(json, "VProof").unwrap().unwrap();
        assert_eq!(checks[0].name, "check_exit_redeem");
        assert_eq!(checks[0].verdict, Verdict::Counterexample);
        assert_eq!(
            checks[0].counterexample,
            vec![
                ("i".to_string(), "bob".to_string()),
                ("totalSupply".to_string(), "2".to_string())
            ]
        );
        assert_eq!(checks[1].verdict, Verdict::Proved);
        assert_eq!(checks[2].verdict, Verdict::Timeout);
        assert_eq!(label("check_keeps_mint"), "keeps mint");
        assert!(parse_results(json, "Other").unwrap().is_none());
        let twins = r#"{"test_results":{"test/Old.t.sol:VProof":[{"name":"check_init()","exitcode":1}],"test/generated/V.proof.t.sol:VProof":[{"name":"check_init()","exitcode":0,"num_bounded_loops":0}]}}"#;
        let checks = parse_results(twins, "VProof").unwrap().unwrap();
        assert_eq!(checks[0].verdict, Verdict::Proved);
    }

    #[test]
    fn says_where_each_witness_starts() {
        assert_eq!(witness_start("check_init", false), "deployment");
        assert!(
            witness_start("check_exit_redeem", false)
                .starts_with("a state that satisfies the invariant")
        );
        assert!(
            witness_start("check_fair_redeem", true)
                .starts_with("a state with the shares accounted for")
        );
        assert!(witness_start("check_fair_redeem", false).contains("not shown reachable"));
    }

    #[test]
    fn a_pass_that_cut_loops_or_does_not_say_is_incomplete() {
        // What Halmos 0.3.3 writes for a check whose loop hit the bound: a pass.
        let json = r#"{"test_results": {"test/generated/V.proof.t.sol:VProof": [
            {"name": "check_keeps_spread(uint256,uint256)", "exitcode": 0, "num_models": 0,
             "models": [], "num_paths": [7, 7, 0], "time": [1.0, 1.0, 0.0], "num_bounded_loops": 1},
            {"name": "check_init()", "exitcode": 0, "num_paths": [1, 1, 0]},
            {"name": "check_exit_redeem(uint256)", "exitcode": 0, "num_bounded_loops": "two"},
            {"name": "check_keeps_mint(uint256,uint256,uint256)", "exitcode": 0, "num_bounded_loops": 0},
            {"name": "check_keeps_burn(uint256,uint256)", "exitcode": 1, "num_bounded_loops": 3}]}}"#;
        let checks = parse_results(json, "VProof").unwrap().unwrap();
        let got: Vec<(Verdict, Option<&str>)> = checks
            .iter()
            .map(|c| (c.verdict, c.incomplete.as_deref()))
            .collect();
        assert_eq!(
            got,
            vec![
                (
                    Verdict::Incomplete,
                    Some("Halmos's loop bound cut 1 path short; rerun with a higher --loop")
                ),
                (
                    Verdict::Incomplete,
                    Some("Halmos's result does not say whether its loop bound cut any path")
                ),
                (
                    Verdict::Incomplete,
                    Some("Halmos's num_bounded_loops is not a count")
                ),
                (Verdict::Proved, None),
                // A counterexample found on the paths explored is still one.
                (Verdict::Counterexample, None),
            ]
        );
    }

    #[test]
    fn failure_log_skips_lint_warnings() {
        let log = "warning[solmate-safe-transfer-lib]: the lib\n   │\n56 │  asset.safeTransfer(x);\n   ╰ help: url\nError: compilation failed\n";
        assert_eq!(log_tail(log), "Error: compilation failed");
    }

    #[test]
    fn strips_halmos_colours() {
        assert_eq!(
            strip_ansi("\u{1b}[31m[FAIL]\u{1b}[0m check_exit_redeem(uint256) (paths: 3)"),
            "[FAIL] check_exit_redeem(uint256) (paths: 3)"
        );
    }

    #[test]
    fn reads_bench_suites_and_labels_their_tests() {
        match BenchTarget::suite("test/OZVault.a16z.t.sol:OZVaultA16z").unwrap() {
            BenchTarget::Suite { file, contract } => {
                assert_eq!(file, PathBuf::from("test/OZVault.a16z.t.sol"));
                assert_eq!(contract, "OZVaultA16z");
            }
            BenchTarget::Proof(_) => panic!("expected a suite"),
        }
        assert!(BenchTarget::suite("test/OZVault.a16z.t.sol").is_err());
        assert_eq!(label("test_RT_deposit_redeem"), "test_RT_deposit_redeem");
    }

    /// The bug this prevents: a capped Halmos run killed alone left its
    /// solvers running, and they slowed every later cell down.
    #[cfg(unix)]
    #[test]
    fn stopping_the_group_stops_the_solvers_too() {
        let dir = std::env::temp_dir().join(format!("ausweg-group-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let pid_file = dir.join("pid");
        let mut cmd = Command::new("sh");
        cmd.arg("-c")
            .arg(format!("sleep 30 & echo $! > {}; wait", pid_file.display()));
        own_group(&mut cmd);
        let mut child = cmd.spawn().unwrap();
        let started = Instant::now();
        let pid = loop {
            if let Some(p) = fs::read_to_string(&pid_file)
                .ok()
                .and_then(|t| t.trim().parse::<u32>().ok())
            {
                break p;
            }
            assert!(started.elapsed().as_secs() < 10, "the child never started");
            std::thread::sleep(std::time::Duration::from_millis(20));
        };
        stop_group(&mut child);
        std::thread::sleep(std::time::Duration::from_millis(200));
        // Gone, or a zombie waiting to be reaped: either way no longer running.
        let out = Command::new("ps")
            .args(["-o", "stat=", "-p", &pid.to_string()])
            .output()
            .unwrap();
        let stat = String::from_utf8_lossy(&out.stdout).trim().to_string();
        assert!(
            stat.is_empty() || stat.starts_with('Z'),
            "still running: {stat}"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn refuses_contracts_without_the_vault_functions() {
        let abi = Abi::parse(r#"{"abi":[{"type":"function","name":"deposit","inputs":[],"outputs":[],"stateMutability":"nonpayable"}]}"#).unwrap();
        let e = supports(&abi).unwrap_err().to_string();
        assert!(e.contains("missing asset"), "{e}");
    }

    /// LoopFi's StakingLPEth (pilot 1): the asset is `address _liquidityPool`,
    /// which neither its name nor its type marks as a token.
    const POOL_CTOR: &str = r#"{"type":"constructor","inputs":[{"name":"_liquidityPool","type":"address","internalType":"address"},{"name":"_name","type":"string","internalType":"string"},{"name":"_symbol","type":"string","internalType":"string"}],"stateMutability":"nonpayable"}"#;
    const OZ_CTOR: &str = r#"{"type":"constructor","inputs":[{"name":"asset_","type":"address","internalType":"contract IERC20"}],"stateMutability":"nonpayable"}"#;

    fn vault_abi_with(ctor: &str) -> String {
        assert!(OZ_VAULT_ABI.contains(OZ_CTOR));
        OZ_VAULT_ABI.replacen(OZ_CTOR, ctor, 1)
    }

    #[test]
    fn the_probed_argument_is_the_asset() {
        let mut abi = Abi::parse(&vault_abi_with(POOL_CTOR)).unwrap();
        assert_eq!(named_assets(&abi), 0);
        let e = ctor_args(&abi).unwrap_err().to_string();
        assert!(
            e.contains("no constructor parameter takes the asset token"),
            "{e}"
        );
        abi.asset_arg = Some(0);
        let (ctor, passive) = ctor_args(&abi).unwrap();
        assert_eq!(ctor, r#"address(asset), "AUSWEG", "AUSWEG""#);
        assert!(passive.is_empty());

        // Two arguments named for tokens: the probe picks one, and the other
        // becomes a fixed holder like any other address.
        let mut abi = Abi::parse(&vault_abi_with(r#"{"type":"constructor","inputs":[{"name":"rewardToken","type":"address","internalType":"address"},{"name":"asset_","type":"address","internalType":"contract IERC20"},{"name":"treasury","type":"address","internalType":"address"}],"stateMutability":"nonpayable"}"#)).unwrap();
        assert_eq!(named_assets(&abi), 2);
        let e = ctor_args(&abi).unwrap_err().to_string();
        assert!(e.contains("supports one asset token"), "{e}");
        abi.asset_arg = Some(1);
        let (ctor, passive) = ctor_args(&abi).unwrap();
        assert_eq!(ctor, "rewardToken, IERC20(address(asset)), treasury");
        assert_eq!(passive, ["rewardToken", "treasury"]);
    }

    #[test]
    fn the_asset_probe_puts_a_mock_token_at_every_address_argument() {
        let abi = Abi::parse(&vault_abi_with(r#"{"type":"constructor","inputs":[{"name":"pool","type":"address","internalType":"address"},{"name":"fee","type":"uint256","internalType":"uint256"},{"name":"treasury","type":"address","internalType":"contract ITreasury"}],"stateMutability":"nonpayable"}"#)).unwrap();
        let s = asset_probe_source("PoolVault", "../../src/PoolVault.sol", &abi).unwrap();
        assert!(s.contains("contract PoolVaultAssetProbe is Test {"));
        assert!(s.contains(r#"import "../../src/PoolVault.sol";"#));
        assert!(s.contains("target = new PoolVault(address(m0), 1, ITreasury(address(m2)));"));
        for i in [0, 2] {
            assert!(s.contains(&format!("        m{i} = new AuswegToken();")));
            assert!(s.contains(&format!("function test_asset_is_{i}() public {{")));
            assert!(s.contains(&format!(
                "assertEq(address(target.asset()), address(m{i}));"
            )));
        }
        assert!(!s.contains("test_asset_is_1"));
        let none = Abi::parse(&vault_abi_with(r#"{"type":"constructor","inputs":[{"name":"fee","type":"uint256","internalType":"uint256"}],"stateMutability":"nonpayable"}"#)).unwrap();
        assert_eq!(
            asset_probe_source("PoolVault", "../../src/PoolVault.sol", &none).unwrap_err(),
            "the constructor takes no address"
        );
    }

    #[test]
    fn reads_which_argument_the_probe_found() {
        let ran = |passed: &[&str], failed: &[(&str, &str)]| TestResult {
            ran: true,
            passed: passed.iter().map(|s| s.to_string()).collect(),
            failed: failed
                .iter()
                .map(|(n, r)| crate::forge::Failure {
                    name: n.to_string(),
                    reason: r.to_string(),
                })
                .collect(),
            ..Default::default()
        };
        let found = ran(
            &["test_asset_is_2"],
            &[("test_asset_is_0", "assertion failed")],
        );
        assert_eq!(probed_asset(&found), Ok(2));
        let e = probed_asset(&ran(&[], &[("setUp", "EvmError: Revert")])).unwrap_err();
        assert!(
            e.contains(
                "did not deploy with a mock token at each address argument (EvmError: Revert)"
            ),
            "{e}"
        );
        let e = probed_asset(&ran(&[], &[("test_asset_is_0", "assertion failed")])).unwrap_err();
        assert!(
            e.contains("asset() returned none of the constructor's address arguments"),
            "{e}"
        );
        let not_built = TestResult {
            output: "Error: Compiler run failed".into(),
            ..Default::default()
        };
        let e = probed_asset(&not_built).unwrap_err();
        assert!(e.contains("did not compile or run"), "{e}");
    }

    /// Builds nothing, and answers the asset probe as `answer` says.
    struct ProbeForge {
        answer: TestResult,
        probes: std::cell::Cell<usize>,
        /// What `forge config` would give as `out`; None: Foundry's default.
        out: Option<PathBuf>,
    }

    impl Forge for ProbeForge {
        fn out_dir(&self, _: &Path) -> Result<PathBuf> {
            Ok(self.out.clone().unwrap_or_else(|| PathBuf::from("out")))
        }
        fn build(&self, _: &Path) -> Result<crate::forge::BuildResult> {
            Ok(crate::forge::BuildResult {
                ok: true,
                output: String::new(),
            })
        }
        fn test(&self, _: &Path, _: &str) -> Result<TestResult> {
            // Built any other way, the probe makes Halmos compile the whole
            // project again: LoopFi's 311 files took 41 s.
            panic!("the asset probe must build as Halmos builds");
        }
        fn test_with_halmos_build(&self, repo: &Path, test_file: &str) -> Result<TestResult> {
            self.probes.set(self.probes.get() + 1);
            assert_eq!(test_file, "test/generated/PoolVault.asset.t.sol");
            let s = fs::read_to_string(repo.join(test_file))?;
            assert!(s.contains(r#"target = new PoolVault(address(m0), "AUSWEG", "AUSWEG");"#));
            Ok(self.answer.clone())
        }
    }

    /// OZ_VAULT_ABI with `ctor`, and the ERC-4626 functions it leaves out.
    fn full_vault_abi(ctor: &str) -> String {
        let a = |n: &str| format!(r#"{{"name":"{n}","type":"address","internalType":"address"}}"#);
        let n = |n: &str| format!(r#"{{"name":"{n}","type":"uint256","internalType":"uint256"}}"#);
        let f = |name: &str, inputs: &[String], out: &str, m: &str| {
            format!(
                r#"{{"type":"function","name":"{name}","inputs":[{}],"outputs":[{out}],"stateMutability":"{m}"}}"#,
                inputs.join(",")
            )
        };
        let (u, b) = (n(""), r#"{"name":"","type":"bool","internalType":"bool"}"#);
        let extra = [
            f("asset", &[], &a(""), "view"),
            f("mint", &[n("shares"), a("receiver")], &u, "nonpayable"),
            f(
                "withdraw",
                &[n("assets"), a("receiver"), a("owner")],
                &u,
                "nonpayable",
            ),
            f("maxRedeem", &[a("owner")], &u, "view"),
            f("maxWithdraw", &[a("owner")], &u, "view"),
            f("previewRedeem", &[n("shares")], &u, "view"),
            f("previewWithdraw", &[n("assets")], &u, "view"),
            f("transfer", &[a("to"), n("value")], b, "nonpayable"),
        ];
        let abi = vault_abi_with(ctor);
        assert!(abi.starts_with(r#"{"abi":["#));
        abi.replacen(
            r#"{"abi":["#,
            &format!(r#"{{"abi":[{},"#, extra.join(",")),
            1,
        )
    }

    fn pool_project(ctor: &str) -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir_all(dir.path().join("src")).unwrap();
        fs::write(dir.path().join("src/PoolVault.sol"), "// the vault\n").unwrap();
        let out = dir.path().join("out/PoolVault.sol");
        fs::create_dir_all(&out).unwrap();
        fs::write(out.join("PoolVault.json"), full_vault_abi(ctor)).unwrap();
        dir
    }

    fn prepare_with(dir: &Path, answer: TestResult) -> (Result<Prepared>, usize) {
        prepare_out(dir, answer, None)
    }
    fn prepare_out(
        dir: &Path,
        answer: TestResult,
        out: Option<PathBuf>,
    ) -> (Result<Prepared>, usize) {
        let forge = ProbeForge {
            answer,
            probes: std::cell::Cell::new(0),
            out,
        };
        let p = prepare(dir, Path::new("src/PoolVault.sol"), &forge, true, false);
        (p, forge.probes.get())
    }

    #[test]
    fn reads_the_vault_from_the_configured_output_directory() {
        // Noya sets `out = "artifactsFoundry"`, Exactly `out =
        // "artifacts/foundry"`: ausweg read ./out and stopped at "reading
        // ./out/Market.sol/Market.json: No such file or directory".
        let ok = |dir: &Path, out: Option<PathBuf>| {
            let (p, _) = prepare_out(dir, TestResult::default(), out);
            p.map(|p| p.out)
        };

        // Default: out/.
        let dir = pool_project(OZ_CTOR);
        assert_eq!(ok(dir.path(), None).unwrap(), PathBuf::from("out"));

        // Relative: the artifact is only under artifacts/foundry/.
        let custom = dir.path().join("artifacts/foundry");
        fs::create_dir_all(&custom).unwrap();
        fs::rename(
            dir.path().join("out/PoolVault.sol"),
            custom.join("PoolVault.sol"),
        )
        .unwrap();
        let e = ok(dir.path(), None).unwrap_err().to_string();
        assert!(e.contains("out/PoolVault.sol/PoolVault.json"), "{e}");
        assert_eq!(
            ok(dir.path(), Some("artifacts/foundry".into())).unwrap(),
            PathBuf::from("artifacts/foundry")
        );

        // Absolute: outside the project altogether.
        let elsewhere = tempfile::tempdir().unwrap();
        fs::rename(
            custom.join("PoolVault.sol"),
            elsewhere.path().join("PoolVault.sol"),
        )
        .unwrap();
        assert_eq!(
            ok(dir.path(), Some(elsewhere.path().to_path_buf())).unwrap(),
            elsewhere.path()
        );
    }

    #[test]
    fn halmos_is_told_the_output_directory() {
        // Halmos builds with the project's settings but reads `out` unless
        // told otherwise.
        let dir = tempfile::tempdir().unwrap();
        let args = dir.path().join("args");
        let halmos = dir.path().join("halmos");
        fs::write(
            &halmos,
            format!(
                "#!/bin/sh\nfor a in \"$@\"; do echo \"$a\"; done > {}\nexit 1\n",
                args.display()
            ),
        )
        .unwrap();
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&halmos, fs::Permissions::from_mode(0o755)).unwrap();
        let opts = ProveOptions {
            halmos: halmos.display().to_string(),
            forge_bin: "forge".into(),
            solver_timeout: 10,
            price: true,
            bound_amounts: false,
            mutation: false,
            max_mutants: 0,
            loop_bound: None,
            check: crate::smt::CheckMode::Off,
            check_timeout: 1,
        };
        for out in ["out", "artifacts/foundry", "/abs/build"] {
            let _ = run_halmos(dir.path(), Path::new(out), "PoolVaultProof", &opts, true);
            let a = fs::read_to_string(&args).unwrap();
            let a: Vec<&str> = a.lines().collect();
            let i = a
                .iter()
                .position(|x| *x == "--forge-build-out")
                .expect("--forge-build-out");
            assert_eq!(a[i + 1], out);
        }
    }

    #[test]
    fn asks_the_vault_when_names_do_not_settle_the_asset() {
        let dir = pool_project(POOL_CTOR);
        let probe = dir.path().join("test/generated/PoolVault.asset.t.sol");
        let found = TestResult {
            ran: true,
            passed: vec!["test_asset_is_0".into()],
            ..Default::default()
        };
        let (p, probes) = prepare_with(dir.path(), found);
        let p = p.unwrap();
        assert_eq!(probes, 1);
        assert!(
            p.proof
                .source
                .contains(r#"target = new PoolVault(address(asset), "AUSWEG", "AUSWEG");"#)
        );
        assert_eq!(
            p.proof.asset_argument.as_deref(),
            Some("_liquidityPool (argument 0)")
        );
        assert!(!probe.exists());

        // A vault that does not deploy that way keeps its refusal, with why.
        let reverted = TestResult {
            ran: true,
            failed: vec![crate::forge::Failure {
                name: "setUp".into(),
                reason: "EvmError: Revert".into(),
            }],
            ..Default::default()
        };
        let (p, probes) = prepare_with(dir.path(), reverted);
        let e = match p {
            Err(e) => e.to_string(),
            Ok(_) => panic!("a vault that reverts on deployment was taken"),
        };
        assert_eq!(probes, 1);
        assert!(
            e.contains("no constructor parameter takes the asset token, and deploying the vault did not settle it: the vault did not deploy"),
            "{e}"
        );
        assert!(!probe.exists());

        // Where the name settles it, as with OpenZeppelin's `IERC20 asset_`,
        // no probe runs.
        let dir = pool_project(OZ_CTOR);
        let (p, probes) = prepare_with(dir.path(), TestResult::default());
        let p = p.unwrap();
        assert_eq!(probes, 0);
        assert!(p.proof.asset_argument.is_none());
        assert!(
            p.proof
                .source
                .contains("target = new PoolVault(IERC20(address(asset)));")
        );
    }

    /// Concrete's ProtectStrategy (pilot 1): four constructor addresses
    /// besides the asset, each a holder the invariant counts.
    const PROTECT_CTOR: &str = r#"{"type":"constructor","inputs":[{"name":"baseAsset_","type":"address","internalType":"contract IERC20"},{"name":"feeRecipient_","type":"address","internalType":"address"},{"name":"owner_","type":"address","internalType":"address"},{"name":"claimRouter_","type":"address","internalType":"address"},{"name":"vault_","type":"address","internalType":"address"}],"stateMutability":"nonpayable"}"#;

    #[test]
    fn the_invariant_keeps_three_locals_however_many_holders() {
        let abi = Abi::parse(&full_vault_abi(PROTECT_CTOR)).unwrap();
        let p = render(
            "ProtectStrategy",
            "../../src/ProtectStrategy.sol",
            &abi,
            true,
            false,
        )
        .unwrap();
        assert_eq!(
            p.other_holders,
            ["feeRecipient", "owner", "claimRouter", "vault"]
        );
        let start = p.source.find("function _inv()").unwrap();
        let body = &p.source[start..start + p.source[start..].find("\n    }\n").unwrap()];
        // One local per balance made 16, and solc stopped with "Stack too deep".
        assert_eq!(body.matches("uint256 ").count(), 3, "{body}");
        // Every balance is still bounded and counted: 8 asset holders, 7 share holders.
        assert_eq!(
            body.matches("if (b > CAP) return false;").count(),
            15,
            "{body}"
        );
        for h in ["alice", "address(target)", "feeRecipient", "vault"] {
            assert!(body.contains(&format!("b = asset.balanceOf({h});")), "{h}");
        }
        for h in ["alice", "carol", "owner", "claimRouter", "vault"] {
            assert!(body.contains(&format!("b = target.balanceOf({h});")), "{h}");
        }
        assert!(!body.contains("b = target.balanceOf(address(target));"));
        assert_eq!(body.matches("held = b;").count(), 2);
        assert!(body.contains("if (held != supply) return false;"));
        assert!(body.contains("if (held != target.totalSupply()) return false;"));
        assert!(body.contains("if (target.totalAssets() < target.totalSupply()) return false;"));
    }
}

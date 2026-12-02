#!/usr/bin/env -S python3 -I
"""The ausweg evaluation runner.

    python3 -I eval/run.py --config eval/config.toml --targets <targets.toml> --out <dir>
        [--resume] [--shard K/N] [--only id,id]

For each target, in the order listed: copy the project, build it, run
`ausweg prove` with the frozen settings, replay each exit counterexample from
deployment, run ausweg's proof again with each of Halmos's own solvers in
place of `ausweg smt` (the solver baselines), then run the selected Gambit
mutants and replay each kill on the original and on the mutant. Every
command is saved with its arguments, working directory, environment, timing
and raw output, in execution order (events.jsonl), and so is every tool
executable it ran (each tool is reached through a logging shim in <out>/bin,
or, for the baselines' bitwuzla and cvc5, in <out>/solvers). Results go to
<out>/<target>/result.json and <out>/summary.json.

Budgets, per target (config.toml, [limits], says the same):
- target_seconds, by the clock: copying and building the target, and
  ausweg's run on it as audited. ausweg is stopped at its end.
- solver_seconds, by the clock, for each solver baseline: every check of
  ausweg's proof, run again with that solver. Each solver has its own.
- mutation_seconds, by the clock: choosing the functions, Gambit, and every
  mutant's copy, build and run. Each mutant gets an equal share of what is
  left, recomputed before it starts, so time one does not use goes to the
  rest. The clock waits while a kill is replayed. Nothing in it runs past
  its end.
- replay_seconds, by the work done: every replay search and replay for the
  target and its mutants. Each is charged what it took.
A target therefore takes at most target_seconds + solver_seconds for each
solver + mutation_seconds + replay_seconds, plus the runner's own
bookkeeping between them.

--resume skips targets that have a result.json, and redoes one that was
interrupted. --shard K/N runs every target whose position in the list, from
0, leaves K - 1 when divided by N. A resumed or sharded run refuses to go on
if its settings, targets, tools or runner commit differ from the first run's
in the same directory.
"""

import argparse
import collections
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import time
import traceback

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import files  # noqa: E402
import mutate  # noqa: E402
import proc  # noqa: E402
import replay  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
WRAPPER = os.path.join(HERE, "halmos_per_check.py")
REPORT_RESERVE = 60  # seconds kept, inside the target budget, for ausweg's report
MIN_START = 5  # a step with less time left than this is not started
# Environment variables a command keeps from the runner's own; every other
# one, such as AUSWEG_SMT_SOLVER, is dropped.
KEEP_ENV = ("HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "TMPDIR", "TERM")
SHIMS = {"forge": "forge", "halmos": "halmos", "z3": "z3", "yices-smt2": "yices"}
# The other binaries of the solver baselines. Their shims are in
# <out>/solvers, on no command's PATH: `ausweg smt` takes cvc5 or bitwuzla
# from PATH when z3 or yices is missing there, and ausweg's runs keep the
# solvers the smoke test ran them with.
SOLVER_SHIMS = {"bitwuzla": "bitwuzla", "cvc5": "cvc5"}
# Every tool a manifest records, each with its path and sha256.
TOOLS = ("ausweg", "gambit", *SHIMS, *SOLVER_SHIMS, "python3")
# A baseline's per-check wrapper stops its checks this long before the
# solver's budget ends, so that it records them before it is stopped.
WRAPPER_RESERVE = 5

REFUSALS = [
    r"not an ERC-4626 vault ausweg can prove",
    r"not an ERC-7540 vault ausweg can prove",
    r"constructor parameter .* has no default",
    r"no constructor parameter takes the asset token",
    r"the proof supports one asset token",
    r"supports no constructor addresses besides the asset",
    r"ausweg calls fulfillRedeem",
    r"does not cover that accounting yet",
    r"numbers its requests is not supported",
]


# ------------------------------------------------------------------ budgets

class Window:
    """A budget by the clock: every step in it ends by `end`."""

    def __init__(self, seconds):
        self.seconds = seconds
        self.start = time.monotonic()
        self.end = self.start + seconds

    def left(self):
        return self.end - time.monotonic()

    def can_start(self):
        return self.left() >= MIN_START


class ReplayBudget:
    """A budget of replay work only: each replay step may use what is left,
    and is charged what it took. Time spent on anything else is not charged."""

    def __init__(self, seconds):
        self.remaining = float(seconds)

    def left(self):
        return max(0.0, self.remaining)

    def step(self, fn):
        """Run fn(deadline). Returns (result, True), or (None, False) when
        too little is left to start."""
        if self.left() < MIN_START:
            return None, False
        t0 = time.monotonic()
        try:
            return fn(t0 + self.left()), True
        finally:
            self.remaining -= time.monotonic() - t0


# ---------------------------------------------------------------- the run

def real_path(cmd):
    p = shutil.which(cmd) or cmd
    return os.path.realpath(p)


def write_shim(shim, real):
    """A script that logs `real` to the command's exec log, then runs it."""
    with open(shim, "w") as f:
        f.write("#!/bin/sh\n"
                f"printf '%s\\n' '{real}' >> \"${{EVAL_EXEC_LOG:-/dev/null}}\"\n"
                f"exec '{real}' \"$@\"\n")
    os.chmod(shim, 0o755)


class Run:
    def __init__(self, cfg, out):
        self.cfg = cfg
        self.out = out
        self.events = os.path.join(out, "events.jsonl")
        self.bin = os.path.join(out, "bin")
        self.solvers = os.path.join(out, "solvers")
        os.makedirs(self.bin, exist_ok=True)
        os.makedirs(self.solvers, exist_ok=True)
        t = cfg["tools"]
        self.real = {name: real_path(t[key]["bin"]) for name, key in SHIMS.items()}
        self.real["python3"] = os.path.realpath(sys.executable)
        for name, real in self.real.items():
            write_shim(os.path.join(self.bin, name), real)
        for name, key in SOLVER_SHIMS.items():
            self.real[name] = real_path(t[key]["bin"])
            write_shim(os.path.join(self.solvers, name), self.real[name])
        self.forge = os.path.join(self.bin, "forge")
        self.halmos = os.path.join(self.bin, "halmos")
        self.base_env = {k: os.environ[k] for k in KEEP_ENV if k in os.environ}
        self.base_env["PATH"] = os.pathsep.join([self.bin, "/usr/bin", "/bin"])
        self.base_env["FOUNDRY_DYNAMIC_TEST_LINKING"] = "false"
        # forge 1.9 lints after every build, and a project with deny_warnings
        # then fails on lint findings (Sentiment: 151). Contest code predates
        # that step; it changes nothing that is compiled.
        self.base_env["FOUNDRY_LINT_LINT_ON_BUILD"] = "false"

    def env(self, extra=None, exec_log=None):
        e = dict(self.base_env)
        e["EVAL_EXEC_LOG"] = exec_log or os.path.join(self.out, "exec.log")
        e.update(extra or {})
        return e

    def shim(self, tool):
        """The shim name and path of a tool, by its key in config.toml."""
        for names, where in ((SHIMS, self.bin), (SOLVER_SHIMS, self.solvers)):
            for name, key in names.items():
                if key == tool:
                    return name, os.path.join(where, name)
        raise KeyError(f"config.toml has no tool {tool!r} with a shim")

    def cmd(self, argv, cwd, deadline, logdir, tag, extra_env=None, label=""):
        """Run a command until it ends or the monotonic deadline passes."""
        os.makedirs(logdir, exist_ok=True)
        exec_log = os.path.join(logdir, f"{tag}.exec.log")
        env = self.env(extra_env, exec_log)
        r = proc.run(argv, cwd, env, deadline, os.path.join(logdir, f"{tag}.stdout"),
                     os.path.join(logdir, f"{tag}.stderr"), label=label or tag)
        used = collections.Counter(files.read_lines(exec_log)) if os.path.exists(exec_log) else {}
        r["executables_used"] = dict(used)
        r["env"] = env
        with open(self.events, "a") as f:
            f.write(json.dumps(r) + "\n")
        return r


# ----------------------------------------------------------------- versions

def tool_versions(run):
    """Each tool's version as it reports it through its shim, its path and
    hash, against the frozen one."""
    cfg = run.cfg
    t = cfg["tools"]

    def first_line(argv):
        try:
            r = subprocess.run(argv, capture_output=True, text=True, timeout=60, env=run.env())
            return (r.stdout or r.stderr).strip().splitlines()[0]
        except (OSError, subprocess.SubprocessError, IndexError):
            return None

    def sha256(path):
        try:
            return files.sha256(path)
        except OSError:
            return None

    out = {name: {"path": real, "sha256": sha256(real)} for name, real in run.real.items()}
    ausweg = real_path(t["ausweg"]["bin"])
    gambit = real_path(t["gambit"]["bin"])
    out["ausweg"] = {"path": ausweg, "sha256": sha256(ausweg), "reported": first_line([ausweg, "--version"])}
    out["gambit"] = {"path": gambit, "sha256": sha256(gambit), "reported": None,
                     "note": "Gambit prints no version: config.toml gives its tag and commit"}
    out["halmos"]["reported"] = first_line([run.halmos, "--version"])
    out["z3"]["reported"] = first_line([os.path.join(run.bin, "z3"), "--version"])
    out["yices-smt2"]["reported"] = first_line([os.path.join(run.bin, "yices-smt2"), "--version"])
    for name in SOLVER_SHIMS:
        out[name]["reported"] = first_line([os.path.join(run.solvers, name), "--version"])
    try:
        forge_v = subprocess.run([run.forge, "--version"], capture_output=True, text=True, timeout=60,
                                 env=run.env()).stdout
    except (OSError, subprocess.SubprocessError):
        forge_v = ""
    out["forge"]["reported"] = forge_v.strip().splitlines()[0] if forge_v else None
    out["forge"]["commit"] = next((ln.split(":", 1)[1].strip() for ln in forge_v.splitlines()
                                   if ln.startswith("Commit SHA")), None)
    # Halmos also uses z3 in its own process, through the z3-solver module.
    shebang = (files.read_lines(run.real["halmos"]) or [""])[0]
    py = shebang[2:].strip().split()[0] if shebang.startswith("#!") else None
    out["halmos"]["z3_module"] = first_line([py, "-c", "import z3; print(z3.get_version_string())"]) if py else None
    names = [s["name"] for s in cfg.get("baselines", {}).get("solvers", [])]
    out["halmos"]["solvers"] = halmos_solvers(run, py, names) if py and names else None
    problems = []
    for name, want in (("ausweg", t["ausweg"]["version"]), ("halmos", t["halmos"]["version"]),
                       ("z3", t["z3"]["version"]), ("yices-smt2", t["yices"]["version"]),
                       ("forge", t["forge"]["version"]),
                       *((name, t[key]["version"]) for name, key in SOLVER_SHIMS.items())):
        got = out[name]["reported"] or ""
        if not got.startswith(want):
            problems.append(f"{name}: expected {want!r}, found {got!r}")
    problems += pin_problems(cfg, out)
    if out["forge"]["commit"] != t["forge"]["commit"]:
        problems.append(f"forge: expected commit {t['forge']['commit']}, found {out['forge']['commit']}")
    want_z3 = t["z3"]["version"].split()[-1]
    if not (out["halmos"]["z3_module"] or "").startswith(want_z3):
        problems.append(f"Halmos's z3 module: expected {want_z3}, found {out['halmos']['z3_module']!r}")
    problems += solver_problems(cfg, out["halmos"]["solvers"]) if names else []
    return out, problems


def pin_problems(cfg, out):
    """Each tool whose config.toml pins its binary's sha256, against the
    binary found."""
    problems = []
    for name, key in {**SHIMS, **SOLVER_SHIMS}.items():
        want = cfg["tools"].get(key, {}).get("sha256")
        if want and out.get(name, {}).get("sha256") != want:
            problems.append(f"{name}: expected the binary with sha256 {want}, "
                            f"found {out.get(name, {}).get('sha256')}")
    return problems


def halmos_solvers(run, py, names):
    """What the installed Halmos runs for each `--solver <name>`: its own name
    for the solver, the binary's file name and the arguments."""
    code = ("import json, sys\n"
            "from halmos.solvers import SOLVERS\n"
            "print(json.dumps({n: {'name': SOLVERS[n].name, 'binary': SOLVERS[n].binary_name,\n"
            "                      'arguments': SOLVERS[n].arguments} for n in sys.argv[1:] if n in SOLVERS}))\n")
    try:
        r = subprocess.run([py, "-I", "-c", code, *names], capture_output=True, text=True, timeout=60,
                           env=run.env())
        return json.loads(r.stdout)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None


def solver_problems(cfg, table):
    """Each solver baseline against the installed Halmos's `--solver`: the
    same binary, by name, and the same arguments."""
    problems = []
    for s in cfg["baselines"]["solvers"]:
        got = (table or {}).get(s["name"])
        if got is None:
            problems.append(f"solver {s['name']}: the installed Halmos has no such solver, or could not be asked")
            continue
        binary = os.path.basename(cfg["tools"][s["tool"]]["bin"])
        if got["binary"] != binary:
            problems.append(f"solver {s['name']}: Halmos runs {got['binary']!r}, and the tool {s['tool']} "
                            f"is {binary!r}")
        if got["arguments"] != s["arguments"]:
            problems.append(f"solver {s['name']}: Halmos gives it {got['arguments']}, config.toml {s['arguments']}")
    return problems


def runner_commit():
    def git(*a):
        try:
            r = subprocess.run(["git", "-C", HERE, *a], capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.SubprocessError):
            return None
        return r.stdout.strip() if r.returncode == 0 else None
    status = git("status", "--porcelain", "--", ".")
    return {"commit": git("rev-parse", "HEAD"), "eval_dir_changed_since": bool(status), "status": status}


# ------------------------------------------------------------------- proving

def prove(run, work, target, window, logdir, tag, mutant=False, only=None, hooks=None):
    """ausweg prove on one project copy, ending by the window's end. Returns
    its report, the Halmos wrapper's per-check record, and the run's record."""
    p = run.cfg["prove"]
    limits = dict(run.cfg["limits"])
    limits.update((hooks or {}).get("limits", {}))
    json_path = os.path.join(logdir, f"{tag}.report.json")
    record = os.path.join(logdir, f"{tag}.checks.jsonl")
    os.makedirs(logdir, exist_ok=True)
    for f in (json_path, record):
        if os.path.exists(f):
            os.remove(f)
    argv = [real_path(run.cfg["tools"]["ausweg"]["bin"]), "prove", "--contract", target, "--no-mutation",
            "--solver-timeout", str(limits["query_seconds"]),
            "--check-rewrite", p["mutant_check_rewrite"] if mutant else p["check_rewrite"],
            "--check-every", str(p["check_every"]), "--check-seed", str(p["check_seed"]),
            "--check-timeout", str(p["check_timeout"]),
            "--halmos", WRAPPER, "--forge-bin", run.forge, "--json", json_path]
    if p.get("loop") is not None:
        argv += ["--loop", str(p["loop"])]
    if p.get("bound_amounts"):
        argv.append("--bound-amounts")
    if not p.get("price", True):
        argv.append("--no-price")
    # The checks stop early enough for ausweg to write its report in time.
    reserve = min(REPORT_RESERVE, 0.2 * window.seconds)
    checks_end = time.time() + (window.end - reserve - time.monotonic())
    extra = {
        "EVAL_REAL_HALMOS": run.halmos,
        "EVAL_CHECK_CAP": str(limits["check_seconds"]),
        "EVAL_TARGET_DEADLINE": str(checks_end),
        "EVAL_CHECK_RECORD": record,
        "EVAL_LOG_DIR": os.path.join(logdir, f"{tag}.halmos"),
    }
    if run.cfg.get("runner", {}).get("dump_smt_queries"):
        extra["EVAL_DUMP_SMT"] = "1"
    if limits.get("branch_query_ms") is not None:
        extra["EVAL_BRANCH_TIMEOUT"] = f"{limits['branch_query_ms']}ms"
    if only:
        extra["EVAL_ONLY_CHECKS"] = ",".join(only)
    if mutant:
        extra["EVAL_EARLY_EXIT"] = "1"
        extra["EVAL_CHECK_ORDER"] = "exits-first"
    deadline = window.end
    if hooks and "runner_seconds" in hooks:
        deadline = min(deadline, time.monotonic() + hooks["runner_seconds"])
    r = run.cmd(argv, work, deadline, logdir, tag, extra_env=extra, label=f"ausweg prove {target} ({tag})")
    report = None
    if os.path.exists(json_path):
        try:
            report = files.read_json(json_path)
        except ValueError:
            report = None
    checks = []
    if os.path.exists(record):
        checks = [json.loads(ln) for ln in files.read_lines(record)]
    return {"report": report, "checks": checks, "run": r, "argv": argv, "asked": asked_checks(work, only)}


def asked_checks(work, only):
    """The checks of ausweg's proof file, or the subset a test asked for."""
    gen = os.path.join(work, "test", "generated")
    names = []
    for dirpath, _, fnames in os.walk(gen):
        for f in sorted(fnames):
            if f.endswith(".proof.t.sol"):
                names += re.findall(r"\bfunction\s+(check_\w+)\s*\(", files.read_text(os.path.join(dirpath, f)))
    names = list(dict.fromkeys(names))
    return [c for c in names if c in only] if only else names


def check_classes(result):
    """Each check's class, from ausweg's report and the wrapper's record:
    proved, counterexample, timeout, unfinished, incomplete, vacuous or
    error. A check with no result has no class."""
    classes = {}
    rep = (result["report"] or {}).get("reports") or []
    if rep:
        for c in rep[0].get("checks", []):
            classes[c["name"]] = {"proved": "proved", "counterexample": "counterexample",
                                  "timeout": "timeout", "incomplete": "incomplete",
                                  "vacuous": "vacuous"}.get(c["verdict"], "error")
    for c in result["checks"]:
        if c["outcome"].startswith(("unfinished", "not started")):
            classes[c["check"]] = "unfinished"
    if result["run"]["status"] != "exited":
        # Stopped by the runner: every check asked for and not finished is
        # unfinished, whether or not the wrapper got to record it.
        for c in result.get("asked", []):
            if classes.get(c) not in ("proved", "counterexample"):
                classes[c] = "unfinished"
    return classes


def mutant_class(result, classes, asked):
    """A mutant's class before replay. "counterexample" means a claimed kill.
    It survived only if ausweg reported and every check asked for was proved;
    anything missing or unfinished is inconclusive."""
    if any(classes.get(c) == "counterexample" for c in asked):
        return "counterexample"
    if result["report"] is None or not asked:
        return "inconclusive"
    if all(classes.get(c) == "proved" for c in asked):
        return "survived"
    return "inconclusive"


def refusal(result):
    rep = result["report"] or {}
    text = " ".join(json.dumps(f) for f in rep.get("failed", []))
    if not text and not rep.get("reports"):
        try:
            text = files.read_text(result["run"]["stderr"], errors="replace")[-4000:]
        except OSError:
            text = ""
    for pat in REFUSALS:
        if re.search(pat, text):
            return text.strip()[:600]
    return None


def target_class(result, classes, confirmed):
    if result["run"]["status"] != "exited" and not result["report"]:
        return "unfinished"
    if refusal(result):
        return "unsupported"
    if not (result["report"] or {}).get("reports"):
        return "other inconclusive"
    if any(v == "counterexample" for k, v in classes.items() if k in confirmed):
        return "confirmed counterexample"
    if any(v == "counterexample" for v in classes.values()):
        return "unconfirmed counterexample"
    rep = result["report"]["reports"][0]
    proved = rep.get("full_exit_proved") if "full_exit_proved" in rep else rep.get("liquidity_proved")
    asked = result.get("asked") or list(classes)
    if proved and asked and all(classes.get(c) == "proved" for c in asked):
        return "proved"
    for c in ("timeout", "unfinished", "incomplete"):
        if c in classes.values():
            return c
    return "other inconclusive"


# -------------------------------------------------------------------- replay

def confirm(run, project, target_path, contract, abi, checks, budget, logdir, tag, original=None, asset=None):
    """Search for each exit check's failure from deployment, and replay it,
    within the target's replay budget. Each failure is replayed as soon as a
    campaign finds it, before the search goes on for the others, so a check
    the search never breaks cannot spend the budget a found one needs. With
    `original`, a confirmation also needs the replay to pass there."""
    out = {}
    wanted = [c for c in checks if c in replay.PROPERTIES]
    for c in checks:
        if replay.erc7540_exit(c):
            out[c] = {"confirmed": False, "why": replay.NO_ERC7540_REPLAY}
        elif c not in replay.PROPERTIES:
            out[c] = {"confirmed": False, "why": "not an exit property: the replay checks exit properties only"}
    if not wanted:
        return out
    why = replay.install(project, target_path, contract, abi, asset)
    if why:
        return {c: {"confirmed": False, "why": f"no replay: {why}"} for c in wanted} | out
    if original:
        replay.install(original, target_path, contract, abi, asset)

    def replay_it(c, f, campaigns):
        name = f"AuswegEvalTrace_{re.sub(r'[^A-Za-z0-9_]', '_', tag)}_{c[len('check_exit_'):]}"
        trace = replay.write_trace(project, c, f, name)
        entry = {"search": {"seed": f["seed"], "reason": f["reason"], "calls": len(f["sequence"]),
                            "saved_sequence": f["saved"]},
                 "trace": trace, "campaigns": list(campaigns), "confirmed": False}
        out[c] = entry
        on_target, ran = budget.step(lambda deadline: replay.run_trace(
            project, trace, name, run.forge, run.env(), deadline, logdir, run.events,
            "mutant" if original else "target"))
        if not ran:
            entry["why"] = "the target's replay budget was spent before the replay"
            return
        entry["on_target"] = on_target
        if not original:
            entry["confirmed"] = on_target["exit_failed"]
            return
        on_original, ran = budget.step(lambda deadline: replay.run_trace(
            original, trace, name, run.forge, run.env(), deadline, logdir, run.events, "original"))
        if not ran:
            entry["why"] = "the target's replay budget was spent before the replay on the original"
            return
        entry["on_original"] = on_original
        entry["confirmed"] = on_target["exit_failed"] and on_original["passed"]

    remaining, campaigns, seed = list(wanted), [], run.cfg["replay"]["first_seed"]
    while remaining:
        got, ran = budget.step(lambda deadline: replay.search(
            project, remaining, deadline, run.cfg["replay"], run.forge, run.env(), logdir, run.events, seed,
            first=True))
        if not ran:
            break
        found, more = got
        campaigns += more
        for c in [c for c in remaining if c in found]:
            replay_it(c, found[c], campaigns)
        remaining = [c for c in remaining if c not in found]
        if not found or not more:
            break
        seed = more[-1]["seed"] + 1
    for c in remaining:
        out[c] = ({"confirmed": False, "why": "the search found no failure within the budget",
                   "campaigns": campaigns} if campaigns else
                  {"confirmed": False, "why": "the target's replay budget was spent"})
    return out


# ---------------------------------------------------------- solver baselines

def halmos_class(entry):
    """A check's class from its result in Halmos's JSON, by ausweg's rule
    (src/prove.rs, parse_results): exit code 0 is a proof only when Halmos
    counted the paths its loop bound cut and the count is 0; 1 is a
    counterexample, 2 a timeout, 4 vacuous, and anything else an error."""
    code = entry.get("exitcode")
    if type(code) is not int:
        return "error"
    if code == 0:
        bounded = entry.get("num_bounded_loops")
        return "proved" if type(bounded) is int and bounded == 0 else "incomplete"
    return {1: "counterexample", 2: "timeout", 4: "vacuous"}.get(code, "error")


def baseline_classes(records, asked, stopped):
    """Each check's class in a baseline, from the wrapper's record: unfinished
    as check_classes reads ausweg's, and a completed check by ausweg's rule.
    A check asked for with no record is unfinished if the run was stopped,
    and an error if not."""
    classes = {}
    for rec in records:
        outcome = rec.get("outcome", "")
        codes, bounded = rec.get("halmos_exitcodes") or [], rec.get("num_bounded_loops") or []
        if outcome.startswith(("unfinished", "not started")):
            classes[rec["check"]] = "unfinished"
        elif outcome == "completed" and len(codes) == 1 and len(bounded) == 1:
            classes[rec["check"]] = halmos_class({"exitcode": codes[0], "num_bounded_loops": bounded[0]})
        else:
            classes[rec["check"]] = "error"
    for c in asked:
        classes.setdefault(c, "unfinished" if stopped else "error")
    return classes


def with_solver(args, command, query_seconds):
    """ausweg's Halmos arguments with another solver command, and with
    Halmos's own query limit in place of ausweg's. None unless they hold
    exactly one --solver-command to replace, and no --solver."""
    flags = ("--solver-command", "--solver-timeout-assertion")
    if args.count(flags[0]) != 1 or args.count(flags[1]) > 1 or any(
            a == "--solver" or a.startswith(tuple(f + "=" for f in ("--solver", *flags))) for a in args):
        return None
    out = list(args)
    for flag, value in zip(flags, (command, f"{query_seconds}s")):
        if flag not in out:
            out += [flag, value]
            continue
        i = out.index(flag)
        if i + 1 == len(out) or out[i + 1].startswith("--"):
            return None
        out[i + 1] = value
    return out


def solver_baselines(run, work, clean, classes, limits, logs, hooks):
    """Halmos's own solvers, as controls on ausweg's proof (Step 23): every
    check of the proof again, through the per-check wrapper, with the
    arguments ausweg gave Halmos and each solver in place of `ausweg smt`.
    Each solver runs as Halmos's `--solver <name>` would, as its pinned binary
    with Halmos's own arguments for it, under the same branch, query and check
    limits, within its own solver_seconds, whatever ausweg found. A baseline
    is not a detector and nothing in it is replayed: a check that one solver
    proved and the other refuted is a disagreement, to examine.

    For the runner's own tests, test_hooks can name the solvers to run
    (baseline_solvers) and the checks they run (baseline_checks)."""
    args = next((r["args"] for r in clean["checks"] if r.get("args")), None)
    if args is None:
        return {"not_run": "ausweg ran Halmos on no check, so there is no proof to run again"}
    picked = hooks.get("baseline_checks")
    asked = [c for c in clean.get("asked") or [] if picked is None or c in picked]
    only = picked or hooks.get("only_checks")
    subset = hooks.get("baseline_solvers")
    out = {"halmos_args": args, "solvers": {}, "disagreements": []}
    for s in run.cfg["baselines"]["solvers"]:
        name = s["name"]
        shim_name, shim = run.shim(s["tool"])
        command = shlex.join([shim, *s["arguments"]])
        real = run.real[shim_name]
        try:
            digest = files.sha256(real)
        except OSError:
            digest = None
        rec = out["solvers"][name] = {
            "tool": s["tool"], "binary": {"path": real, "sha256": digest},
            "arguments": s["arguments"], "solver_command": command, "budget_seconds": limits["solver_seconds"]}
        if subset is not None and name not in subset:
            rec["not_run"] = "the smoke test runs only " + (", ".join(subset) or "no solver") + " here"
            continue
        halmos_args = with_solver(args, command, limits["query_seconds"])
        if halmos_args is None:
            rec["not_run"] = "ausweg's Halmos arguments do not hold the one --solver-command to replace"
            continue
        window = Window(limits["solver_seconds"])
        if not window.can_start():
            rec["not_run"] = "the solver's budget is too short to start"
            continue
        tag = f"baseline-{name}"
        record = os.path.join(logs, f"{tag}.checks.jsonl")
        json_path = os.path.join(logs, f"{tag}.json")
        for f in (record, json_path):
            if os.path.exists(f):
                os.remove(f)
        extra = {
            "EVAL_REAL_HALMOS": run.halmos,
            "EVAL_CHECK_CAP": str(limits["check_seconds"]),
            "EVAL_TARGET_DEADLINE": str(time.time() + (window.end - WRAPPER_RESERVE - time.monotonic())),
            "EVAL_CHECK_RECORD": record,
            "EVAL_LOG_DIR": os.path.join(logs, f"{tag}.halmos"),
        }
        if run.cfg.get("runner", {}).get("dump_smt_queries"):
            extra["EVAL_DUMP_SMT"] = "1"
        if limits.get("branch_query_ms") is not None:
            extra["EVAL_BRANCH_TIMEOUT"] = f"{limits['branch_query_ms']}ms"
        if only:
            extra["EVAL_ONLY_CHECKS"] = ",".join(only)
        argv = [WRAPPER, *halmos_args, "--json-output", json_path]
        r = run.cmd(argv, work, window.end, logs, tag, extra_env=extra, label=f"solver baseline {name}")
        records = [json.loads(ln) for ln in files.read_lines(record)] if os.path.exists(record) else []
        got = baseline_classes(records, asked, r["status"] != "exited")
        runs = {x["check"]: (x.get("executables_used") or {}).get(real, 0) for x in records}
        rec.update({
            "argv": argv,
            "run": {k: r[k] for k in ("seconds", "status", "returncode", "left_running_and_stopped",
                                      "still_running_after_stop", "executables_used")},
            "budget_left": round(window.left(), 3),
            "checks": got,
            "counts": dict(sorted(collections.Counter(got.values()).items())),
            # How many times each check ran the solver: a check Halmos decided
            # with no query is decided alike by every solver.
            "solver_runs": {c: runs.get(c, 0) for c in got},
            "wrapper_checks": records,
        })
        for c, v in got.items():
            if {v, classes.get(c)} == {"proved", "counterexample"}:
                out["disagreements"].append({"check": c, "solver": name, "by_ausweg_smt": classes.get(c),
                                             "by_solver": v})
    return out


# ------------------------------------------------------------------- targets

def forge_out(run, work, deadline, logdir):
    """The project's configured output directory, as forge config gives it
    (relative to `work` unless absolute), or "out" when it cannot be read."""
    c = run.cmd([run.forge, "config", "--json"], work, deadline, logdir, "out-config",
                label="forge config (for the output directory)")
    if c["status"] == "exited" and c["returncode"] == 0:
        try:
            out = json.loads(files.read_text(os.path.join(logdir, "out-config.stdout")))["out"]
            if isinstance(out, str) and out:
                return out
        except (OSError, ValueError, KeyError, TypeError):
            pass
    return "out"


def build(run, work, deadline, logdir, tag):
    """True if the project builds, False if it does not, None if there was
    no time left to start."""
    if deadline - time.monotonic() < MIN_START:
        return None
    r = run.cmd([run.forge, "build", "--ast"], work, deadline, logdir, tag, label=f"forge build ({tag})")
    if r["status"] != "exited":
        return None
    return r["returncode"] == 0


# Directories whose Solidity files the imports-only repair always leaves
# alone, besides the project's configured libraries, output and cache.
NOT_PROJECT_SOURCES = {"lib", "node_modules", "out", "cache"}


def prune_to(work, keep, protected=()):
    """Remove every Solidity file of the project's own that is not in `keep`
    (paths relative to `work`). Files under NOT_PROJECT_SOURCES or under a
    `protected` directory (relative to `work`: the configured libraries,
    output and cache) stay. Returns the removed paths, sorted."""
    roots = {os.path.normpath(d) for d in protected} | NOT_PROJECT_SOURCES
    removed = []
    for root, dirs, names in os.walk(work):
        rel_root = os.path.relpath(root, work)
        dirs[:] = [d for d in dirs if not d.startswith(".")
                   and os.path.normpath(os.path.join(rel_root, d)) not in roots]
        for n in names:
            rel = os.path.normpath(os.path.join(rel_root, n))
            if n.endswith(".sol") and rel not in keep:
                os.remove(os.path.join(root, n))
                removed.append(rel)
    return sorted(removed)


def compiled_sources(work, out_dir):
    """The source paths in the build's metadata, normalised, or None when it
    has none to read."""
    info = os.path.join(work, out_dir, "build-info")
    keep = set()
    for f in sorted(os.listdir(info)) if os.path.isdir(info) else []:
        if f.endswith(".json"):
            try:
                paths = files.read_json(os.path.join(info, f)).get("source_id_to_path", {}).values()
            except (OSError, ValueError):
                return None
            keep.update(os.path.normpath(p) for p in paths)
    return keep or None


def imports_only(run, work, contract, deadline, logdir):
    """The setup repair that keeps the pinned configuration: build only the
    target and the files it imports, then remove the project's other
    Solidity files, so every later build (ausweg's, Halmos's, the replay's,
    each mutant's) selects the same files. Dependency versions and compiler
    settings are untouched, and a missing file inside the target's import
    graph still fails the build. Nothing is removed unless the build's
    metadata names the target, and the configured libraries, output and
    cache are never touched. Returns (built, record) as build() does."""
    rec = {"repair": "build only the target and its imports",
           "command": ["forge", "build", "--ast", contract]}
    if deadline - time.monotonic() < MIN_START:
        return None, rec
    c = run.cmd([run.forge, "config", "--json"], work, deadline, logdir, "build-config",
                label="forge config (for the imports-only repair)")
    if c["status"] != "exited":
        rec["result"] = "no time left while reading forge config"
        return None, rec
    try:
        cfg = json.loads(files.read_text(os.path.join(logdir, "build-config.stdout")))
        out_dir, cache_dir, libs = cfg["out"], cfg["cache_path"], list(cfg["libs"])
    except (OSError, ValueError, KeyError, TypeError):
        cfg = None
    if c["returncode"] != 0 or cfg is None:
        rec["result"] = "repair unavailable: forge config did not give the output and library directories"
        return False, rec
    rel = lambda d: os.path.normpath(os.path.relpath(os.path.join(work, d), work))
    protected = [rel(d) for d in [out_dir, cache_dir, *libs]]
    if any(p.startswith("..") for p in protected):
        rec["result"] = "repair unavailable: a library, output or cache directory lies outside the project"
        return False, rec
    rec["protected"] = sorted(protected)
    if "." in protected:
        rec["result"] = "repair unavailable: a library, output or cache directory is the project root"
        return False, rec
    # Clearing stale outputs must not remove sources before the import graph
    # has been checked, or erase a library needed by later proof/replay builds.
    libraries = [os.path.join(work, d) for d in libs]
    for d in (out_dir, cache_dir):
        directory = os.path.join(work, d)
        if any(mutate.inside(directory, library) for library in libraries) or any(
                name.endswith(".sol") for _, _, names in os.walk(directory) for name in names):
            rec["result"] = "repair unavailable: an output or cache directory contains sources or a library"
            return False, rec
    if deadline - time.monotonic() < MIN_START:
        rec["result"] = "no time left before the target-only build"
        return None, rec
    for d in (out_dir, cache_dir):
        shutil.rmtree(os.path.join(work, d), ignore_errors=True)
    if deadline - time.monotonic() < MIN_START:
        rec["result"] = "no time left before the target-only build"
        return None, rec
    r = run.cmd([run.forge, "build", "--ast", contract], work, deadline, logdir, "build-imports",
                label="forge build (target and its imports)")
    if r["status"] != "exited":
        return None, rec
    if r["returncode"] != 0:
        rec["result"] = "the target's own imports do not build"
        return False, rec
    keep = compiled_sources(work, out_dir)
    if not keep or os.path.normpath(contract) not in keep:
        rec["result"] = "repair unavailable: the build's metadata does not name the target"
        return False, rec
    rec["sources"] = sorted(keep)
    rec["removed"] = prune_to(work, keep, protected)
    built = build(run, work, deadline, logdir, "build-repaired")
    rec["result"] = {True: "builds", False: "does not build", None: "no time left"}[built]
    return built, rec


def run_target(run, t, original_hash):
    """One target, from the original project, whose hash the caller took."""
    tid = t["id"]
    tdir = os.path.join(run.out, tid)
    logs = os.path.join(tdir, "logs")
    os.makedirs(logs, exist_ok=True)
    hooks = t.get("test_hooks", {})
    limits = dict(run.cfg["limits"])
    limits.update(hooks.get("limits", {}))
    res = {"id": tid, "contract": t["contract"], "label": t.get("label"), "test_hooks": hooks}
    started = time.monotonic()
    window = Window(limits["target_seconds"])
    work = os.path.join(tdir, "work")
    shutil.rmtree(work, ignore_errors=True)
    mutate.copy_project(t["project"], work)
    built = build(run, work, window.end, logs, "build")
    if built is False:
        built, res["setup_repair"] = imports_only(run, work, t["contract"], window.end, logs)
    if not built:
        res["class"] = "other inconclusive" if built is False else "unfinished"
        res["why"] = "the project does not build" if built is False else "the target's budget was spent"
        res["baselines"] = {"not_run": f"no proof to run again: {res['why']}"}
        return finish(res, t, original_hash, started, window, tdir)
    name = os.path.splitext(os.path.basename(t["contract"]))[0]
    out_dir = forge_out(run, work, window.end, logs)
    artifact = os.path.join(out_dir, os.path.basename(t["contract"]), f"{name}.json")
    res["artifact"] = artifact
    if not os.path.isfile(os.path.join(work, artifact)):
        res["class"] = "other inconclusive"
        res["why"] = f"the build has no contract {name} from {t['contract']} (no {artifact})"
        res["baselines"] = {"not_run": f"no proof to run again: {res['why']}"}
        return finish(res, t, original_hash, started, window, tdir)
    abi = files.read_json(os.path.join(work, artifact))["abi"]
    if not window.can_start():
        res.update({"class": "unfinished", "why": "the target's budget was spent before the proof",
                    "baselines": {"not_run": "no proof to run again: the target's budget was spent before it"}})
        return finish(res, t, original_hash, started, window, tdir)
    clean = prove(run, work, t["contract"], window, logs, "prove", only=hooks.get("only_checks"), hooks=hooks)
    classes = check_classes(clean)
    replay_budget = ReplayBudget(limits["replay_seconds"])
    claimed = [c for c, v in classes.items() if v == "counterexample"]
    confirmations = confirm(run, work, t["contract"], name, abi, claimed, replay_budget, logs, "target",
                            asset=replay.asset_index(clean["report"]))
    confirmed = {c for c, v in confirmations.items() if v.get("confirmed")}
    res.update({
        "class": target_class(clean, classes, confirmed),
        "checks": {c: ("confirmed counterexample" if c in confirmed else
                       "unconfirmed counterexample" if v == "counterexample" else v)
                   for c, v in classes.items()},
        "replays": confirmations,
        "refusal": refusal(clean),
        "verdict": {k: ((clean["report"] or {}).get("reports") or [{}])[0].get(k)
                    for k in ("full_exit_proved", "full_exit_withheld", "liquidity_proved", "withheld")},
        "prove": {"argv": clean["argv"], "seconds": clean["run"]["seconds"], "status": clean["run"]["status"],
                  "returncode": clean["run"]["returncode"],
                  "left_running_and_stopped": clean["run"]["left_running_and_stopped"],
                  "still_running_after_stop": clean["run"]["still_running_after_stop"],
                  "executables_used": clean["run"]["executables_used"],
                  "wrapper_checks": clean["checks"]},
    })
    res["baselines"] = ({"not_run": "ausweg does not support the target"} if res["refusal"] else
                        solver_baselines(run, work, clean, classes, limits, logs, hooks))
    if t.get("mutate"):
        res["mutation"] = run_mutants(run, t, work, name, abi, classes, replay_budget, logs, hooks, limits,
                                      out_dir=out_dir)
    res["replay_seconds_left"] = round(replay_budget.left(), 3)
    return finish(res, t, original_hash, started, window, tdir)


# What archive() keeps of each project copy (the target's and each mutant's).
ARCHIVED_DIRS = (os.path.join("test", "generated"), os.path.join("test", "eval-replay"))


def archive(tdir):
    """Keep what the records need from the project copies under `tdir`, so a
    bundle without the copies is complete: the generated proofs and replay
    tests go to <tdir>/archive/<copy>/..., and every SMT query directory
    Halmos dumped (<tag>.halmos/smt) goes, compressed, to
    <tdir>/archive/smt-queries.tar.gz and is then removed. Returns what it
    kept."""
    out = os.path.join(tdir, "archive")
    copies = [os.path.join(tdir, "work")]
    mutants = os.path.join(tdir, "mutants")
    if os.path.isdir(mutants):
        copies += [os.path.join(mutants, m) for m in sorted(os.listdir(mutants))]
    kept = {"sources": [], "smt_queries": None}
    for c in copies:
        for d in ARCHIVED_DIRS:
            src = os.path.join(c, d)
            if os.path.isdir(src):
                rel = os.path.relpath(src, tdir)
                shutil.copytree(src, os.path.join(out, rel), dirs_exist_ok=True)
                kept["sources"].append(rel)
    dumps = []
    for root, dirs, _ in os.walk(os.path.join(tdir, "logs")):
        if os.path.basename(root) == "smt" and root.endswith(f".halmos{os.sep}smt"):
            dumps.append(root)
            dirs[:] = []
    if dumps:
        os.makedirs(out, exist_ok=True)
        path = os.path.join(out, "smt-queries.tar.gz")
        with tarfile.open(path, "w:gz") as tar:
            for d in sorted(dumps):
                tar.add(d, arcname=os.path.relpath(d, tdir))
        for d in dumps:
            shutil.rmtree(d, ignore_errors=True)
        kept["smt_queries"] = {"file": os.path.relpath(path, tdir), "bytes": os.path.getsize(path),
                               "dirs": len(dumps)}
    return kept


def finish(res, t, original_hash, started, window, tdir):
    res["archive"] = archive(tdir)
    res["original_unchanged"] = mutate.tree_hash(t["project"]) == original_hash
    res["seconds"] = round(time.monotonic() - started, 3)
    res["target_budget_left"] = round(window.left(), 3)
    return res


def share(window, left):
    """A mutant's share of the mutation budget (Step 23): what is left of it,
    divided by the `left` mutants not yet tried, so time one does not use goes
    to those after it. The mutant's copy, build and run come out of its share;
    a share too short to start leaves the mutant not run."""
    return Window(max(window.left(), 0.0) / left)


def run_mutants(run, t, work, name, abi, classes, replay_budget, logs, hooks, limits, out_dir="out"):
    window = Window(limits["mutation_seconds"])
    proved = [c for c, v in classes.items() if v == "proved"]
    out = {"selection": None, "mutants": []}
    if not proved:
        out["note"] = "no check was proved on the target as audited, so no mutant can break a proof"
    sel = mutate.select(work, t["contract"], name)
    out["selection"] = [{"file": f, "contract": c, "function": fn} for f, c, fn in sel]

    def cmd(argv, cwd, tag, label):
        # Every command of the mutation step, under its budget.
        if not window.can_start():
            return None
        return run.cmd(argv, cwd, window.end, logs, tag, label=label)

    m = run.cfg["mutation"]
    solc = mutate.solc_for(work, run.forge, cmd)
    if "error" in solc:
        out["not_run"] = solc["error"]
        allm = []
    else:
        allm = mutate.generate(work, sel, os.path.join(os.path.dirname(work), "gambit"),
                               real_path(run.cfg["tools"]["gambit"]["bin"]), solc["path"], solc["remappings"],
                               cmd, operators=m["operators"])
    picked = mutate.sample(allm, m["max_mutants"], m["seed"])
    out.update(generated=len([x for x in allm if "error" not in x]),
               gambit_errors=[x for x in allm if "error" in x], selected=len(picked), solc=solc.get("version"))
    stop_after = hooks.get("stop_after_confirmed_kills")
    kills = 0
    for k, mu in enumerate(picked):
        entry = {"n": k, "file": mu["file"], "gambit_id": mu["gambit_id"], "description": mu["description"],
                 "diff": mu["diff"]}
        out["mutants"].append(entry)
        if not proved:
            entry["class"] = "not run: nothing proved on the original"
            continue
        if stop_after and kills >= stop_after:
            entry["class"] = "not run: the smoke test stops at its first confirmed kill"
            continue
        mine = share(window, len(picked) - k)
        entry["share"] = {"allocation_seconds": round(mine.seconds, 3)}

        def stop(why, cls=None):
            entry["share"].update(seconds=round(time.monotonic() - mine.start, 3), stopped=why)
            if cls:
                entry["class"] = cls

        if not mine.can_start():
            stop("too short to start", "not run: its share of the mutation budget was too short to start")
            continue
        mdir = os.path.join(os.path.dirname(work), "mutants", f"m{k:03d}")
        shutil.rmtree(mdir, ignore_errors=True)
        mutate.copy_project(work, mdir)
        mutate.apply(mdir, mu)
        mlogs = os.path.join(logs, f"mutant{k:03d}")
        built = build(run, mdir, mine.end, mlogs, "build")
        if built is None:
            stop("its share ended in the build", "not run: its share of the mutation budget ended in the build")
            continue
        if built is False:
            stop("does not compile", "does not compile")
            continue
        if not mine.can_start():
            stop("its share ended before the proof",
                 "not run: its share of the mutation budget ended before the proof")
            continue
        r = prove(run, mdir, t["contract"], mine, mlogs, "prove", mutant=True, only=proved)
        mclasses = check_classes(r)
        entry["checks"] = mclasses
        entry["run"] = {"status": r["run"]["status"], "returncode": r["run"]["returncode"],
                        "seconds": r["run"]["seconds"], "report": r["report"] is not None}
        cls = mutant_class(r, mclasses, proved)
        stop("a counterexample" if cls == "counterexample" else
             "its share ended" if r["run"]["status"] != "exited" or "unfinished" in [mclasses.get(c) for c in proved]
             else "finished")
        if cls == "counterexample":
            broken = [c for c in proved if mclasses.get(c) == "counterexample"]
            paused = time.monotonic()
            conf = confirm(run, mdir, t["contract"], name, abi, broken, replay_budget, mlogs, f"m{k:03d}",
                           original=work, asset=replay.asset_index(r["report"]))
            # The replays are charged to the replay budget: the mutation clock
            # waits for them, so they take nothing from the mutants after.
            window.end += time.monotonic() - paused
            entry["replays"] = conf
            entry["class"] = ("killed, confirmed" if any(v.get("confirmed") for v in conf.values())
                              else "killed, unconfirmed")
            kills += entry["class"] == "killed, confirmed"
        else:
            entry["class"] = cls
        shutil.rmtree(os.path.join(mdir, out_dir), ignore_errors=True)
    cl = [x.get("class") for x in out["mutants"]]
    compiling = [c for c in cl if c != "does not compile"]
    out["counts"] = {c: cl.count(c) for c in sorted(set(cl))}
    out["kill_rate"] = {"confirmed_kills": cl.count("killed, confirmed"), "out_of": len(compiling),
                        "note": "every selected mutant that compiles, run or not"}
    out["budget_left"] = round(window.left(), 3)
    return out


# --------------------------------------------------------------- run control

def shard_of(targets, shard):
    if not shard:
        return targets
    k, n = (int(x) for x in shard.split("/"))
    if not 1 <= k <= n:
        raise SystemExit(f"--shard {shard}: K must be between 1 and N")
    return [t for i, t in enumerate(targets) if i % n == k - 1]


def file_hash(path):
    return files.sha256(path)


def finished(path):
    """A target's result is there and whole."""
    try:
        files.read_json(path)
        return True
    except (OSError, ValueError):
        return False


def changed_sources(out, targets):
    """Finished targets whose project, dependencies included, no longer hashes
    as it did when the target ran."""
    now, changed = {}, []
    for t in targets:
        done = os.path.join(out, t["id"], "result.json")
        if not finished(done):
            continue
        p = os.path.realpath(t["project"])
        if p not in now:
            now[p] = mutate.tree_hash(p)
        if files.read_json(done).get("project_sha256") != now[p]:
            changed.append(t["id"])
    return changed


def same_run(first, now):
    """What differs between the first run in a directory and this one."""
    diffs = []
    for key in ("config_sha256", "targets_sha256"):
        if first.get(key) != now.get(key):
            diffs.append(key)
    for name, tool in now["tools"].items():
        was = first["tools"].get(name, {})
        if was.get("sha256") != tool.get("sha256") or was.get("reported") != tool.get("reported"):
            diffs.append(f"tool {name}")
    if first["runner"].get("commit") != now["runner"].get("commit") or \
            first["runner"].get("status") != now["runner"].get("status"):
        diffs.append("runner commit")
    if first.get("shard") != now.get("shard"):
        diffs.append("shard")
    return diffs


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", required=True)
    ap.add_argument("--targets", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--only", help="run only these target ids, comma-separated")
    ap.add_argument("--shard", help="K/N: this machine's share of the targets")
    ap.add_argument("--resume", action="store_true", help="skip targets with a result; redo interrupted ones")
    a = ap.parse_args(argv)
    cfg = files.read_toml(a.config)
    targets = files.read_toml(a.targets)["target"]
    if a.only:
        targets = [t for t in targets if t["id"] in a.only.split(",")]
    targets = shard_of(targets, a.shard)
    os.makedirs(a.out, exist_ok=True)
    subreaper = proc.become_subreaper()
    run = Run(cfg, a.out)
    versions, problems = tool_versions(run)
    manifest = {
        "started": time.time(), "config_file": os.path.abspath(a.config), "config_sha256": file_hash(a.config),
        "config": cfg, "targets_file": os.path.abspath(a.targets), "targets_sha256": file_hash(a.targets),
        "targets": [t["id"] for t in targets], "shard": a.shard, "resume": a.resume,
        "tools": versions, "version_problems": problems, "runner": runner_commit(),
        "host": {"platform": platform.platform(), "cpus": os.cpu_count(), "python": sys.version,
                 "subreaper": subreaper},
        "environment": run.base_env,
    }
    mdir = os.path.join(a.out, "manifests")
    os.makedirs(mdir, exist_ok=True)
    earlier = sorted(os.listdir(mdir))
    if earlier:
        if not a.resume:
            raise SystemExit(f"{a.out} holds an earlier run: use --resume to go on with it, or a new directory")
        diffs = same_run(files.read_json(os.path.join(mdir, earlier[0])), manifest)
        if diffs:
            raise SystemExit("this run differs from the first one in the same directory: " + ", ".join(diffs))
        changed = changed_sources(a.out, targets)
        if changed:
            raise SystemExit("these targets' sources changed since their results were made: " + ", ".join(changed)
                             + f"\nstart a new directory, or remove their directories in {a.out} to run them again")
    files.write_json(os.path.join(mdir, f"{len(earlier) + 1:03d}.json"), manifest)
    if problems and not cfg["runner"].get("allow_version_mismatch"):
        raise SystemExit("tool versions differ from the frozen ones:\n  " + "\n  ".join(problems))
    for t in targets:
        tdir = os.path.join(a.out, t["id"])
        done = os.path.join(tdir, "result.json")
        if a.resume and finished(done):
            print(f"== {t['id']}: done in an earlier run", flush=True)
            continue
        if os.path.exists(tdir):
            # Interrupted, or not resumed: start the target again.
            shutil.rmtree(tdir)
        print(f"== {t['id']}", flush=True)
        project_hash = mutate.tree_hash(t["project"])
        try:
            r = run_target(run, t, project_hash)
        except Exception:
            # One target's failure in the runner itself is that target's
            # result; the shard goes on with the others.
            r = {"id": t["id"], "contract": t["contract"], "label": t.get("label"), "class": "runner error",
                 "why": "the runner raised an exception (see error)", "error": traceback.format_exc(),
                 "baselines": {"not_run": "no proof to run again: the runner raised an exception"}}
        r["project_sha256"] = project_hash
        os.makedirs(tdir, exist_ok=True)
        files.write_json(done, r)
        print(f"   {r['class']}" + (f" ({r.get('why')})" if r.get("why") else ""), flush=True)
        for d in (r.get("baselines") or {}).get("disagreements", []):
            print(f"   disagreement on {d['check']}: ausweg smt {d['by_ausweg_smt']}, "
                  f"{d['solver']} {d['by_solver']}", flush=True)
    results = [files.read_json(os.path.join(a.out, t["id"], "result.json")) for t in targets
               if os.path.exists(os.path.join(a.out, t["id"], "result.json"))]
    summary = {"finished": time.time(), "shard": a.shard,
               "targets": {r["id"]: {"class": r["class"], "checks": r.get("checks"),
                                     "mutation": (r.get("mutation") or {}).get("counts"),
                                     "kill_rate": (r.get("mutation") or {}).get("kill_rate"),
                                     "baselines": baseline_summary(r),
                                     "original_unchanged": r.get("original_unchanged"),
                                     "project_sha256": r.get("project_sha256"),
                                     "seconds": r.get("seconds")} for r in results}}
    files.write_json(os.path.join(a.out, "summary.json"), summary)


def baseline_summary(result):
    """A target's solver baselines, for a summary: each solver's classes,
    counts and solver runs per check, or why it did not run, and every
    disagreement."""
    b = result.get("baselines") or {"not_run": "the result has no baselines"}
    if "not_run" in b:
        return {"not_run": b["not_run"]}
    return {"solvers": {n: {"not_run": s["not_run"]} if "not_run" in s else
                        {"checks": s["checks"], "counts": s["counts"], "solver_runs": s.get("solver_runs"),
                         "seconds": s["run"]["seconds"]}
                        for n, s in b["solvers"].items()},
            "disagreements": b["disagreements"]}


if __name__ == "__main__":
    main()

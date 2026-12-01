# Lean proofs for `ausweg smt`

`ausweg smt` rewrites Halmos's bit-vector queries into integer arithmetic. The
rewrite is meant to preserve `unsat`: if the integer query has no model, neither
has Halmos's. This folder machine-checks that claim, in Lean 4, for two
rewrites. The rest of the rewrite is still argued from the code, not proved.

## What is proved

For every bit-vector width `w`:

| Rewrite in `src/smt.rs` | Theorem | File |
|---|---|---|
| `(bvadd x y)` → `(mod (+ x y) 2^w)`, and `(+ x y)` when the sum cannot overflow | `bvadd_toNat`, `bvadd_toNat_of_lt` | `Ausweg/Add.lean` |
| Halmos's `x + allOnes * y` is `x - y` | `halmos_sub` | `Ausweg/CheckedSub.lean` |
| Under solc's checked-subtraction guard `diff <= x`, the difference is `(- x y)`, with no `mod` | `guard_core`, `checked_sub_exact` | `Ausweg/CheckedSub.lean` |
| Local model preservation: every bit-vector model of the guard gives an integer model of the translated guard and range assertion, with the same value for the difference | `checked_sub_model` | `Ausweg/CheckedSub.lean` |
| The range assertion `0 <= (- x y) < 2^w` excludes spurious integer models: without it, the integer query has a model no bit-vector model maps to | `range_assertion_excludes_spurious_models` | `Ausweg/CheckedSub.lean` |

`checked_sub_model` supports the soundness argument: its contrapositive says
that if the translated formula is `unsat`, so is the source, for this fragment.
It is a local theorem about these formulas; it does not verify the Rust
translator or the guard inside an arbitrary query.

The range assertion is not what makes `unsat` trustworthy: dropping it only
adds integer models, so "integer `unsat` implies source `unsat`" would still
hold. It keeps the translation exact, so a candidate counterexample corresponds
to a source model.

The arithmetic core, for `M = 2^w` and `a, b < M`:

    (a - b) mod M <= a   ⟹   b <= a  and  (a - b) mod M = a - b

If `b > a`, the difference wraps to `a - b + M`, and `a - b + M <= a` would need
`M <= b`.

## What is not proved

- That the Rust code emits these formulas. The theorems are about the
  formulas; `src/smt.rs` is checked against them by its unit tests
  (`solc_checked_subtraction_needs_no_mod`,
  `halmos_subtraction_needs_no_mod_when_ordered`), not by proof.
- The other ways `covered` decides a difference does not wrap: an earlier
  proven difference, orderings of sums, and term ranges.
- Multiplication, division and remainder, shifts, uninterpreted functions,
  relaxed queries, and the parser (`Graph::command`, `Graph::app`).

## Check it

Needs [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`. No Mathlib: only Lean's core library.

```sh
cd lean
scripts/check.sh
```

This builds every proof with warnings as errors, then audits every
declaration in every `Ausweg.*` module (`scripts/Axioms.lean`, no hand-kept
list, so new theorems are covered). The audit fails on any axiom other than
Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`): a `sorry`
shows up as `sorryAx`, a new `axiom` as itself, and `native_decide` as
`Lean.ofReduceBool`. The script also rejects the text `sorry` or `admit`. CI
runs the same script (`.github/workflows/lean.yml`).

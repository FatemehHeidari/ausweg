import Ausweg.Add

/-!
# Milestone 1b: solc's checked subtraction

Solidity 0.8 compiles `x - y` to

    diff := sub(x, y)
    if gt(diff, x) { panic }

so a path that does not revert asserts `diff <= x`. Halmos writes `sub(x, y)`
as `(bvadd x (bvmul #xff..ff y))`, that is `x + (2^w - 1) * y`.

When the facts show a difference cannot wrap, `ausweg smt` (`src/smt.rs`, the
`bvadd` arm and `covered`) emits the plain integer difference `(- x y)` with no
`mod`, and also asserts its range `0 <= (- x y) < 2^w` (`needs_range`).

This file proves, for every width `w`:

1. `guard_core`: the arithmetic fact behind the rewrite. On naturals below
   `M`, if `(a - b) mod M <= a` then `b <= a` and `(a - b) mod M = a - b`.
2. `halmos_sub`: Halmos's encoding `x + allOnes * y` is bit-vector `x - y`.
3. `checked_sub_exact`: under solc's guard, the bit-vector difference equals
   the plain natural-number difference.
4. `checked_sub_model`: a local model-preservation theorem. Every bit-vector
   model of the guard gives an integer model of the translated formula (guard,
   range assertion) in which the translated term `(- x y)` has the same value.
   It supports the soundness argument (a translated `unsat` implies a source
   `unsat`) for this fragment; it does not verify the Rust translator, or the
   guard inside an arbitrary query.
5. `range_assertion_excludes_spurious_models`: why `ausweg smt` asserts the
   range. Translated into integers, the guard `x - y <= x` holds for every
   `y >= 0`, so it no longer rules anything out. Without the range assertion,
   the integer query has a model that comes from no bit-vector model. Dropping
   it would not break "integer `unsat` implies source `unsat`" (fewer
   assertions only add models); it keeps the translation exact, so a candidate
   counterexample corresponds to a source model.

What is NOT proved here: that the Rust code in `src/smt.rs` emits exactly these
formulas, and the other ways `covered` concludes a difference does not wrap
(an earlier proven difference, orderings of sums, term ranges).
-/

namespace Ausweg

/-! ## 1. The arithmetic core -/

/-- Natural-number form of the guard. With `a, b < M`, the modular difference
`(a - b) mod M` is `(a + (M - b)) % M` in natural numbers. If it is at most `a`,
then `b <= a`, and it is the plain difference `a - b`.

Why: if `b > a`, the difference wraps to `a - b + M`, and `a - b + M <= a`
would need `M <= b`, which `b < M` rules out. -/
theorem guard_core (M a b : Nat) (ha : a < M) (hb : b < M)
    (hg : (a + (M - b)) % M ≤ a) :
    b ≤ a ∧ (a + (M - b)) % M = a - b := by
  by_cases hba : b ≤ a
  · refine ⟨hba, ?_⟩
    -- No wrap: a + (M - b) = (a - b) + M, and the extra M vanishes mod M.
    have h : a + (M - b) = (a - b) + M := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · -- Wrap: the sum is already below M, so the mod does nothing,
    -- and the guard would force M <= b.
    exfalso
    have h : (a + (M - b)) % M = a + (M - b) := Nat.mod_eq_of_lt (by omega)
    omega

/-! ## 2. Halmos's encoding of subtraction -/

/-- `#xff..ff` (all ones) is `2^w - 1`. -/
theorem allOnes_toNat (w : Nat) : (BitVec.allOnes w).toNat = 2 ^ w - 1 :=
  BitVec.toNat_allOnes

/-- Halmos writes `x - y` as `x + allOnes * y`. Since all ones is `-1` in
two's complement, this is `x + (-y)`, which is `x - y`. -/
theorem halmos_sub {w : Nat} (x y : BitVec w) :
    x + BitVec.allOnes w * y = x - y := by
  rw [BitVec.sub_eq_add_neg]
  congr 1
  rw [← BitVec.neg_one_eq_allOnes]
  simp

/-! ## 3. The guard makes the rewrite exact -/

/-- The value of bit-vector `x - y` as a natural number. -/
theorem sub_toNat {w : Nat} (x y : BitVec w) :
    (x - y).toNat = (x.toNat + (2 ^ w - y.toNat)) % 2 ^ w := by
  rw [BitVec.toNat_sub]
  congr 1
  omega

/-- solc's guard `diff <= x`, where `diff` is Halmos's `x + allOnes * y`.
(`≤` on bit-vectors compares their unsigned values: it is `bvule`.) -/
def SolcGuard {w : Nat} (x y : BitVec w) : Prop :=
  x + BitVec.allOnes w * y ≤ x

/-- Under solc's guard, `y <= x` and the difference does not wrap: it is
the plain difference of the two values. -/
theorem checked_sub_exact {w : Nat} (x y : BitVec w) (hg : SolcGuard x y) :
    y.toNat ≤ x.toNat ∧ (x + BitVec.allOnes w * y).toNat = x.toNat - y.toNat := by
  unfold SolcGuard at hg
  rw [halmos_sub] at hg ⊢
  have hg' : (x - y).toNat ≤ x.toNat := hg
  rw [sub_toNat] at hg' ⊢
  exact guard_core (2 ^ w) x.toNat y.toNat x.isLt y.isLt hg'

/-! ## 4. Models carry over -/

/-- What `ausweg smt` emits for the guarded difference, over integers `X, Y`:
the guard `(<= (- X Y) X)` and the range `0 <= (- X Y) < 2^w`. -/
def TranslatedGuard (w : Nat) (X Y : Int) : Prop :=
  X - Y ≤ X ∧ 0 ≤ X - Y ∧ X - Y < 2 ^ w

/-- Local model preservation. Every bit-vector model of solc's guard gives an
integer model of the translated formula, with each variable read as its value, and the translated
term `(- X Y)` equal to the bit-vector difference. So any further assertion on
the difference (say `(= diff 3)`) holds in both or in neither.

Contrapositive: if the translated formula is `unsat`, so is the guard, for
this fragment. This supports the soundness argument; it does not verify the
Rust code that emits the formula. -/
theorem checked_sub_model {w : Nat} (x y : BitVec w) (hg : SolcGuard x y) :
    TranslatedGuard w (x.toNat : Int) (y.toNat : Int) ∧
    ((x + BitVec.allOnes w * y).toNat : Int) = (x.toNat : Int) - (y.toNat : Int) := by
  obtain ⟨hle, hval⟩ := checked_sub_exact x y hg
  have hx : x.toNat < 2 ^ w := x.isLt
  have hxi : ((x.toNat : Nat) : Int) < (2 : Int) ^ w := by exact_mod_cast hx
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  rw [hval]
  omega

/-! ## 5. Why the range assertion is needed -/

/-- Over the integers, the translated guard alone holds for every `Y >= 0`:
it no longer says anything. -/
theorem guard_alone_is_trivial (X Y : Int) (hY : 0 ≤ Y) : X - Y ≤ X := by
  omega

/-- For any width `w >= 1`, the integers `X = 0, Y = 1` satisfy the variable
ranges and the translated guard, but break the range of the difference, and
no bit-vector model of the source maps to them. So the range assertion
excludes spurious integer models: without it, a candidate counterexample may not
correspond to a source model. (Dropping it would still keep "integer `unsat`
implies source `unsat`": fewer assertions only add models.) -/
theorem range_assertion_excludes_spurious_models {w : Nat} (hw : 1 ≤ w) :
    ∃ X Y : Int,
      (0 ≤ X ∧ X < 2 ^ w) ∧ (0 ≤ Y ∧ Y < 2 ^ w) ∧
      X - Y ≤ X ∧ ¬ (0 ≤ X - Y) ∧
      ∀ x y : BitVec w, SolcGuard x y →
        ¬ ((x.toNat : Int) = X ∧ (y.toNat : Int) = Y) := by
  have hpow : (2 : Int) ≤ 2 ^ w := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    exact_mod_cast this
  refine ⟨0, 1, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, ?_⟩
  intro x y hg ⟨hx, hy⟩
  have ⟨⟨_, hnn, _⟩, _⟩ := checked_sub_model x y hg
  rw [hx, hy] at hnn
  omega

end Ausweg

import Ausweg.Add

/-!
# Unsigned division and remainder, by zero included

A query from Halmos can divide in two ways. At a zero divisor, division
differs at positive widths, and remainder differs for nonzero dividends:

* SMT-LIB's `bvudiv` and `bvurem`: `x / 0` is all ones (`2^w - 1`), and
  `x % 0` is `x`.
* The EVM's `DIV` and `MOD`, which Halmos writes as the functions
  `f_evm_bvudiv_w` and `f_evm_bvurem_w`: `x / 0` and `x % 0` are both `0`.

Lean's own `BitVec` division happens to follow the EVM for `/`
(`BitVec.udiv_zero`) and SMT-LIB for `%` (`BitVec.umod_zero`), so this file
spells out all four operations rather than rely on that.

`ausweg smt` (`src/smt.rs`) translates them as:

| Operation | Translated term | Where |
|---|---|---|
| SMT-LIB `bvudiv` | `(ite (= y 0) 2^w-1 (div x y))` | `translate`, `"bvudiv"` arm |
| SMT-LIB `bvurem` | `(ite (= y 0) x (mod x y))` | `translate`, `"bvurem"` arm |
| EVM `DIV` | `(ite (= y 0) 0 (div x y))` | `evm_expr`, `"bvudiv"` |
| EVM `MOD` | `(ite (= y 0) 0 (mod x y))` | `evm_expr`, `"bvurem"` |
| either, divisor known nonzero | `(div x y)`, `(mod x y)`; `0` and `x` when `x < y` | `divide_by_nonzero` |

SMT-LIB integer `div` and `mod` with a nonnegative dividend and a positive
divisor are Lean's `Int` `/` and `%`; the `ite` keeps the zero divisor away
from them, where SMT-LIB leaves integer division unspecified.

Each theorem says the translated integer term, with every variable read as
its unsigned value, equals the bit-vector result. What is NOT proved: that
the range facts `ausweg smt` uses to call a divisor nonzero are correct; the
theorems take them as hypotheses. Signed division (`bvsdiv`, `bvsrem`) is not
covered.
-/

namespace Ausweg

/-! ## The four operations -/

/-- SMT-LIB `bvudiv`: division by zero gives all ones. -/
def smtUdiv {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0#w then BitVec.allOnes w else x / y

/-- SMT-LIB `bvurem`: remainder by zero gives the dividend. -/
def smtUrem {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0#w then x else x % y

/-- EVM `DIV`: division by zero gives zero. -/
def evmDiv {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0#w then 0#w else x / y

/-- EVM `MOD`: remainder by zero gives zero. -/
def evmMod {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0#w then 0#w else x % y

theorem eq_zero_iff_toNat {w : Nat} (y : BitVec w) : y = 0#w ↔ y.toNat = 0 := by
  constructor
  · intro h; subst h; simp
  · intro h; apply BitVec.eq_of_toNat_eq; simp [h]

/-! ## The translations -/

/-- SMT-LIB `bvudiv` as `(ite (= y 0) 2^w-1 (div x y))`. -/
theorem smtUdiv_translation {w : Nat} (x y : BitVec w) :
    ((smtUdiv x y).toNat : Int) =
      if (y.toNat : Int) = 0 then ((2 ^ w - 1 : Nat) : Int)
      else (x.toNat : Int) / (y.toNat : Int) := by
  unfold smtUdiv
  by_cases hy : y.toNat = 0
  · have : y = 0#w := (eq_zero_iff_toNat y).mpr hy
    simp [this, hy, BitVec.toNat_allOnes]
  · have : y ≠ 0#w := fun h => hy ((eq_zero_iff_toNat y).mp h)
    have hy' : (y.toNat : Int) ≠ 0 := by omega
    simp only [this, if_false, hy', BitVec.toNat_udiv, Int.natCast_ediv]

/-- SMT-LIB `bvurem` as `(ite (= y 0) x (mod x y))`. -/
theorem smtUrem_translation {w : Nat} (x y : BitVec w) :
    ((smtUrem x y).toNat : Int) =
      if (y.toNat : Int) = 0 then (x.toNat : Int)
      else (x.toNat : Int) % (y.toNat : Int) := by
  unfold smtUrem
  by_cases hy : y.toNat = 0
  · have : y = 0#w := (eq_zero_iff_toNat y).mpr hy
    simp [this, hy]
  · have : y ≠ 0#w := fun h => hy ((eq_zero_iff_toNat y).mp h)
    have hy' : (y.toNat : Int) ≠ 0 := by omega
    simp only [this, if_false, hy', BitVec.toNat_umod, Int.natCast_emod]

/-- EVM `DIV` as `(ite (= y 0) 0 (div x y))`. -/
theorem evmDiv_translation {w : Nat} (x y : BitVec w) :
    ((evmDiv x y).toNat : Int) =
      if (y.toNat : Int) = 0 then 0 else (x.toNat : Int) / (y.toNat : Int) := by
  unfold evmDiv
  by_cases hy : y.toNat = 0
  · have : y = 0#w := (eq_zero_iff_toNat y).mpr hy
    simp [this, hy]
  · have : y ≠ 0#w := fun h => hy ((eq_zero_iff_toNat y).mp h)
    have hy' : (y.toNat : Int) ≠ 0 := by omega
    simp only [this, if_false, hy', BitVec.toNat_udiv, Int.natCast_ediv]

/-- EVM `MOD` as `(ite (= y 0) 0 (mod x y))`. -/
theorem evmMod_translation {w : Nat} (x y : BitVec w) :
    ((evmMod x y).toNat : Int) =
      if (y.toNat : Int) = 0 then 0 else (x.toNat : Int) % (y.toNat : Int) := by
  unfold evmMod
  by_cases hy : y.toNat = 0
  · have : y = 0#w := (eq_zero_iff_toNat y).mpr hy
    simp [this, hy]
  · have : y ≠ 0#w := fun h => hy ((eq_zero_iff_toNat y).mp h)
    have hy' : (y.toNat : Int) ≠ 0 := by omega
    simp only [this, if_false, hy', BitVec.toNat_umod, Int.natCast_emod]

/-! ## Where the two conventions disagree -/

/-- At every width `w >= 1`, the two divisions by zero differ: SMT-LIB gives
all ones, the EVM `0`. A translation that used one for the other would be
wrong exactly on the zero divisor. -/
theorem smtUdiv_ne_evmDiv_at_zero {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    smtUdiv x 0#w ≠ evmDiv x 0#w := by
  unfold smtUdiv evmDiv
  simp only [if_true]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_allOnes] at this
  have : 2 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hw
    simpa using this
  simp at *
  omega

/-- The two remainders by zero differ whenever the dividend is not zero. -/
theorem smtUrem_ne_evmMod_at_zero {w : Nat} (x : BitVec w) (hx : x ≠ 0#w) :
    smtUrem x 0#w ≠ evmMod x 0#w := by
  unfold smtUrem evmMod
  simpa using hx

/-! ## A divisor known to be nonzero (`divide_by_nonzero`) -/

/-- With a nonzero divisor the conventions agree, and both are plain integer
division: `(div x y)`, no `ite`. -/
theorem udiv_of_ne_zero {w : Nat} (x y : BitVec w) (hy : 0 < y.toNat) :
    ((smtUdiv x y).toNat : Int) = (x.toNat : Int) / (y.toNat : Int) ∧
    ((evmDiv x y).toNat : Int) = (x.toNat : Int) / (y.toNat : Int) := by
  have h : (y.toNat : Int) ≠ 0 := by omega
  rw [smtUdiv_translation, evmDiv_translation]
  exact ⟨if_neg h, if_neg h⟩

/-- With a nonzero divisor, both remainders are `(mod x y)`. -/
theorem urem_of_ne_zero {w : Nat} (x y : BitVec w) (hy : 0 < y.toNat) :
    ((smtUrem x y).toNat : Int) = (x.toNat : Int) % (y.toNat : Int) ∧
    ((evmMod x y).toNat : Int) = (x.toNat : Int) % (y.toNat : Int) := by
  have h : (y.toNat : Int) ≠ 0 := by omega
  rw [smtUrem_translation, evmMod_translation]
  exact ⟨if_neg h, if_neg h⟩

/-- When the dividend is below a nonzero divisor, the quotient is `0` and the
remainder is the dividend: `divide_by_nonzero` emits `0` and `x` when the
dividend's upper bound is below the divisor's lower bound. -/
theorem div_rem_of_lt {w : Nat} (x y : BitVec w) (hy : 0 < y.toNat)
    (hlt : x.toNat < y.toNat) :
    (smtUdiv x y).toNat = 0 ∧ (evmDiv x y).toNat = 0 ∧
    (smtUrem x y).toNat = x.toNat ∧ (evmMod x y).toNat = x.toNat := by
  have hne : y ≠ 0#w := fun h => by
    rw [(eq_zero_iff_toNat y).mp h] at hy; exact Nat.lt_irrefl 0 hy
  unfold smtUdiv evmDiv smtUrem evmMod
  simp only [hne, if_false, BitVec.toNat_udiv, BitVec.toNat_umod]
  exact ⟨Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hlt,
         Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt⟩

/-! ## The ranges `ausweg smt` records -/

/-- The EVM quotient never exceeds its dividend. This weak bound does not
prove the tight quotient intervals inferred by `divide_by_nonzero`. -/
theorem udiv_le_dividend {w : Nat} (x y : BitVec w) :
    (evmDiv x y).toNat ≤ x.toNat := by
  unfold evmDiv
  split
  · simp
  · rw [BitVec.toNat_udiv]; exact Nat.div_le_self _ _

/-- A remainder by a nonzero divisor is below the divisor and at most the
dividend (the recorded range `[0, min(hi(x), hi(y) - 1)]`). -/
theorem urem_lt_divisor {w : Nat} (x y : BitVec w) (hy : 0 < y.toNat) :
    (smtUrem x y).toNat < y.toNat ∧ (smtUrem x y).toNat ≤ x.toNat := by
  have hne : y ≠ 0#w := fun h => by
    rw [(eq_zero_iff_toNat y).mp h] at hy; exact Nat.lt_irrefl 0 hy
  unfold smtUrem
  simp only [hne, if_false, BitVec.toNat_umod]
  exact ⟨Nat.mod_lt _ hy, Nat.mod_le _ _⟩

end Ausweg

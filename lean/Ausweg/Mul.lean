import Ausweg.Add

/-!
# Multiplication: `bvmul` as integer multiplication

`ausweg smt` translates `(bvmul x y)` in `src/smt.rs` (`translate`, the
`"bvmul"` arm) in one of three ways:

1. `(* x y)`, with no `mod`, when the product of the operands' range upper
   bounds is below `2^w` (`hi < m`).
2. `(mod (* x y) 2^w)` otherwise.
3. For a constant operand `c` above `2^(w-1)`: `(mod (- (* (2^w - c) x)) 2^w)`,
   or `(mod (- 2^w x) 2^w)` when `2^w - c = 1`. This keeps the coefficient
   small: `c * x` and `-(2^w - c) * x` agree modulo `2^w`.

Halmos's EVM multiplication `f_evm_bvmul_w` (`evm_expr`) uses forms 1 and 2.

Each theorem says the translated integer term, evaluated with every variable
read as its unsigned value (`x.toNat`), equals the bit-vector result. SMT-LIB
integer `mod` with a positive divisor is Lean's `Int.emod` (`%` on `Int`).

What is NOT proved here: that the range bounds `ausweg smt` computes are
correct bounds (the theorems take them as hypotheses), and products of more
than two operands, which the code folds the same way.
-/

namespace Ausweg

/-- Form 2: the bit-vector product is the integer product modulo `2^w`. -/
theorem bvmul_toNat {w : Nat} (x y : BitVec w) :
    (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w :=
  BitVec.toNat_mul x y

/-- Form 1: when the product cannot overflow, the `mod` can be dropped. -/
theorem bvmul_toNat_of_lt {w : Nat} (x y : BitVec w)
    (h : x.toNat * y.toNat < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [bvmul_toNat]
  exact Nat.mod_eq_of_lt h

/-- Form 1 as `ausweg smt` decides it: from range upper bounds `hx`, `hy` on
the operands whose product is below `2^w`. -/
theorem bvmul_toNat_of_bounds {w : Nat} (x y : BitVec w) (hx hy : Nat)
    (hxle : x.toNat ≤ hx) (hyle : y.toNat ≤ hy) (h : hx * hy < 2 ^ w) :
    (x * y).toNat = x.toNat * y.toNat :=
  bvmul_toNat_of_lt x y (Nat.lt_of_le_of_lt (Nat.mul_le_mul hxle hyle) h)

/-- Form 3: multiplying by a constant `c` is multiplying by `-(2^w - c)`,
modulo `2^w`. Stated over the integers, as the translated term is. It holds
for every `c`; `ausweg smt` uses it for `c > 2^(w-1)`, where `2^w - c` is the
smaller coefficient. -/
theorem bvmul_const_neg {w : Nat} (c x : BitVec w) :
    ((c * x).toNat : Int) =
      (-(((2 ^ w - c.toNat : Nat) : Int) * (x.toNat : Int))) % ((2 ^ w : Nat) : Int) := by
  have hc : c.toNat < 2 ^ w := c.isLt
  rw [bvmul_toNat, Int.natCast_emod, Int.natCast_mul, Int.ofNat_sub (Nat.le_of_lt hc)]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have : (c.toNat : Int) * (x.toNat : Int) -
      -((((2 ^ w : Nat) : Int) - (c.toNat : Int)) * (x.toNat : Int))
      = ((2 ^ w : Nat) : Int) * (x.toNat : Int) := by
    rw [Int.sub_mul]; omega
  rw [this]
  exact Int.mul_emod_right _ _

/-- Form 3 when `2^w - c = 1`, that is `c` is all ones (Halmos's `-1`):
`ausweg smt` emits `(mod (- 2^w x) 2^w)`. -/
theorem bvmul_allOnes {w : Nat} (x : BitVec w) :
    ((BitVec.allOnes w * x).toNat : Int) =
      (((2 ^ w : Nat) : Int) - (x.toNat : Int)) % ((2 ^ w : Nat) : Int) := by
  rw [bvmul_const_neg, BitVec.toNat_allOnes]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1 : 2 ^ w - (2 ^ w - 1) = 1 := by omega
  rw [h1]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have : -(((1 : Nat) : Int) * (x.toNat : Int)) - (((2 ^ w : Nat) : Int) - (x.toNat : Int))
      = ((2 ^ w : Nat) : Int) * (-1) := by omega
  rw [this]
  exact Int.mul_emod_right _ _

end Ausweg

/-!
# Milestone 1a: `bvadd` as integer addition modulo 2^w

`ausweg smt` translates a bit-vector sum `(bvadd x y)` whose operands may
overflow into the integer term `(mod (+ x y) 2^w)`. This file proves that the
translation gives the same number as the bit-vector sum, for every width `w`.

How to read it: a bit-vector `x : BitVec w` stands for the natural number
`x.toNat`, which is always below `2^w`. An SMT integer model of the translated
query assigns each variable `x` the number `x.toNat`.
-/

namespace Ausweg

/-- Every bit-vector value is a natural number below `2^w`. This is the range
`ausweg smt` asserts for every translated variable (`0 <= x < 2^w`). -/
theorem toNat_range {w : Nat} (x : BitVec w) : x.toNat < 2 ^ w :=
  x.isLt

/-- The translation of `bvadd`: the bit-vector sum is the integer sum mod `2^w`.
Lean's library already proves this as `BitVec.toNat_add`; restating it in our
own words is the first exercise. -/
theorem bvadd_toNat {w : Nat} (x y : BitVec w) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

/-- When the sum cannot overflow, `ausweg smt` drops the `mod` and emits
`(+ x y)`. That is exact: the bit-vector sum equals the plain integer sum. -/
theorem bvadd_toNat_of_lt {w : Nat} (x y : BitVec w)
    (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [bvadd_toNat]
  exact Nat.mod_eq_of_lt h

end Ausweg

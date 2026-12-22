module
public import CommonwareCryptography.ReedSolomon.Algebra
public import CommonwareCryptography.ReedSolomon.Scalar

/-! # Subspace polynomials

`W_m(x)` is the product of `x + u` over the span of the first `m` elements of the Cantor basis,
which is `0..2^m` in Cantor coordinates. This file proves `W_m(x) = x >> m` (`W_eq_shift`),
on which the novel basis of the transforms rests. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.subspace
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.algebra commonware_cryptography.reed_solomon.scalar
@[expose] public section

/-- The subspace polynomial `W_m` at `x`. -/
def W (m x : Nat) : Nat := gprod (fun u => x ^^^ u) (2 ^ m)

/-- `W_(m+1)(x) = W_m(x) W_m(x + b_m)`: the span splits into two cosets. -/
theorem W_succ (m x : Nat) : W (m + 1) x = gmul (W m x) (W m (x ^^^ 2 ^ m)) := by
  unfold W
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by omega, gprod_add]
  congr 1
  apply gprod_congr
  intro u hu
  have := xor_disjoint u 1 m hu
  rw [Nat.mul_one] at this
  rw [← this, Nat.xor_comm u, Nat.xor_assoc]

/-- The subspace polynomial is a shift of Cantor coordinates. -/
theorem W_eq_shift (m : Nat) (hm : m ≤ 16) : ∀ x < 65536, W m x = x >>> m := by
  induction m with
  | zero =>
    intro x hx
    show gmul 1 (x ^^^ 0) = x
    rw [Nat.xor_zero, one_gmul x hx]
  | succ m ih =>
    intro x hx
    have hp : 2 ^ m < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt : x >>> m < 65536 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    rw [W_succ, ih (by omega) x hx, ih (by omega) _ (Nat.xor_lt_two_pow (n := 16) hx hp),
      Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow (2 ^ m) m,
      Nat.div_self (by positivity), gmul_xor_one _ hlt, ← Nat.shiftRight_add]

end
end commonware_cryptography.reed_solomon.subspace

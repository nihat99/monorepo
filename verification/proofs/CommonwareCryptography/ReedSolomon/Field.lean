module
public import CommonwareCryptography.ReedSolomon.Tables

/-! # The field

What `new_exp_log`, `add_mod`, `sub_mod` and `mul` compute, and the claim
`mul_is_polynomial_mul` of `cryptography/src/reed_solomon/formal/claims.rs`. Checked; nothing here
is trusted. -/

namespace commonware_cryptography.reed_solomon.field
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables
@[expose] public section

@[step] theorem tables.spec :
    engine.field.new_exp_log ⦃ t => TableSpec t.exp t.log ⦄ := by
  unfold engine.field.new_exp_log
  step as ⟨e, l, h⟩
  exact h

@[step] theorem add_mod.spec (x y : Std.U16) :
    engine.field.add_mod x y ⦃ r => r.val % 65535 = (x.val + y.val) % 65535 ⦄ := by
  unfold engine.field.add_mod
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step*
  have hx : x.val < 65536 := by scalar_tac
  have hy : y.val < 65536 := by scalar_tac
  rw [UScalar.cast_val_eq, i3_post, i2_post, sum_post, i_post, i1_post, U16.cast_U32_val_eq,
    U16.cast_U32_val_eq, Nat.shiftRight_eq_div_pow]
  change (_ % 2 ^ 16) % 65535 = _
  simp only [Nat.reducePow]
  have hs : x.val + y.val ≤ 131070 := by omega
  generalize x.val + y.val = s at hs ⊢
  by_cases h : s < 65536
  · have : s / 65536 = 0 := by omega
    rw [this]; omega
  · have : s / 65536 = 1 := by omega
    rw [this]; omega

/-- The element `a` times `x^n`, in Cantor coordinates. -/
def fmul (a n : Nat) : Nat := ofPoly (tx^[n] (toPoly a))

theorem toPoly_fmul (a n : Nat) : toPoly (fmul a n) = tx^[n] (toPoly a) :=
  toPoly_ofPoly _ (tx_iter_lt n _ (toPoly_lt a))

theorem fmul_xor (a b n : Nat) : fmul (a ^^^ b) n = fmul a n ^^^ fmul b n := by
  simp only [fmul, toPoly_xor, tx_iter_xor, ofPoly_xor]

/-- Powers of `x` repeat with period `GF_MODULUS` on every polynomial. -/
theorem tx_iter_mod (p n : Nat) (hp : p < 65536) : tx^[n % 65535] p = tx^[n] p := by
  by_cases h0 : p = 0
  · subst h0; rw [tx_iter_zero, tx_iter_zero]
  · obtain ⟨j, _, rfl⟩ := pw_surj p h0 hp
    have e : ∀ m, tx^[m] (pw j) = pw (m + j) := fun m => by
      rw [pw, pw, Function.iterate_add_apply]
    rw [e, e, ← pw_mod (n + j), ← pw_mod (n % 65535 + j)]
    congr 1
    omega

theorem tx_iter_congr (p m n : Nat) (hp : p < 65536) (h : m % 65535 = n % 65535) :
    tx^[m] p = tx^[n] p := by
  rw [← tx_iter_mod p m hp, ← tx_iter_mod p n hp, h]

theorem u16_lt (x : Std.U16) : x.val < 65536 := by scalar_tac

@[step] theorem mul.spec (x log_m : Std.U16) (exp log : Table) (h : TableSpec exp log) :
    engine.field.mul x log_m exp log ⦃ r => r.val = fmul x.val log_m.val ⦄ := by
  unfold engine.field.mul
  step*
  · have hx : x = 0#u16 := by assumption
    subst hx
    simp [fmul, toPoly_zero, tx_iter_zero, ofPoly_zero]
  · have hx : ¬ x = 0#u16 := by assumption
    have hx0 : x.val ≠ 0 := by
      intro e; apply hx; apply UScalar.eq_of_val_eq; simpa using e
    have hxlt := u16_lt x
    have hi1 : i1.val = get log x.val := by
      rw [i1_post, get_index _ _ (by scalar_tac), i_post, U16.cast_Usize_val_eq]
    have hr : r.val = get exp i2.val := by
      rw [r_post, get_index _ _ (by scalar_tac), i3_post, U16.cast_Usize_val_eq]
    have h1 : toPoly r.val = tx^[log_m.val] (toPoly x.val) := by
      rw [hr, h.exp_pw _ (u16_lt i2), ← pw_mod, i2_post, pw_mod, hi1, pw, Nat.add_comm,
        Function.iterate_add_apply]
      change tx^[_] (pw _) = _
      rw [h.log_pw _ hx0 hxlt]
    rw [fmul, ← h1, ofPoly_toPoly _ (u16_lt r)]

theorem mul_is_polynomial_mul_true (input : formal.claims.inputs.MulIsPolynomialMul) :
    formal.claims.mul_is_polynomial_mul input = RustM.ok true := by
  obtain ⟨a, log_m⟩ := input
  apply ok_true
  unfold formal.claims.mul_is_polynomial_mul
  simp only []
  step*
  simp only [decide_eq_true_eq]
  apply UScalar.eq_of_val_eq
  have hi : i.val = log_m.val := by rw [i_post]; simp
  rw [i1_post, product_post, toPoly_fmul, i4_post, i2_post, i3_post, m_post, get_eq, hi,
    tables_post.exp_pw _ (u16_lt _), pmul_pw _ _ (toPoly_lt _)]

@[step] theorem sub_mod.spec (x y : Std.U16) :
    engine.field.sub_mod x y ⦃ r => (r.val + y.val) % 65535 = x.val % 65535 ⦄ := by
  unfold engine.field.sub_mod
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  step*
  have hx := u16_lt x
  have hy := u16_lt y
  have hsz : UScalar.size UScalarTy.U32 = 4294967296 := by
    simp; scalar_tac
  have hd : dif.val = (x.val + (4294967296 - y.val)) % 4294967296 := by
    rw [dif_post, core.num.U32.wrapping_sub_val_eq, i_post, i1_post, U16.cast_U32_val_eq,
      U16.cast_U32_val_eq, hsz]
  have h2 : i2.val = dif.val / 65536 := by
    rw [i2_post, Nat.shiftRight_eq_div_pow]
  have h3 : i3.val = (dif.val + i2.val) % 4294967296 := by
    rw [i3_post, core.num.U32.wrapping_add_val_eq, hsz]
  rw [UScalar.cast_val_eq, h3, h2]
  change (_ % 2 ^ 16 + _) % 65535 = _
  simp only [Nat.reducePow]
  by_cases h : y.val ≤ x.val
  · have e : dif.val = x.val - y.val := by omega
    rw [e]
    have : (x.val - y.val) / 65536 = 0 := by omega
    rw [this]; omega
  · have e : dif.val = 4294967296 - (y.val - x.val) := by omega
    rw [e]
    have : (4294967296 - (y.val - x.val)) / 65536 = 65535 := by omega
    rw [this]; omega

end
end commonware_cryptography.reed_solomon.field

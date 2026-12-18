module
public import CommonwareCryptography.ReedSolomon.Transform

/-! # The transforms on the work buffers

Relates the reference `novel_basis_eval` to `novEval`, and the work buffers of the rate proofs
to the shards of `Transform.lean`. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.transform_claims
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.bits commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.algebra commonware_cryptography.reed_solomon.scalar
open commonware_cryptography.reed_solomon.skew commonware_cryptography.reed_solomon.gf
open commonware_cryptography.reed_solomon.novel commonware_cryptography.reed_solomon.transform
@[expose] public section
noncomputable section

/-! ## The reference definitions -/

/-- The product of the values at `x` of the subspace polynomials of the set bits of `j` below
`i`. -/
def pprod (j x i : Nat) : GF :=
  ∏ b ∈ (Finset.range i).filter (fun b => j.testBit b), w (x >>> b)

theorem pprod_zero (j x : Nat) : pprod j x 0 = 1 := by simp [pprod]

theorem pprod_succ (j x i : Nat) :
    pprod j x (i + 1) = pprod j x i * (if j.testBit i then w (x >>> i) else 1) := by
  unfold pprod
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rw [mul_one]

theorem pprod_sixteen (j x : Nat) : pprod j x 16 = xb j x := rfl

theorem bit_test_usize (b i1 i2 : Std.Usize) (i : Nat) (h1 : i1.val = b.val >>> i)
    (h2 : i2.val = (i1 &&& 1#usize).val) : (i2 = 1#usize) ↔ b.val.testBit i = true := by
  have : i2.val = b.val >>> i % 2 := by
    rw [h2, UScalar.val_and, h1]; simp [Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow] at *
  constructor
  · intro h; rw [h] at this; simp at this; simp; omega
  · intro h; simp at h; apply UScalar.eq_of_val_eq; simp; omega

theorem w_gmul (r a b : Std.U16) (h : r.val = gmul a.val b.val) : w r.val = w a.val * w b.val := by
  apply GF.ext
  rw [w_val _ (by scalar_tac), h, GF.val_mul, w_val _ (by scalar_tac), w_val _ (by scalar_tac)]

theorem novel_basis_term_loop.spec (j : Std.Usize) (x : Std.U16) (exp log : Table)
    (term : Std.U16) (i : Std.Usize) (c : GF) (ht : TableSpec exp log) (hi : i.val ≤ 16)
    (hinv : w term.val = c * pprod j.val x.val i.val) :
    formal.environment.model.reference.novel_basis_term_loop j x exp log term i ⦃ r =>
      w r.val = c * xb j.val x.val ⦄ := by
  unfold formal.environment.model.reference.novel_basis_term_loop
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  split
  · have hlt : i.val < 16 := by scalar_tac
    step as ⟨i1, hi1, _⟩
    step as ⟨i2, hi2, _⟩
    have hbit := bit_test_usize j i1 i2 i.val hi1 hi2
    split
    · have hb : j.val.testBit i.val = true := hbit.mp (by assumption)
      step as ⟨i3, hi3, _⟩
      step with product.spec term i3 exp log ht as ⟨term1, ht1⟩
      step as ⟨i4, hi4⟩
      exact novel_basis_term_loop.spec j x exp log term1 i4 c ht (by omega) (by
        rw [hi4, pprod_succ, hb, w_gmul term1 term i3 ht1, hinv, hi3]
        simp only [↓reduceIte]
        ring)
    · have hb : ¬ j.val.testBit i.val = true := fun h => by
        have hne : ¬ i2 = 1#usize := by assumption
        exact hne (hbit.mpr h)
      step as ⟨i4, hi4⟩
      exact novel_basis_term_loop.spec j x exp log term i4 c ht (by omega) (by
        rw [hi4, pprod_succ, hinv]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_one])
  · have h16 : i.val = 16 := by scalar_tac
    step*
    rw [hinv, h16, pprod_sixteen]
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

theorem novel_basis_eval_loop.spec (c : Slice Std.U16) (x : Std.U16) (exp log : Table)
    (sum : Std.U16) (j : Std.Usize) (ht : TableSpec exp log) (hj : j.val ≤ c.val.length)
    (hinv : w sum.val = novEval (gs c) j.val x.val) :
    formal.environment.model.reference.novel_basis_eval_loop c x exp log sum j ⦃ r =>
      w r.val = novEval (gs c) c.val.length x.val ⦄ := by
  unfold formal.environment.model.reference.novel_basis_eval_loop
  dsimp only
  split
  · have hlt : j.val < c.val.length := by scalar_tac
    step as ⟨i1, hi1⟩
    step with novel_basis_term_loop.spec j x exp log i1 0#usize (gs c j.val) ht (by simp)
      (by rw [hi1, gs_index c _ hlt]; simp [pprod_zero]) as ⟨i2, hi2⟩
    step as ⟨sum1, hs1, _⟩
    step as ⟨j1, hj1⟩
    exact novel_basis_eval_loop.spec c x exp log sum1 j1 ht (by omega) (by
      have e1 : sum1 = sum ^^^ i2 := UScalar.eq_of_val_eq hs1
      rw [e1, w_xor_u16, hinv, hi2, hj1]
      unfold novEval
      rw [Finset.sum_range_succ])
  · have hje : j.val = c.val.length := by scalar_tac
    step*
termination_by c.val.length - j.val
decreasing_by scalar_decr_tac

/-! ## The harness -/

/-- A block of a vector, borrowed mutably by range indexing. -/
theorem vec_index_mut_range.spec (v : alloc.vec.Vec Std.U16) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start ≤ r.end) (h : r.end ≤ v.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U16) v r
    ⦃ (s1 : Slice Std.U16) (back : Slice Std.U16 → alloc.vec.Vec Std.U16) =>
      s1.length = r.end.val - r.start.val ∧
      ∀ s', (back s').val = v.val.setSlice! r.start.val s'.val ⦄ := by
  simp only [alloc.vec.Vec.index_mut]
  have := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r v.slice h0 h
  simp [pure, Bind.bind]
  apply Aeneas.Std.WP.spec_bind this
  rintro ⟨s1, back⟩ hs
  cases v
  simp [alloc.vec.Vec.val] at hs ⊢
  refine ⟨hs.2.1, fun s' => ?_⟩
  rw [hs.2.2]
  simp [Slice.setSlice!]

/-- A vector whose block `start..stop` was replaced by zeros. -/
theorem zero_block_values (data v : alloc.vec.Vec Std.U16) (s s1 : Slice Std.U16)
    (start stop : Nat) (hle : start ≤ stop) (hlen : stop ≤ data.val.length)
    (hsl : s.length = stop - start) (hv1 : s1.val = List.replicate s.length 0#u16)
    (hbv : v.val = data.val.setSlice! start s1.val) :
    v.val.length = data.val.length ∧
      ∀ k, gv v k = if start ≤ k ∧ k < stop then 0 else gv data k := by
  refine ⟨by rw [hbv, List.length_setSlice!], fun k => ?_⟩
  unfold gv
  rw [hbv, hv1]
  by_cases hk : start ≤ k ∧ k < stop
  · rw [ite_eq_left hk, List.getElem!_setSlice!_middle _ _ _ _ (by simp [hsl]; omega)]
    have he : (List.replicate (stop - start) 0#u16)[k - start]! = 0#u16 := by
      have hlt : k - start < stop - start := by omega
      simp [hlt]
    rw [hsl, he]
    rfl
  · rw [ite_eq_right hk, List.getElem!_setSlice!_same _ _ _ _ (by simp [hsl]; omega)]

/-! ## The work buffer of the rate claims -/

/-- Running a program on the work buffer that `ElementWork::new` builds runs it on the record of
its arguments. -/
theorem bind_element_work_new {β : Type} (d : alloc.vec.Vec Std.U16) (t : engine.field.ExpLog)
    (s : Array Std.U16 65535#usize)
    (f : formal.environment.model.rate.ElementWork → Result β) :
    (do let w ← formal.environment.model.rate.ElementWork.new d t s; f w) =
      f { elements := { data := d, exp := t.exp, log := t.log }, skew := s } := by
  unfold formal.environment.model.rate.ElementWork.new
  rw [bind_ok]

theorem deref_val (v : alloc.vec.Vec Std.U16) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem gs_deref (v : alloc.vec.Vec Std.U16) (j : Nat) : gs v.deref j = gv v j := by
  unfold gs gv
  rw [deref_val]

theorem cast_point (i1 : Std.Usize) (p : Std.U16) (n : Nat) (hn : n < 65536)
    (hi : i1.val = n) (hp : p = UScalar.cast .U16 i1) : p.val = n := by
  rw [hp, UScalar.cast_val_eq, hi]
  exact Nat.mod_eq_of_lt hn

end
end
end commonware_cryptography.reed_solomon.transform_claims

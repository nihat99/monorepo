module

public import CommonwareStorage.Gen.Funs
public import CommonwareStorage.Qmdb.Cyclic
public import LawfulCheck.Result
public import LawfulCheck.Slice

/-! # Exclusion in an ordered database

Proves `exclusion_sound` and `exclusion_complete` of
`storage/src/qmdb/current/ordered/formal/claims.rs` about production's `excludes`
(`current/ordered/exclusion.rs`). Checked; nothing here is trusted.

Keys are `u64`, ordered by their values. Production's `find_next_key`
(`any/ordered/mod.rs`, using `slice::partition_point`) returns the cyclic successor (`IsSucc`)
among strictly ascending keys, so under `linked` no key lies strictly inside a span (soundness),
and `count_spans` shows exactly one span holds an inactive query (completeness).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_storage.qmdb.current.ordered.formal
open claims.terms environment.harness

open commonware_storage.qmdb.current.ordered.formal (spansA IsSucc count_spans)

/-- Key `j` of `u`, as a natural. -/
def kN (u : List Std.U64) (j : Nat) : Nat := ((u[j]?).map (·.val)).getD 0

theorem kN_eq (u : List Std.U64) (j : Nat) (h : j < u.length) : kN u j = u[j].val := by
  simp [kN, List.getElem?_eq_getElem h]

@[simp] theorem deref_val' {α : Type _} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

theorem lt_u64 : core.cmp.PartialOrd.lt core.cmp.PartialOrdU64 =
    fun a b => ok (decide (a.val < b.val)) := rfl

theorem le_u64 : core.cmp.PartialOrd.le core.cmp.PartialOrdU64 =
    fun a b => ok (decide (a.val ≤ b.val)) := rfl

theorem eq_u64 : core.cmp.PartialOrdU64.partialEqInst.eq = fun a b => ok (decide (a = b)) := rfl

theorem ge_u64 : core.cmp.PartialOrd.ge core.cmp.PartialOrdU64 =
    fun a b => ok (decide (a.val ≥ b.val)) := rfl

private theorem key64_lt (a b : Std.U64) :
    core.cmp.PartialOrd.lt.default Key64.Insts.CoreCmpPartialOrdKey64.partial_cmp a b =
      ok (decide (a.val < b.val)) := by
  unfold core.cmp.PartialOrd.lt.default core.cmp.PartialOrd.lt_body
    Key64.Insts.CoreCmpPartialOrdKey64.partial_cmp Key64.Insts.CoreCmpOrd.cmp
    core.cmp.impls.OrdU64.cmp
  simp only [bind_ok, compare, compareOfLessAndEq]
  by_cases h1 : a.val < b.val
  · simp [h1]
  · by_cases h2 : a.val = b.val <;> simp [h1, h2]

private theorem key64_ge (a b : Std.U64) :
    core.cmp.PartialOrd.ge.default Key64.Insts.CoreCmpPartialOrdKey64.partial_cmp a b =
      ok (decide (b.val ≤ a.val)) := by
  unfold core.cmp.PartialOrd.ge.default core.cmp.PartialOrd.ge_body
    Key64.Insts.CoreCmpPartialOrdKey64.partial_cmp Key64.Insts.CoreCmpOrd.cmp
    core.cmp.impls.OrdU64.cmp
  simp only [bind_ok, compare, compareOfLessAndEq]
  by_cases h1 : a.val < b.val
  · have h2 : ¬ b.val ≤ a.val := by omega
    simp [h1, h2]
  · have h2 : b.val ≤ a.val := by omega
    by_cases h3 : a.val = b.val <;> simp [h1, h2, h3]

private theorem wp_exists {α : Type _} {e : RustM α} {P : α → Prop} (h : e ⦃ P ⦄) :
    ∃ x, e = ok x ∧ P x :=
  LawfulCheck.exists_of_spec h

private theorem ok_inj {α : Type _} {a b : α} (h : (ok a : RustM α) = ok b) : a = b := by
  have hspec : (ok a : RustM α) ⦃ x => x = a ⦄ := by simp
  rw [h] at hspec
  exact (by simpa using hspec : b = a).symm

@[step] theorem contains_cyclic_key64.spec (k n q : Std.U64) :
    commonware_utils.range.contains_cyclic Key64.Insts.CoreCmpOrd
      (core.ops.range.RangeShared0T.Insts.CoreOpsRangeRangeBounds Key64)
      { start := k, «end» := n } q ⦃ r =>
      r = decide (q.val = k.val ∨ spansA k.val n.val q.val) ⦄ := by
  unfold commonware_utils.range.contains_cyclic
  simp only [core.ops.range.RangeShared0T.Insts.CoreOpsRangeRangeBounds,
    core.ops.range.RangeShared0T.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeShared0T.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.cmp.impls.PartialOrdShared.ge, core.cmp.impls.PartialOrdShared.lt,
    Key64.Insts.CoreCmpOrd, key64_lt, key64_ge, bind_ok]
  by_cases h1 : k.val < n.val <;> by_cases h2 : q.val < k.val <;> by_cases h3 : q.val < n.val <;>
    split_ifs <;> simp only [decide_eq_true_eq] at * <;> simp [spansA, h1, h3] <;> omega

/-- Whether update `j` excludes `q`. -/
def exclB (ks ns : List Std.U64) (j : Nat) (q : Nat) : Bool :=
  decide (q ≠ kN ks j ∧ spansA (kN ks j) (kN ns j) q)

/-- The keys are strictly ascending. -/
def Asc (u : List Std.U64) : Prop := ∀ a b, a < b → b < u.length → kN u a < kN u b

theorem asc_le {u : List Std.U64} (ha : Asc u) {a b : Nat} (h : a ≤ b) (hb : b < u.length) :
    kN u a ≤ kN u b := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact le_of_lt (ha a b h hb)
  · rw [h]

@[step] theorem ascending_loop.spec (u : Slice Std.U64) (i : Std.Usize) (hi : 1 ≤ i.val) :
    claims.terms.ascending_loop u i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < u.length → kN u.val (j - 1) < kN u.val j ⦄ := by
  unfold claims.terms.ascending_loop
  step*
  rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
  · have : j = i.val := by omega
    subst this
    have hlt : i.val < u.val.length := by scalar_tac
    have e : i.val - 1 = i2.val := by scalar_tac
    have hlt2 : i2.val < u.val.length := by omega
    have h := ‹¬i3 ≥ i4›
    rw [e, kN_eq _ _ hlt2, kN_eq _ _ hlt, ← i3_post, ← i4_post]
    scalar_tac
  · exact r_post r_post1 j (by omega) j_post1
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem ascending.spec (u : Slice Std.U64) :
    claims.terms.ascending u ⦃ r => r = true → Asc u.val ⦄ := by
  unfold claims.terms.ascending
  step*
  intro a b hab hb
  have hs := r_post ‹_›
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := hs (b + 1) (by simp) (by simpa using hb)
    simp only [Nat.add_sub_cancel] at h1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h | h
    · exact lt_trans (ih h (by omega)) h1
    · rw [h]; exact h1

private theorem getElem_takeWhile_true {α : Type _} (p : α → Bool) (l : List α)
    (j : Nat) (hj : j < (l.takeWhile p).length) (hjl : j < l.length) :
    p (l[j]'hjl) = true := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hj
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.length_cons] at hj
      cases j with
      | zero => simpa
      | succ j => exact ih j (by omega) (by simpa using hjl)
    · simp [hpa] at hj

private theorem getElem_takeWhile_false {α : Type _} (p : α → Bool) (l : List α)
    (h : (l.takeWhile p).length < l.length) :
    p (l[(l.takeWhile p).length]'h) = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases hpa : p a = true
    · have hlen : (List.takeWhile p (a :: t)).length = (List.takeWhile p t).length + 1 := by
        simp [hpa]
      have ht : (List.takeWhile p t).length < t.length := by
        simp only [hlen, List.length_cons] at h; omega
      have := ih ht
      simpa [hlen] using this
    · have hlen : (List.takeWhile p (a :: t)).length = 0 := by
        simp [hpa]
      simpa [hlen] using Bool.eq_false_iff.mpr hpa

@[step] theorem find_next_key.spec (u : Slice Std.U64) (key : Std.U64) (hasc : Asc u.val)
    (hne : 0 < u.length) :
    qmdb.any.ordered.find_next_key core.cmp.OrdU64 core.clone.CloneU64 key u ⦃ r =>
      IsSucc (List.range u.length) (kN u.val) key.val r.val ⦄ := by
  unfold qmdb.any.ordered.find_next_key
  simp only [core.clone.CloneU64, core.clone.impls.CloneU64.clone, bind_ok]
  step with core.slice.Slice.partition_point.spec
    (qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared1KBool
      core.cmp.OrdU64 core.clone.CloneU64) u key (fun x => decide (x.val ≤ key.val))
    (by
      intro x _
      unfold qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared1KBool
        qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared1KBool.call_mut
        core.cmp.impls.PartialOrdShared.le core.cmp.OrdU64
      rw [le_u64]
      simp)
    (by
      intro i j hi hj hij hp
      simp only [decide_eq_true_eq] at hp ⊢
      have := hasc i j hij (by simpa using hj)
      rw [kN_eq _ _ (by simpa using hi), kN_eq _ _ (by simpa using hj)] at this
      omega) as ⟨idx, hidx_eq, hidx_le⟩
  have hlt_all : ∀ j, j < idx.val → ¬ key.val < kN u.val j := by
    intro j hj
    have hj' : j < u.val.length := by have := hidx_le; simp only [Slice.length] at this; omega
    have hpt := getElem_takeWhile_true (fun x => decide (x.val ≤ key.val)) u.val j (by omega) hj'
    simp only [decide_eq_true_eq] at hpt
    rw [kN_eq _ _ hj']
    omega
  split
  · have hidx_lt : idx.val < u.val.length := by scalar_tac
    step as ⟨t, ht⟩
    have ht_eq : t.val = kN u.val idx.val := by rw [kN_eq _ _ hidx_lt, ht]
    have hpf := getElem_takeWhile_false (fun x => decide (x.val ≤ key.val)) u.val (by omega)
    simp only [← hidx_eq, decide_eq_false_iff_not, not_le] at hpf
    have hgt_idx : key.val < kN u.val idx.val := by rw [kN_eq _ _ hidx_lt]; exact hpf
    rw [ht_eq]
    refine ⟨⟨idx.val, List.mem_range.2 (by simpa using hidx_lt), rfl⟩, fun m hm hlt => ?_,
      fun hnone => absurd hgt_idx (hnone idx.val (List.mem_range.2 (by simpa using hidx_lt)))⟩
    rw [List.mem_range] at hm
    have hlm : idx.val ≤ m := by
      by_contra h; exact hlt_all m (by omega) hlt
    exact ⟨hgt_idx, asc_le hasc hlm (by simpa using hm)⟩
  · have hidx_len : idx.val = u.length := by scalar_tac
    unfold core.slice.Slice.first
    have hne' : ¬ u.val = [] := List.ne_nil_of_length_pos (by simpa using hne)
    cases hlist : u.val with
    | nil => exact absurd hlist hne'
    | cons a tl =>
      simp only [core.option.Option.expect, ofOption, liftFun1, core.clone.impls.CloneU64.clone,
        bind_ok, WP.spec_ok]
      rw [← hlist]
      have ha_eq : a.val = kN u.val 0 := by
        rw [kN_eq _ _ (by simpa using hne)]
        simp [hlist]
      rw [ha_eq]
      refine ⟨⟨0, List.mem_range.2 hne, rfl⟩, fun m hm hlt => ?_, fun _ m hm => ?_⟩
      · rw [List.mem_range] at hm
        exact absurd hlt (hlt_all m (by omega))
      · rw [List.mem_range] at hm
        exact asc_le hasc (Nat.zero_le m) (by simpa using hm)

@[step] theorem find_next_key_for_formal.spec (u : Slice Std.U64) (key : Std.U64)
    (hasc : Asc u.val) (hne : 0 < u.length) :
    qmdb.any.ordered.find_next_key_for_formal core.cmp.OrdU64 core.clone.CloneU64 key u ⦃ r =>
      IsSucc (List.range u.length) (kN u.val) key.val r.val ⦄ := by
  unfold qmdb.any.ordered.find_next_key_for_formal
  exact find_next_key.spec u key hasc hne

@[step] theorem linked_loop.spec (ks ns : Slice Std.U64) (i : Std.Usize) (hasc : Asc ks.val)
    (hl : ns.length = ks.length) :
    claims.terms.linked_loop ks ns i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < ks.length →
        IsSucc (List.range ks.length) (kN ks.val) (kN ks.val j) (kN ns.val j) ⦄ := by
  unfold claims.terms.linked_loop
  step*
  rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
  · have : j = i.val := by omega
    subst this
    have hi : i.val < ks.val.length := by scalar_tac
    have hi' : i.val < ns.val.length := by scalar_tac
    have hk : i2.val = kN ks.val i.val := by rw [kN_eq _ _ hi, i2_post]
    have heq : i3.val = kN ns.val i.val := by
      rw [kN_eq _ _ hi', ← i4_post]
      have h := ‹¬(i3 != i4) = true›
      simp at h; rw [h]
    rw [← heq, ← hk]
    exact i3_post
  · exact r_post r_post1 j (by omega) ‹_›
termination_by ks.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- What `linked` checks. -/
def Linked (ks ns : List Std.U64) : Prop :=
  ns.length = ks.length ∧ Asc ks ∧
    ∀ j, j < ks.length → IsSucc (List.range ks.length) (kN ks) (kN ks j) (kN ns j)

@[step] theorem linked.spec (ks ns : Slice Std.U64) :
    claims.terms.linked ks ns ⦃ r => r = true → Linked ks.val ns.val ⦄ := by
  unfold claims.terms.linked
  step*
  have hl : ns.length = ks.length := by
    have : ¬ (ns.len != ks.len) = true := ‹_›
    simp at this; scalar_tac
  have hasc := b_post ‹_›
  exact ⟨by simpa using hl, hasc, fun j hj => r_post r_post1 j (Nat.zero_le _) (by simpa using hj)⟩

@[step] theorem active_loop.spec (u : Slice Std.U64) (key : Std.U64) (i : Std.Usize) :
    claims.terms.active_loop u key i ⦃ r =>
      (r = true ↔ ∃ j, i.val ≤ j ∧ j < u.length ∧ kN u.val j = key.val) ⦄ := by
  unfold claims.terms.active_loop
  step*
  · have hlt : i.val < u.length := by scalar_tac
    refine iff_of_true trivial ⟨i.val, le_rfl, hlt, ?_⟩
    rw [kN_eq _ _ hlt, ← i2_post, ‹i2 = key›]
  · have hlt : i.val < u.length := by scalar_tac
    rw [r_post]
    constructor
    · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (i.val + 1) with hj | hj
      · have : j = i.val := by omega
        subst this
        exfalso; apply ‹¬i2 = key›
        rw [kN_eq _ _ hlt, ← i2_post] at h3; exact UScalar.eq_of_val_eq h3
      · exact ⟨j, by omega, h2, h3⟩
termination_by u.length - i.val
decreasing_by all_goals scalar_decr_tac

abbrev Key64KeyInst :=
  qmdb.operation.Key.Blanket (commonware_codec.codec.CodecShared.Blanket
    (commonware_codec.codec.Codec.Blanket
      (commonware_codec.codec.Encode.Blanket
        Key64.Insts.Commonware_codecCodecWrite
        Key64.Insts.Commonware_codecCodecEncodeSize)
      (commonware_codec.codec.Decode.Blanket
        Key64.Insts.Commonware_codecCodecReadTuple)))
    Key64.Insts.CoreCloneClone
    Key64.Insts.CoreCmpOrd
    Key64.Insts.CoreHashHash
    Key64.Insts.CoreConvertAsRefSliceU8
    Key64.Insts.CoreFmtDebug

theorem exclusion_verify_key_value
    {F V D H CP PT NT PHT Val VCfg : Type _}
    (GI : merkle.Graftable F CP PT NT PHT)
    (VI : qmdb.value.ValueEncoding V Val VCfg)
    (DI : commonware_cryptography.Digest D)
    (HI : commonware_cryptography.Hasher H D)
    (EI : commonware_codec.codec.Encode (qmdb.any.operation.Operation F
      (qmdb.any.operation.update.ordered.Update Key64 Val) Key64 Val))
    (ext : Externals)
    (op_proof : qmdb.current.proof.operation.Proof F D (Array Std.U8 1#usize) CP PT NT PHT)
    (u : qmdb.any.operation.update.ordered.Update Key64 Val)
    (q : Std.U64) (root : D)
    (hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y)
    (hver : ∀ p o r, ∃ b, (ext.qmdb_current_proof_operation_Proof_verify GI DI
      (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) HI EI) p o r = ok b) :
    qmdb.current.ordered.proof.ExclusionProof.verify GI Key64KeyInst VI DI
      (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) EI HI ext
      (qmdb.current.ordered.proof.ExclusionProof.KeyValue op_proof u) q root ⦃ r =>
        (r = true → q.val ≠ u.key.val ∧ spansA u.key.val u.next_key.val q.val) ∧
        (∀ u', qmdb.any.operation.update.ordered.Update.Insts.CoreCloneClone.clone
          Key64.Insts.CoreCloneClone Key64KeyInst VI.corecloneCloneInst VI VI.corecloneCloneInst1 u = ok u' →
          (ext.qmdb_current_proof_operation_Proof_verify GI DI
            (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) HI EI)
            op_proof (qmdb.any.operation.Operation.Update u') root = ok true →
          r = decide (q.val ≠ u.key.val ∧ spansA u.key.val u.next_key.val q.val)) ⦄ := by
  unfold qmdb.current.ordered.proof.ExclusionProof.verify
  dsimp only
  unfold Key64.Insts.CoreCmpPartialEqKey64.eq
  simp only [bind_ok]
  by_cases hkeq : u.key = q
  · simp only [hkeq, decide_true, ↓reduceIte, Std.WP.spec_ok]
    refine ⟨(fun h => nomatch h), fun _ _ _ => ?_⟩
    simp
  · have hneq : q.val ≠ u.key.val := fun h => hkeq (UScalar.eq_of_val_eq h).symm
    simp only [hkeq, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b1, hb1_eq, hb1⟩ := wp_exists (contains_cyclic_key64.spec u.key u.next_key q)
    rw [hb1_eq, bind_ok]
    by_cases hspan : spansA u.key.val u.next_key.val q.val
    · have hb1t : b1 = true := by rw [hb1]; simp [hspan]
      simp only [hb1t, ↓reduceIte]
      have hu : ∃ u', qmdb.any.operation.update.ordered.Update.Insts.CoreCloneClone.clone
          Key64.Insts.CoreCloneClone Key64KeyInst VI.corecloneCloneInst VI VI.corecloneCloneInst1 u = ok u' := by
        unfold qmdb.any.operation.update.ordered.Update.Insts.CoreCloneClone.clone
        dsimp only [Key64.Insts.CoreCloneClone]
        unfold Key64.Insts.CoreCloneClone.clone
        obtain ⟨v', hv'⟩ := hclone u.value
        exact ⟨{ key := u.key, value := v', next_key := u.next_key }, by simp [hv']⟩
      obtain ⟨u', hu'⟩ := hu
      rw [hu', bind_ok]
      obtain ⟨bv, hbv⟩ := hver op_proof (qmdb.any.operation.Operation.Update u') root
      rw [hbv, Std.WP.spec_ok]
      refine ⟨fun _ => ⟨hneq, hspan⟩, fun u'' hu'' hv'' => ?_⟩
      have h := ok_inj hu''
      subst h
      rw [hbv] at hv''
      have hbv_true := ok_inj hv''
      simp [hbv_true, hneq, hspan]
    · have hb1f : b1 = false := by rw [hb1]; simp [hneq, hspan]
      simp only [hb1f, Bool.false_eq_true, ↓reduceIte, Std.WP.spec_ok]
      refine ⟨(fun h => nomatch h), fun _ _ _ => ?_⟩
      simp [hspan]

theorem excluding_loop.spec
    {F V D H CP PT NT PHT Val VCfg : Type _}
    (GI : merkle.Graftable F CP PT NT PHT)
    (VI : qmdb.value.ValueEncoding V Val VCfg)
    (DI : commonware_cryptography.Digest D)
    (HI : commonware_cryptography.Hasher H D)
    (EI : commonware_codec.codec.Encode (qmdb.any.operation.Operation F
      (qmdb.any.operation.update.ordered.Update Key64 Val) Key64 Val))
    (ext : Externals)
    (hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y)
    (hver : ∀ p o r, ∃ b, (ext.qmdb_current_proof_operation_Proof_verify GI DI
      (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) HI EI) p o r = ok b)
    (op_proof : qmdb.current.proof.operation.Proof F D (Array Std.U8 1#usize) CP PT NT PHT)
    (root : D) (value : Val) (ks ns : Slice Std.U64) (count i : Std.Usize) (q : Std.U64)
    (hl : ns.length = ks.length) (hc : count.val ≤ i.val) (hi : i.val ≤ ks.length) :
    excluding_loop GI VI DI HI EI ext op_proof root value ks ns count i q ⦃ r =>
      ∀ c, r = some c →
        c.val = count.val + ((List.range' i.val (ks.length - i.val)).filter
          (fun j => exclB ks.val ns.val j (q.val))).length ⦄ := by
  unfold excluding_loop
  by_cases hlt : i.val < ks.length
  · have hlt' : i < ks.len := by scalar_tac
    simp only [hlt', ↓reduceIte]
    step as ⟨i2, hi2⟩
    obtain ⟨t, ht⟩ := hclone value
    rw [ht, bind_ok]
    step as ⟨i3, hi3⟩
    have hve := exclusion_verify_key_value GI VI DI HI EI ext op_proof
      { key := i2, value := t, next_key := i3 } q root hclone hver
    obtain ⟨accepted, hacc, hacc_post⟩ := wp_exists hve
    rw [hacc, bind_ok]
    have hu : ∃ u', qmdb.any.operation.update.ordered.Update.Insts.CoreCloneClone.clone
        Key64.Insts.CoreCloneClone Key64KeyInst VI.corecloneCloneInst VI VI.corecloneCloneInst1
        { key := i2, value := t, next_key := i3 } = ok u' := by
      unfold qmdb.any.operation.update.ordered.Update.Insts.CoreCloneClone.clone
      dsimp only [Key64.Insts.CoreCloneClone]
      unfold Key64.Insts.CoreCloneClone.clone
      obtain ⟨v', hv'⟩ := hclone t
      exact ⟨{ key := i2, value := v', next_key := i3 }, by simp [hv']⟩
    obtain ⟨u', hu'⟩ := hu
    rw [hu', bind_ok]
    obtain ⟨bv, hbv⟩ := hver op_proof (qmdb.any.operation.Operation.Update u') root
    rw [hbv, bind_ok]
    by_cases hbvt : bv = true
    · simp only [hbvt, ↓reduceIte]
      have hx : accepted = exclB ks.val ns.val i.val q.val := by
        have h1 := hacc_post.2 u' hu' (hbvt ▸ hbv)
        rw [h1, exclB, kN_eq _ _ hlt, kN_eq _ _ (by scalar_tac), ← hi2, ← hi3]
      have hr : List.range' i.val (ks.length - i.val) =
          i.val :: List.range' (i.val + 1) (ks.length - (i.val + 1)) := by
        rw [show ks.length - i.val = (ks.length - (i.val + 1)) + 1 by omega, List.range'_succ]
      rw [hr, List.filter_cons, ← hx]
      by_cases ha : accepted = true
      · simp only [ha, ↓reduceIte]
        step as ⟨count1, hcount1⟩
        step as ⟨i4, hi4⟩
        have hrec := excluding_loop.spec GI VI DI HI EI ext hclone hver op_proof root value ks ns
          count1 i4 q hl (by scalar_tac) (by scalar_tac)
        apply Std.WP.spec_mono hrec
        intro r hr' c hc'
        have := hr' c hc'
        have hi4v : i4.val = i.val + 1 := by scalar_tac
        have hc1v : count1.val = count.val + 1 := by scalar_tac
        rw [hi4v, hc1v] at this
        simp only [List.length_cons]
        omega
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i4, hi4⟩
        have hrec := excluding_loop.spec GI VI DI HI EI ext hclone hver op_proof root value ks ns
          count i4 q hl (by scalar_tac) (by scalar_tac)
        apply Std.WP.spec_mono hrec
        intro r hr' c hc'
        have := hr' c hc'
        have hi4v : i4.val = i.val + 1 := by scalar_tac
        rw [hi4v] at this
        omega
    · simp only [hbvt, Bool.false_eq_true, ↓reduceIte, Std.WP.spec_ok]
      intro c hc'; cases hc'
  · have hlt' : ¬ i < ks.len := by scalar_tac
    simp only [hlt', ↓reduceIte, Std.WP.spec_ok]
    intro c hc'
    cases hc'
    have : ks.length - i.val = 0 := by omega
    simp [this]
termination_by ks.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- No key lies strictly inside the span from a key to its cyclic successor. -/
theorem not_spans_key (S : List Nat) (g : Nat → Nat) (k n : Nat) (j : Nat) (hj : j ∈ S)
    (hs : IsSucc S g k n) : ¬ spansA k n (g j) := by
  obtain ⟨-, h2, h3⟩ := hs
  unfold spansA
  split_ifs with hkn
  · rintro ⟨hk, hn⟩
    exact absurd (h2 j hj hk).2 (not_le.2 hn)
  · rintro (hk | hn)
    · exact hkn (h2 j hj hk).1
    · by_cases hex : ∃ m ∈ S, k < g m
      · obtain ⟨m, hm, hkm⟩ := hex
        exact hkn (h2 m hm hkm).1
      · simp only [not_exists, not_and] at hex
        exact absurd (h3 hex j hj) (not_le.2 hn)

theorem exclusion_sound_true
    {F V D H CP PT NT PHT Val VCfg : Type _}
    (GI : merkle.Graftable F CP PT NT PHT)
    (VI : qmdb.value.ValueEncoding V Val VCfg)
    (DI : commonware_cryptography.Digest D)
    (HI : commonware_cryptography.Hasher H D)
    (EI : commonware_codec.codec.Encode (qmdb.any.operation.Operation F
      (qmdb.any.operation.update.ordered.Update Key64 Val) Key64 Val))
    (ext : Externals)
    (hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y)
    (hver : ∀ p o r, ∃ b, (ext.qmdb_current_proof_operation_Proof_verify GI DI
      (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) HI EI) p o r = ok b)
    (op_proof : qmdb.current.proof.operation.Proof F D (Array Std.U8 1#usize) CP PT NT PHT)
    (root : D) (value : Val) (input : claims.inputs.ExclusionSound) :
    claims.exclusion_sound GI VI DI HI EI ext op_proof root value input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, i, query⟩ := input
  unfold claims.exclusion_sound
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  by_cases hge : i ≥ keys.len
  · simp [hge]
  · simp only [hge, ↓reduceIte]
    step as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      have hik : i.val < keys.length := by scalar_tac
      have hL := hb hbt
      have hin : i.val < nexts.length := by have := hL.1; scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hve := exclusion_verify_key_value GI VI DI HI EI ext op_proof
        { key := i1, value := value, next_key := i2 } query root hclone hver
      obtain ⟨b1, hb1, hb1_post⟩ := wp_exists hve
      rw [hb1, bind_ok]
      by_cases hb1t : b1 = true
      · simp only [hb1t, ↓reduceIte]
        step as ⟨b2, hb2⟩
        have ⟨_, hspan⟩ := hb1_post.1 hb1t
        have hspan' : spansA (kN keys.val i.val) (kN nexts.val i.val) query.val := by
          rw [kN_eq _ _ hik, kN_eq _ _ hin, ← hi1, ← hi2]; exact hspan
        have hna : b2 = false := by
          by_contra h
          have hb2t : b2 = true := Bool.eq_true_of_not_eq_false h
          obtain ⟨j, -, hj, hk⟩ := hb2.mp hb2t
          exact not_spans_key _ _ _ _ j (List.mem_range.2 hj) (hL.2.2 i.val hik) (hk ▸ hspan')
        simp [hna]
      · simp [hb1t]
    · simp [hbt]

theorem exclusion_complete_true
    {F V D H CP PT NT PHT Val VCfg : Type _}
    (GI : merkle.Graftable F CP PT NT PHT)
    (VI : qmdb.value.ValueEncoding V Val VCfg)
    (DI : commonware_cryptography.Digest D)
    (HI : commonware_cryptography.Hasher H D)
    (EI : commonware_codec.codec.Encode (qmdb.any.operation.Operation F
      (qmdb.any.operation.update.ordered.Update Key64 Val) Key64 Val))
    (ext : Externals)
    (hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y)
    (hver : ∀ p o r, ∃ b, (ext.qmdb_current_proof_operation_Proof_verify GI DI
      (Array.Insts.CoreConvertAsRefSlice Std.U8 1#usize) HI EI) p o r = ok b)
    (op_proof : qmdb.current.proof.operation.Proof F D (Array Std.U8 1#usize) CP PT NT PHT)
    (root : D) (value : Val) (input : claims.inputs.ExclusionComplete) :
    claims.exclusion_complete GI VI DI HI EI ext op_proof root value input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, query⟩ := input
  unfold claims.exclusion_complete
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  by_cases h0 : keys.len = 0#usize
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    step as ⟨b, hb⟩
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      step as ⟨b1, hb1⟩
      by_cases hb1t : b1 = true
      · simp [hb1t]
      · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
        have hL := hb hbt
        unfold excluding
        have hex := excluding_loop.spec GI VI DI HI EI ext hclone hver op_proof root value
          keys nexts 0#usize 0#usize query (by have := hL.1; scalar_tac) (by simp) (by simp)
        obtain ⟨o, ho, ho_post⟩ := wp_exists hex
        rw [ho, bind_ok]
        cases o with
        | none => simp
        | some c =>
          simp only [Std.WP.spec_ok, decide_eq_true_eq]
          have hc := ho_post c rfl
          have hna : ∀ j, j < keys.length → kN keys.val j ≠ query.val :=
            fun j hj he => hb1t (hb1.2 ⟨j, Nat.zero_le _, hj, he⟩)
          have hne : keys.length ≠ 0 := fun h => h0 (by scalar_tac)
          have hcount : ((List.range keys.length).filter
              (fun j => decide (spansA (kN keys.val j) (kN nexts.val j) (query.val)))).length = 1 := by
            apply count_spans
            · apply List.Nodup.map_on _ List.nodup_range
              intro x hx y hy hxy
              rw [List.mem_range] at hx hy
              rcases lt_trichotomy x y with h | h | h
              · exact absurd hxy (ne_of_lt (hL.2.1 x y h hy))
              · exact h
              · exact absurd hxy (ne_of_gt (hL.2.1 y x h hx))
            · simpa [List.range_eq_nil] using hne
            · intro m hm; exact hna m (List.mem_range.1 hm)
            · intro l hl; exact hL.2.2 l (List.mem_range.1 hl)
          have hcongr : (List.range' 0 (keys.length - 0)).filter
              (fun j => exclB keys.val nexts.val j (query.val)) =
              (List.range keys.length).filter
                (fun j => decide (spansA (kN keys.val j) (kN nexts.val j) (query.val))) := by
            rw [Nat.sub_zero, ← List.range_eq_range']
            apply List.filter_congr
            intro j hj
            have := hna j (List.mem_range.1 hj)
            simp [exclB, Ne.symm this]
          have h0v : (0#usize).val = 0 := rfl
          rw [h0v, hcongr, hcount] at hc
          scalar_tac
    · simp [hbt]

end commonware_storage.qmdb.current.ordered.formal

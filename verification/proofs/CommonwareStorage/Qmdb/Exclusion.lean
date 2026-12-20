module

public import CommonwareStorage.Gen.Funs
public import CommonwareStorage.Qmdb.Cyclic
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

@[step] theorem contains_cyclic.spec (k n q : Std.U64) :
    commonware_utils.range.contains_cyclic core.cmp.OrdU64
      (core.ops.range.RangeBoundsRange Std.U64) { start := k, «end» := n } q ⦃ r =>
      r = decide (q.val = k.val ∨ spansA k.val n.val q.val) ⦄ := by
  unfold commonware_utils.range.contains_cyclic core.ops.range.RangeBoundsRange
    core.ops.range.RangeBoundsRange.start_bound core.ops.range.RangeBoundsRange.end_bound
    core.cmp.impls.PartialOrdShared.ge core.cmp.impls.PartialOrdShared.lt
  simp only [bind_ok]
  unfold core.cmp.impls.PartialOrdU64.ge core.cmp.impls.PartialOrdU64.lt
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
    (qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0KBool
      core.cmp.OrdU64 core.clone.CloneU64) u key (fun x => decide (x.val ≤ key.val))
    (by
      intro x _
      unfold qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0KBool
        qmdb.any.ordered.find_next_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0KBool.call_mut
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

@[step] theorem excluding_loop.spec (ks ns : Slice Std.U64) (q : Std.U64) (count i : Std.Usize)
    (hl : ns.length = ks.length) (hc : count.val ≤ i.val) (hi : i.val ≤ ks.length) :
    excluding_loop ks ns q count i ⦃ r =>
      r.val = count.val + ((List.range' i.val (ks.length - i.val)).filter
        (fun j => exclB ks.val ns.val j (q.val))).length ⦄ := by
  unfold excluding_loop
  step*
  · have hlt : i.val < ks.length := by scalar_tac
    have hr : List.range' i.val (ks.length - i.val) =
        i.val :: List.range' (i.val + 1) (ks.length - (i.val + 1)) := by
      rw [show ks.length - i.val = (ks.length - (i.val + 1)) + 1 by omega, List.range'_succ]
    by_cases hqi : i2 = q
    · have hx : exclB ks.val ns.val i.val q.val = false := by
        rw [exclB, kN_eq _ _ hlt, ← i2_post, hqi]
        simp
      have hb : (i2 != q) = false := by simp [hqi]
      rw [hr, List.filter_cons, hx]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
      step*
    · have hv : q.val ≠ i2.val := fun h => hqi (UScalar.eq_of_val_eq h).symm
      have hb : (i2 != q) = true := by simpa using hqi
      simp only [hb, ↓reduceIte]
      step as ⟨x, hxp⟩
      step as ⟨b, hbp⟩
      have hx : exclB ks.val ns.val i.val q.val = b := by
        rw [hbp, exclB, kN_eq _ _ hlt, kN_eq _ _ (by scalar_tac), ← i2_post, ← hxp]
        simp [hv]
      rw [hr, List.filter_cons, hx]
      split <;> step*
  · have : ks.length - i.val = 0 := by scalar_tac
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

theorem exclusion_sound_true (input : claims.inputs.ExclusionSound) :
    claims.exclusion_sound input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, i, query⟩ := input
  unfold claims.exclusion_sound
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  step*
  case hbound => have := (b_post ‹_›).1; scalar_tac
  have hik : i.val < keys.length := by scalar_tac
  have hL := b_post ‹_›
  have hin : i.val < nexts.length := by have := hL.1; scalar_tac
  have hx : exclB keys.val nexts.val i.val (query.val) = true := by
    have hq : query.val ≠ i1.val := fun h => ‹¬i1 = query› (UScalar.eq_of_val_eq h).symm
    have hb1 : b1 = true := ‹b1 = true›
    rw [b1_post, decide_eq_true_eq] at hb1
    simp only [exclB, kN_eq _ _ hik, kN_eq _ _ hin, ← i1_post, ← i2_post]
    simpa [hq] using hb1.resolve_left hq
  simp only [exclB, decide_eq_true_eq] at hx
  simp only [decide_eq_true_eq]
  rw [b2_post]
  rintro ⟨j, -, hj, hk⟩
  exact not_spans_key _ _ _ _ j (List.mem_range.2 hj) (hL.2.2 i.val hik) (hk ▸ hx.2)

theorem exclusion_complete_true (input : claims.inputs.ExclusionComplete) :
    claims.exclusion_complete input ⦃ r => r = true ⦄ := by
  obtain ⟨⟨keys, nexts⟩, query⟩ := input
  unfold claims.exclusion_complete
  dsimp only
  generalize alloc.vec.Vec.deref keys = keys
  generalize alloc.vec.Vec.deref nexts = nexts
  step*
  · have hL := b_post ‹_›
    have := hL.1
    scalar_tac
  · have hL := b_post ‹_›
    have hna : ∀ j, j < keys.length → kN keys.val j ≠ query.val :=
      fun j hj he => ‹¬b1 = true› (b1_post.2 ⟨j, Nat.zero_le _, hj, he⟩)
    have hne : keys.length ≠ 0 := fun h => ‹¬keys.len = 0#usize› (by scalar_tac)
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
    rw [hcongr, hcount] at i1_post
    simp only [decide_eq_true_eq]
    scalar_tac

end commonware_storage.qmdb.current.ordered.formal

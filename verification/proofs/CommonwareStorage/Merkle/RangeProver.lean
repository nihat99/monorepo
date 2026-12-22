module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.HonestProof

/-! # Production's range prover lays out the honest proof

Specs of `RangePlan::new`, `Blueprint::from_plan` and `Blueprint::build_proof`
(`storage/src/merkle/proof.rs`), which `range_completeness` of
`storage/src/merkle/formal/claims.rs` calls through `RangePlan::build`, for implementations of
`Family` and `Hasher` whose functions return. At a leaf count where `FamilyNodes::peaks` lists
peaks, the plan's peaks are those peaks, split around the range, and its siblings are the
subtrees `range_root` reads, in the order it reads them. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.prover
open commonware_storage.merkle.proof
open commonware_storage.merkle.formal
open commonware_storage.merkle.formal.range_complete

local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

variable {F H D E PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-! ## The run of the family's iterator of peaks -/

/-- A run of the iterator of peaks `it` of `FI` that lists the peaks `ps`, the first starting at
location `s`, each where the one before it ends, with heights below 64. -/
inductive Run (FI : merkle.Family F PT NT PHT) : PT → Std.U64 → List element.Peak → Prop
  | done {it it' : PT} {s : Std.U64} : (NX FI) it = ok (none, it') → Run FI it s []
  | step {it it' : PT} {s s' : Std.U64} {p : merkle.position.Position F} {h : Std.U32}
      {ps : List element.Peak} :
      (NX FI) it = ok (some (p, h), it') → h.val < 64 → s'.val = s.val + 2 ^ h.val →
      Run FI it' s' ps → Run FI it s ({ position := p.1, height := h, start := s } :: ps)

/-- The peaks the loop of `FamilyNodes::peaks` lists come from a run of the iterator. -/
theorem peaks_loop.spec_run (next : ∀ it, ∃ v, (NX FI) it = ok v) :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 →
      FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks_loop FI it start peaks
        ⦃ o => ∀ l, o = some l → ∃ ps, l.val = peaks.val ++ ps ∧ Run FI it start ps ⦄ := by
  intro m
  induction m with
  | zero =>
    intro it start peaks hm
    rw [FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks_loop]
    obtain ⟨⟨o, it'⟩, ho⟩ := next it
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact Run.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have : (alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) = True := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [this]
  | succ m ih =>
    intro it start peaks hm
    rw [FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks_loop]
    obtain ⟨⟨o, it'⟩, ho⟩ := next it
    simp only [ho, bind_ok]
    cases o with
    | none =>
      simp
      exact Run.done ho
    | some p =>
      obtain ⟨pos, h⟩ := p
      have hlt : ¬(alloc.vec.Vec.len peaks >= merkle.MAX_PINNED_NODES) := by
        simp [merkle.MAX_PINNED_NODES]; scalar_tac
      simp [hlt]
      split
      · simp
      · step*
        · have := congrArg List.length peaks1_post
          simp only [List.length_append, List.length_singleton] at this
          simp only [alloc.vec.Vec.length] at *
          omega
        · obtain ⟨ps, hps, run⟩ := o_post l ‹_›
          cases o1 with
          | none => simp_all
          | some z =>
            simp only at o1_post cf_post
            have hz : z = val := by
              have h2 := cf_post.symm.trans ‹cf = core.ops.control_flow.ControlFlow.Continue val›
              simpa using h2
            subst hz i1_post
            refine ⟨_ :: ps, by rw [hps, peaks1_post]; simp, Run.step ho (by omega) ?_ run⟩
            rw [o1_post.2.1, i2_post]

/-! ## Locations and subtrees -/

theorem location_le_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.le.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation FI) a b =
      ok (decide (a.1.val ≤ b.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.le_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_lt_iff_lt]
  constructor <;> intro h <;> omega

theorem location_ge_eq (a b : merkle.location.Location F) :
    core.cmp.PartialOrd.ge.trait_default
      (merkle.location.Location.Insts.CoreCmpPartialOrdLocation FI) a b =
      ok (decide (b.1.val ≤ a.1.val)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.ge_body]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, compare_gt_iff_gt]
  constructor <;> intro h <;> omega

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes

section Subtrees

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))

/-- The family's children of a position are those of `FamilyNodes`. -/
theorem family_children_eq (p : Std.U64) (h : Std.U32) (lp rp : merkle.position.Position F)
    (hc : FI.children (p, ()) h = ok (lp, rp)) : childrenN law p h.val = (lp.1, rp.1) := by
  rw [childrenN_eq]
  have e := children_eq law p h
  simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.children,
    merkle.position.Position.new, Std.bind_ok, hc,
    merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref] at e
  obtain ⟨l, _⟩ := lp; obtain ⟨r, _⟩ := rp
  simpa using e.symm

variable (ret : surface.Returns FI HI)

@[step] theorem is_before.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_before FI t r ⦃ b =>
      b = decide (t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_before
  step with surface.subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
  rw [location_le_eq]; simp [hl]

@[step] theorem is_outside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_outside FI t r ⦃ b =>
      b = decide (r.end.1.val ≤ t.leaf_start.1.val ∨
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.start.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_outside
  step with is_before.spec t r hh hs as ⟨b, hb⟩
  split
  · simp_all
  · rw [location_ge_eq]; simp_all

@[step] theorem is_inside.spec (t : merkle.proof.Subtree F)
    (r : core.ops.range.Range (merkle.location.Location F)) (hh : t.height.val < 64)
    (hs : t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) :
    merkle.proof.Subtree.is_inside FI t r ⦃ b =>
      b = decide (r.start.1.val ≤ t.leaf_start.1.val ∧
        t.leaf_start.1.val + 2 ^ t.height.val ≤ r.end.1.val) ⦄ := by
  unfold merkle.proof.Subtree.is_inside
  rw [location_ge_eq]
  simp only [Std.bind_ok]
  split
  · step with surface.subtree_leaf_end.spec t hh hs as ⟨l, hl⟩
    rw [location_le_eq]; simp_all
  · simp_all

include ret in
/-- `Subtree::children`, with the positions of `FamilyNodes`' children. -/
theorem subtree_children_pos (t : merkle.proof.Subtree F) (h : Nat)
    (hh : t.height.val = h + 1) (h64 : h + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (h + 1) ≤ Std.U64.max) :
    merkle.proof.Subtree.children FI t ⦃ l r =>
      l.height.val = h ∧ r.height.val = h ∧ l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ h ∧
      childrenN law t.pos.1 (h + 1) = (l.pos.1, r.pos.1) ⦄ := by
  obtain ⟨c, hc⟩ := ret.children t.pos t.height
  have hcn := family_children_eq law t.pos.1 t.height c.1 c.2 (by
    obtain ⟨⟨p, u⟩, ht, ls⟩ := t; exact hc)
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  obtain ⟨lp, rp⟩ := c
  step*

omit ret in
/-- A subtree has at most one sibling digest per leaf. -/
theorem sibsN_length_le (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    (sibsN law s e p n f).length ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro p f; unfold sibsN; split <;> simp
  | succ n ih =>
    intro p f
    simp only [sibsN]
    split_ifs
    · simp [Nat.one_le_two_pow]
    · simp
    · simp only [List.length_append]
      have := ih (childrenN law p (n + 1)).1 f
      have := ih (childrenN law p (n + 1)).2 (f + 2 ^ n)
      rw [Nat.pow_succ]; omega

set_option maxHeartbeats 2000000 in
include ret in
/-- `collect_siblings` appends the positions of the subtrees `sibsN` lists. -/
theorem collect_siblings.spec (s e : merkle.location.Location F) : ∀ (n : Nat)
    (t : merkle.proof.Subtree F) (out : alloc.vec.Vec (merkle.position.Position F)),
    t.height.val = n → n < 64 → t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max →
    out.length + 2 ^ n ≤ Std.Usize.max →
    merkle.proof.Subtree.collect_siblings FI t { start := s, «end» := e } out ⦃ out' =>
      out'.val = out.val ++ (sibsN law s.1.val e.1.val t.pos.1 n t.leaf_start.1.val).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro t out hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · step*
      all_goals simp_all [sibsN]
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · simp_all [sibsN]
      · have : ¬ t.height > 0#u32 := by scalar_tac
        simp only [this, ite_false, WP.spec_ok]
        exfalso
        simp_all
  | succ n ih =>
    intro t out hh h64 hs hout
    unfold merkle.proof.Subtree.collect_siblings
    step with is_outside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b, hb⟩
    split
    · have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have hr : out.length < Std.Usize.max := by omega
      step*
      rw [hh] at hb
      have hb' : e.1.val ≤ t.leaf_start.1.val ∨ t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val := by
        simp_all
      rw [out'_post, sibsN, if_pos hb']
      rfl
    · step with is_inside.spec t _ (by omega) (by rw [hh]; exact hs) as ⟨b1, hb1⟩
      split
      · rw [hh] at hb hb1
        simp only [sibsN]
        simp_all
      · have hnb : ¬(e.1.val ≤ t.leaf_start.1.val ∨
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ s.1.val) := by
          rw [hh] at hb; simp_all
        have hni : ¬(s.1.val ≤ t.leaf_start.1.val ∧
            t.leaf_start.1.val + 2 ^ (n + 1) ≤ e.1.val) := by
          rw [hh] at hb1; simp_all
        have : t.height > 0#u32 := by scalar_tac
        simp only [this, ite_true]
        step with subtree_children_pos law ret t n hh h64 hs as ⟨l, r, hl1, hr1, hl2, hr2, hc⟩
        have hp := Nat.pow_succ 2 n
        have hle := sibsN_length_le law s.1.val e.1.val n l.pos.1 l.leaf_start.1.val
        have hlo : out.length + 2 ^ n ≤ Std.Usize.max := by omega
        have hls : l.leaf_start.1.val + 2 ^ n ≤ Std.U64.max := by omega
        step with ih l out hl1 (by omega) hls hlo as ⟨out1, ho1⟩
        step with ih r out1 hr1 (by omega) (by omega) (by
          have := congrArg List.length ho1
          simp only [List.length_append, List.length_map] at this
          simp only [alloc.vec.Vec.length] at *
          omega) as ⟨out2, ho2⟩
        rw [ho2, ho1, sibsN, if_neg hnb, if_neg hni, hc, hl2, hr2]
        simp

set_option maxHeartbeats 2000000 in
include ret in
/-- The walk over the overlapping peaks of `RangePlan::new` collects their siblings in order. -/
theorem new_loop1.spec (l l1 : merkle.location.Location F) : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F))
    (siblings : alloc.vec.Vec (merkle.position.Position F)),
    iter.slice.length - iter.i = m →
    (∀ t ∈ iter.slice.val.drop iter.i, t.height.val < 64 ∧
      t.leaf_start.1.val + 2 ^ t.height.val ≤ Std.U64.max) →
    siblings.length + ((iter.slice.val.drop iter.i).map (fun t => 2 ^ t.height.val)).sum ≤
      Std.Usize.max →
    merkle.proof.RangePlan.new_loop1 FI iter l l1 siblings ⦃ r =>
      r.val = siblings.val ++ ((iter.slice.val.drop iter.i).flatMap (fun t =>
        sibsN law l.1.val l1.1.val t.pos.1 t.height.val t.leaf_start.1.val)).map
        (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter siblings hm _ _
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    rw [ho, hnone]
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    simp [this]
  | succ m ih =>
    intro iter siblings hm hsub hroom
    rw [merkle.proof.RangePlan.new_loop1]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    have hsome : (iter.slice.val)[iter.i]? = some iter.slice.val[iter.i] :=
      List.getElem?_eq_getElem hlt
    rw [ho, hsome]
    simp only
    have hd : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd] at hsub hroom
    simp only [List.map_cons, List.sum_cons] at hroom
    obtain ⟨h64, hfit⟩ := hsub _ List.mem_cons_self
    have hle := sibsN_length_le law l.1.val l1.1.val iter.slice.val[iter.i].height.val
      iter.slice.val[iter.i].pos.1 iter.slice.val[iter.i].leaf_start.1.val
    step with collect_siblings.spec law ret l l1 _ iter.slice.val[iter.i] siblings rfl h64 hfit
      (by omega) as ⟨s1, hs1'⟩
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    step with ih iter1 s1 (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact fun t ht => hsub t (List.mem_cons_of_mem _ ht))
      (by
        rw [hs1, hi1']
        have := congrArg List.length hs1'
        simp only [List.length_append, List.length_map] at this
        simp only [alloc.vec.Vec.length] at *
        omega) as ⟨r, hr⟩
    rw [hr, hs1', hs1, hi1']
    conv_rhs => rw [List.drop_eq_getElem_cons hlt]
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]

end Subtrees

/-! ## The plan -/

/-- The subtree of a peak. -/
def toSub (pk : element.Peak) : merkle.proof.Subtree F :=
  { pos := (pk.position, ()), height := pk.height, leaf_start := (pk.start, ()) }

set_option maxHeartbeats 2000000 in
/-- The walk over the peaks of `RangePlan::new` sorts a run of peaks into those before the range,
those overlapping it and those after it. -/
theorem new_loop0.spec {it : PT} {s : Std.U64} {ps : List element.Peak} (run : Run FI it s ps) :
    ∀ (l l1 : merkle.location.Location F) (before overlapping : alloc.vec.Vec (merkle.proof.Subtree F))
      (after : alloc.vec.Vec (merkle.position.Position F)) (leaf_start : merkle.location.Location F),
      leaf_start.1 = s →
      before.length + overlapping.length + after.length + ps.length ≤ 64 →
      merkle.proof.RangePlan.new_loop0 FI it l l1 before overlapping after leaf_start ⦃ r =>
        r.1.val = before.val ++ (ps.filter (IsBefore l.1.val)).map toSub ∧
        r.2.1.val = overlapping.val ++ (ps.filter (IsOver l.1.val l1.1.val)).map toSub ∧
        r.2.2.val = after.val ++ (ps.filter (IsAfter l.1.val l1.1.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ⦄ := by
  induction run with
  | done ho =>
    intro l l1 before overlapping after leaf_start _ _
    rw [merkle.proof.RangePlan.new_loop0]
    simp [ho]
  | @step it it' s s' p h ps ho h64 hs' run ih =>
    intro l l1 before overlapping after leaf_start hls hlen
    rw [merkle.proof.RangePlan.new_loop0]
    simp only [ho, Std.bind_ok]
    have hfit : s.val + 2 ^ h.val ≤ Std.U64.max := by rw [← hs']; scalar_tac
    step with surface.subtree_leaf_end.spec { pos := p, height := h, leaf_start } h64
      (by rw [hls]; exact hfit) as ⟨le, hle⟩
    have hle' : le.1 = s' := by
      apply UScalar.eq_of_val_eq; rw [hle, hs', hls]
    step with is_before.spec { pos := p, height := h, leaf_start } { start := l, «end» := l1 } h64
      (by rw [hls]; exact hfit) as ⟨b, hb⟩
    simp only [List.length_cons] at hlen
    have hp : ({ pos := p, height := h, leaf_start } : merkle.proof.Subtree F) =
        toSub { position := p.1, height := h, start := s } := by
      obtain ⟨pp, u⟩ := p; obtain ⟨ls, u'⟩ := leaf_start; simp only at hls; subst hls; rfl
    split
    · step as ⟨v, hv⟩
      step with ih l l1 v overlapping after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
      simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
    · rw [location_ge_eq]
      simp only [Std.bind_ok]
      split
      · step as ⟨v, hv⟩
        step with ih l l1 before overlapping v le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]
      · step as ⟨v, hv⟩
        step with ih l l1 before v after le hle' (by simp only [alloc.vec.Vec.length] at *; simp [hv]; omega)
        simp_all [IsBefore, IsOver, IsAfter, List.filter_cons]

/-- Every peak is before, overlapping or after a range. -/
theorem filters_length (s e : Nat) : ∀ (ps : List element.Peak),
    (ps.filter (IsBefore s)).length + (ps.filter (IsOver s e)).length +
      (ps.filter (IsAfter s e)).length = ps.length := by
  intro ps
  induction ps with
  | nil => simp
  | cons pk ps ih =>
    have hO : IsOver s e pk = (!IsBefore s pk && decide (pk.start.val < e)) := rfl
    have hA : IsAfter s e pk = (!IsBefore s pk && decide (e ≤ pk.start.val)) := rfl
    by_cases he : e ≤ pk.start.val
    · have he2 : ¬pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega
    · have he2 : pk.start.val < e := by omega
      cases hb : IsBefore s pk <;> simp [List.filter_cons, hO, hA, hb, he, he2] <;> omega

/-- The leaves of a list of peaks. -/
def widthN (ps : List element.Peak) : Nat := (ps.map (fun pk => 2 ^ pk.height.val)).sum

theorem validFrom_width : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    x + widthN ps = n := by
  intro ps
  induction ps with
  | nil => intro x n h; simp [ValidFrom] at h; simp [widthN, h]
  | cons pk ps ih =>
    intro x n h
    obtain ⟨_, _, _, hr⟩ := h
    have := ih _ _ hr
    simp only [widthN, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem width_filter_le (p : element.Peak → Bool) : ∀ (ps : List element.Peak),
    widthN (ps.filter p) ≤ widthN ps := by
  intro ps
  induction ps with
  | nil => simp [widthN]
  | cons pk ps ih =>
    have := Nat.two_pow_pos pk.height.val
    simp only [List.filter_cons]
    split <;> simp only [widthN, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

theorem validFrom_mem : ∀ (ps : List element.Peak) (x n : Nat), ValidFrom ps x n →
    ∀ pk ∈ ps, x ≤ pk.start.val ∧ pk.height.val < 64 ∧
      pk.start.val + 2 ^ pk.height.val ≤ Std.U64.max := by
  intro ps
  induction ps with
  | nil => intro x n _ pk h; simp at h
  | cons q ps ih =>
    intro x n h pk hm
    obtain ⟨h1, h2, h3, hr⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by omega, h2, by omega⟩
    · obtain ⟨a, b, d⟩ := ih _ _ hr pk hm
      have := Nat.two_pow_pos q.height.val
      exact ⟨by omega, b, d⟩

/-- Some peak overlaps a nonempty range of locations within the leaves. -/
theorem exists_over : ∀ (ps : List element.Peak) (x n s e : Nat), ValidFrom ps x n →
    x ≤ s → s < n → s < e → ∃ pk ∈ ps, IsOver s e pk = true := by
  intro ps
  induction ps with
  | nil => intro x n s e h hx hs _; simp [ValidFrom] at h; omega
  | cons pk ps ih =>
    intro x n s e h hx hs hse
    obtain ⟨h1, h2, h3, hr⟩ := h
    by_cases hb : pk.start.val + 2 ^ pk.height.val ≤ s
    · obtain ⟨q, hq, hq'⟩ := ih _ _ s e hr (by omega) hs hse
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
    · exact ⟨pk, List.mem_cons_self, by simp [IsOver, IsBefore, hb]; omega⟩

section Plan

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
  (ret : surface.Returns FI HI)

include ret in
/-- A leaf count at which `FamilyNodes::peaks` lists peaks is a valid size, and the family's
iterator of peaks at it runs through those peaks. -/
theorem peaks_some_run (v : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI
      { hasher, family := () } v = ok (some l)) :
    ∃ size it, merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from FI (v, ()) =
      ok (.Ok size) ∧ FI.peaks size = ok it ∧ Run FI it 0#u64 l.val := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks at hp
  obtain ⟨r, hr, -⟩ := spec_exists (surface.position_try_from.spec ret (v, ()))
  rw [surface.location_new_eq, Std.bind_ok, hr] at hp
  cases r with
  | Err e => simp at hp
  | Ok size =>
  obtain ⟨it, hit⟩ := ret.peaks size
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit] at hp
  have h := peaks_loop.spec_run ret.next 64 it 0#u64 (alloc.vec.Vec.new _) (by simp)
  rw [hp, Std.WP.spec_ok] at h
  obtain ⟨ps, hps, run⟩ := h l rfl
  refine ⟨size, it, hr, hit, ?_⟩
  simpa [hps] using run

set_option maxHeartbeats 4000000 in
include ret in
/-- `RangePlan::new` of a nonempty range within a leaf count at which `FamilyNodes::peaks` lists
peaks sorts those peaks around the range and collects the siblings `sibsN` lists. -/
theorem range_plan_new.spec (v s e : Std.U64) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI
      { hasher, family := () } v = ok (some l))
    (valid : ValidFrom l.val 0 v.val) (small : l.length ≤ 64)
    (hse : s.val < e.val) (hev : e.val ≤ v.val) (room : v.val ≤ Std.Usize.max) :
    merkle.proof.RangePlan.new FI (v, ()) { start := (s, ()), «end» := (e, ()) } ⦃ r =>
      ∃ plan, r = .Ok plan ∧ plan.leaves = (v, ()) ∧
        plan.range = { start := (s, ()), «end» := (e, ()) } ∧
        plan.before.val = (l.val.filter (IsBefore s.val)).map toSub ∧
        plan.overlapping.val = (l.val.filter (IsOver s.val e.val)).map toSub ∧
        plan.after.val = (l.val.filter (IsAfter s.val e.val)).map
          (fun pk => ((pk.position, ()) : merkle.position.Position F)) ∧
        plan.siblings.val = ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
          sibsN law s.val e.val pk.position pk.height.val pk.start.val)).map
          (fun q => ((q.1, ()) : merkle.position.Position F)) ⦄ := by
  obtain ⟨size, it, htf, hit, run⟩ := peaks_some_run ret v l hp
  have hfl := filters_length s.val e.val l.val
  unfold merkle.proof.RangePlan.new
  rw [location_ge_eq]
  simp only [Std.bind_ok, show ¬(e.val ≤ s.val) by omega, decide_false, Bool.false_eq_true,
    ite_false]
  rw [surface.location_gt_eq]
  simp only [Std.bind_ok, show ¬(v.val < e.val) by omega, decide_false, Bool.false_eq_true,
    ite_false, htf, core.result.Result.Insts.CoreOpsTry.branch, surface.location_new_eq, hit]
  step with new_loop0.spec run (s, ()) (e, ()) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new _) (0#u64, ()) rfl (by simp only [alloc.vec.Vec.length] at small; simp; omega)
    as ⟨before, overlapping, after, hb, ho, ha⟩
  simp only [alloc.vec.Vec.new, List.nil_append] at hb ho ha
  obtain ⟨pk, hpk, hov⟩ := exists_over l.val 0 v.val s.val e.val valid (by omega) (by omega) hse
  have hne : overlapping.val ≠ [] := by
    rw [ho]; simp [alloc.vec.Vec.new]
    exact ⟨pk, hpk, hov⟩
  step*
  · rw [b2_post]; intro h; apply hne
    simpa [alloc.vec.Vec.length] using h
  · have hw := validFrom_width l.val 0 v.val valid
    have hwf := width_filter_le (IsOver s.val e.val) l.val
    have hd : iter1.slice.val.drop iter1.i = (l.val.filter (IsOver s.val e.val)).map toSub := by
      rw [iter1_post, iter1_post1, deref_val, ho]; simp
    step with new_loop1.spec law ret (s, ()) (e, ()) _ iter1 (alloc.vec.Vec.new _) rfl
      (by
        rw [hd]
        intro t ht
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
        obtain ⟨_, h1, h2⟩ := validFrom_mem l.val 0 v.val valid q (List.mem_filter.mp hq).1
        exact ⟨h1, h2⟩)
      (by
        rw [hd]
        simp only [widthN] at hw hwf
        simp only [List.map_map]
        simp [alloc.vec.Vec.length]
        have : (List.map ((fun t => 2 ^ t.height.val) ∘ (toSub (F := F)))
            (List.filter (IsOver s.val e.val) l.val)).sum =
            (List.map (fun pk => 2 ^ pk.height.val) (List.filter (IsOver s.val e.val) l.val)).sum := by
          rfl
        omega) as ⟨sibs, hsibs⟩
    refine ⟨_, rfl, rfl, rfl, by simpa using hb, by simpa using ho, by simpa using ha, ?_⟩
    simp only
    rw [hsibs, hd]
    simp [List.flatMap_map, toSub]

/-! ## The layout -/

omit ret in
/-- The hasher's fold is `FamilyNodes`' fold. -/
theorem hasher_fold_eq (a b : D) : HI.fold hasher a b = ok (foldF law a b) := by
  have := fold.spec law a b
  obtain ⟨d, hd, hp⟩ := spec_exists this
  simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes,
    merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.fold] at hd
  rw [hd, hp]

omit law ret in
/-- Whether a bagging is backward. -/
def backwardOf : merkle.Bagging → Bool
  | .ForwardFold => false
  | .BackwardFold => true

omit law ret in
/-- `Blueprint::from_plan` splits the peaks before the range at the number it folds and those after
it at the number it lists. -/
theorem from_plan.spec (plan : merkle.proof.RangePlan F) (I : Std.Usize) (bagging : merkle.Bagging)
    (hI : I.val ≤ plan.before.length + plan.overlapping.length + plan.after.length)
    (small : plan.before.length + plan.overlapping.length + plan.after.length ≤ 64) :
    merkle.proof.Blueprint.from_plan FI plan I bagging ⦃ r => ∃ bp, r = .Ok bp ∧
      bp.leaves = plan.leaves ∧ bp.siblings = plan.siblings ∧
      bp.fold_prefix.val = plan.before.val.take
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.prefix_active_peaks.val = plan.before.val.drop
        (if backwardOf bagging then min I.val plan.before.length else plan.before.length) ∧
      bp.after_peaks.val = plan.after.val.take
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ∧
      bp.suffix_peaks.val = plan.after.val.drop
        (if backwardOf bagging then
          min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
        else plan.after.length) ⦄ := by
  unfold merkle.proof.Blueprint.from_plan
  simp only [alloc.vec.Vec.length] at hI small
  cases bagging
  · step*
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp_all [alloc.vec.Vec.length, backwardOf]
  · step*
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp only [backwardOf, ite_true]
    simp only [core.cmp.impls.OrdUsize.min] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [prefix_active_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [prefix_active_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post1]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac
    · rw [suffix_peaks_post]; congr 1; split_ifs <;> simp [Nat.min_def, x_post, first_after_post] <;> (try intro) <;> scalar_tac

end Plan

/-! ## Building the proof -/

section Build

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
  {T : Type _}
  (NC : core.ops.function.Fn T (merkle.position.Position F) (core.result.Result D (merkle.Error F)))
  (node : T)

/-- `node` returns the digest `d` for each position `p`. -/
def Reads (ps : List (merkle.position.Position F)) (ds : List D) : Prop :=
  List.Forall₂ (fun p d => NC.call node p = ok (.Ok d)) ps ds

theorem reads_length {ps : List (merkle.position.Position F)} {ds : List D}
    (h : Reads NC node ps ds) : ds.length = ps.length := (List.Forall₂.length_eq h).symm

theorem push_positions_loop.spec : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.position.Position F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Reads NC node (iter.slice.val.drop iter.i) ds → digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.push_positions_loop NC iter node digests ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.push_positions_loop]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr
    cases hr
    rw [ho, hnone]
    simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.push_positions_loop]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]
    simp only
    rw [List.drop_eq_getElem_cons hlt] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', NC.call node iter.slice.val[iter.i] = ok (.Ok d) ∧
        Reads NC node (iter.slice.val.drop (iter.i + 1)) ds' ∧ ds = d :: ds' := by
      cases hr with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [hd]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, hr1, hr2⟩
    exact ⟨hr1, by rw [hr2, hd1]; simp⟩

theorem push_subtrees_loop.spec : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) (digests : alloc.vec.Vec D)
    (ds : List D), iter.slice.length - iter.i = m →
    Reads NC node ((iter.slice.val.drop iter.i).map (·.pos)) ds →
    digests.length + ds.length ≤ Std.Usize.max →
    merkle.proof.push_subtrees_loop NC iter node digests ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = digests.val ++ ds ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter digests ds hm hr _
    rw [merkle.proof.push_subtrees_loop]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr
    cases hr
    rw [ho, hnone]
    simp
  | succ m ih =>
    intro iter digests ds hm hr hroom
    rw [merkle.proof.push_subtrees_loop]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]
    simp only
    rw [List.drop_eq_getElem_cons hlt, List.map_cons] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', NC.call node iter.slice.val[iter.i].pos = ok (.Ok d) ∧
        Reads NC node ((iter.slice.val.drop (iter.i + 1)).map (·.pos)) ds' ∧ ds = d :: ds' := by
      cases hr with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [hd]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    simp only [List.length_cons] at hroom
    step as ⟨digests1, hd1⟩
    step with ih iter1 digests1 ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr')
      (by simp only [alloc.vec.Vec.length] at *; rw [hd1]; simp; omega) as ⟨r, hr1, hr2⟩
    exact ⟨hr1, by rw [hr2, hd1]; simp⟩

theorem fold_subtrees_loop.spec : ∀ (m : Nat)
    (iter : core.slice.iter.Iter (merkle.proof.Subtree F)) (acc : D)
    (ds : List D), iter.slice.length - iter.i = m →
    Reads NC node ((iter.slice.val.drop iter.i).map (·.pos)) ds →
    merkle.proof.fold_subtrees_loop HI NC iter hasher node acc ⦃ r =>
      r = .Ok (ds.foldl (foldF law) acc) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro iter acc ds hm hr
    rw [merkle.proof.fold_subtrees_loop]
    step as ⟨o, iter1, ho, _, _⟩
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hm; omega
    have : iter.slice.val.drop iter.i = [] := by
      apply List.drop_eq_nil_of_le; simp only [Slice.length] at hm; omega
    rw [this] at hr
    cases hr
    rw [ho, hnone]
    simp
  | succ m ih =>
    intro iter acc ds hm hr
    rw [merkle.proof.fold_subtrees_loop]
    step as ⟨o, iter1, ho, hs1, hi1⟩
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hm; omega
    rw [ho, List.getElem?_eq_getElem hlt]
    simp only
    rw [List.drop_eq_getElem_cons hlt, List.map_cons] at hr
    obtain ⟨d, ds', hd, hr', rfl⟩ : ∃ d ds', NC.call node iter.slice.val[iter.i].pos = ok (.Ok d) ∧
        Reads NC node ((iter.slice.val.drop (iter.i + 1)).map (·.pos)) ds' ∧ ds = d :: ds' := by
      cases hr with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    rw [hd]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hasher_fold_eq law]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    step with ih iter1 _ ds' (by rw [hs1, hi1']; simp only [Slice.length] at hm ⊢; omega)
      (by rw [hs1, hi1']; exact hr') as ⟨r, hr1⟩
    rw [hr1]; simp

/-- Bagging from the newest: `ds` folded from the right into `acc`. -/
theorem bag_positions_loop.spec (positions : Slice (merkle.position.Position F)) :
    ∀ (i : Std.Usize) (acc : D) (ds : List D), i.val ≤ positions.length →
    Reads NC node (positions.val.take i.val) ds →
    merkle.proof.bag_positions_loop HI NC hasher node positions acc i ⦃ r =>
      r = .Ok (ds.foldr (fun d a => foldF law d a) acc) ⦄ := by
  intro i
  induction h : i.val generalizing i with
  | zero =>
    intro acc ds hi hr
    rw [merkle.proof.bag_positions_loop]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this, ite_false]
    simp only [List.take_zero] at hr
    cases hr
    simp
  | succ k ih =>
    intro acc ds hi hr
    rw [merkle.proof.bag_positions_loop]
    have : i > 0#usize := by scalar_tac
    simp only [this, ite_true]
    have hk : k < positions.val.length := by simp only [Slice.length] at hi; omega
    obtain ⟨ds', d, hr', hd, rfl⟩ : ∃ ds' d, Reads NC node (positions.val.take k) ds' ∧
        NC.call node positions.val[k] = ok (.Ok d) ∧ ds = ds' ++ [d] := by
      have h1 := List.forall₂_take k hr
      have h2 := List.forall₂_drop k hr
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      rw [List.drop_take, show k + 1 - k = 1 by omega, List.drop_eq_getElem_cons hk,
        List.take_succ_cons, List.take_zero] at h2
      generalize hx : ds.drop k = x at h2
      cases h2 with
      | cons h3 h4 =>
        cases h4
        refine ⟨_, _, h1, h3, ?_⟩
        rw [← hx, List.take_append_drop]
    step as ⟨i1, hi1⟩
    step as ⟨p, hp⟩
    have hi1k : i1.val = k := by omega
    have hpk : p = positions.val[k] := by rw [hp]; simp [hi1k]
    rw [hpk, hd]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hasher_fold_eq law]
    step with ih i1 hi1k (foldF law d acc) ds' (by omega) hr' as ⟨r, hr1⟩
    rw [hr1]; simp

theorem push_positions.spec (positions : Slice (merkle.position.Position F))
    (digests : alloc.vec.Vec D) (ds : List D) (hr : Reads NC node positions.val ds)
    (room : digests.length + ds.length ≤ Std.Usize.max) :
    merkle.proof.push_positions FI NC node positions digests ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = digests.val ++ ds ⦄ := by
  unfold merkle.proof.push_positions
  step as ⟨iter, hit, hit0⟩
  exact push_positions_loop.spec NC node _ iter digests ds rfl (by simpa [hit, hit0] using hr) room

theorem push_subtrees.spec (subtrees : Slice (merkle.proof.Subtree F))
    (digests : alloc.vec.Vec D) (ds : List D) (hr : Reads NC node (subtrees.val.map (·.pos)) ds)
    (room : digests.length + ds.length ≤ Std.Usize.max) :
    merkle.proof.push_subtrees FI NC node subtrees digests ⦃ r =>
      r.1 = .Ok () ∧ r.2.val = digests.val ++ ds ⦄ := by
  unfold merkle.proof.push_subtrees
  step as ⟨iter, hit, hit0⟩
  exact push_subtrees_loop.spec NC node _ iter digests ds rfl (by simpa [hit, hit0] using hr) room

theorem fold_subtrees.spec (acc : D) (subtrees : Slice (merkle.proof.Subtree F)) (ds : List D)
    (hr : Reads NC node (subtrees.val.map (·.pos)) ds) :
    merkle.proof.fold_subtrees FI HI NC hasher node acc subtrees ⦃ r =>
      r = .Ok (ds.foldl (foldF law) acc) ⦄ := by
  unfold merkle.proof.fold_subtrees
  step as ⟨iter, hit, hit0⟩
  exact fold_subtrees_loop.spec law NC node _ iter acc ds rfl (by simpa [hit, hit0] using hr)

theorem bag_positions.spec (acc : D) (positions : Slice (merkle.position.Position F)) (ds : List D)
    (hr : Reads NC node positions.val ds) :
    merkle.proof.bag_positions FI HI NC hasher node acc positions ⦃ r =>
      r = .Ok (ds.foldr (fun d a => foldF law d a) acc) ⦄ := by
  unfold merkle.proof.bag_positions
  exact bag_positions_loop.spec law NC node positions _ acc ds (by simp [Slice.length])
    (by simpa [Slice.len] using hr)

end Build

section Proof

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
  {T : Type _} (GI : core.ops.function.Fn T (merkle.position.Position F) (Option D)) (g : T)

local notation "NodeI" => merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError FI HI GI

/-- `get_node` supplies the digest `d` at each position `p`. -/
def Gets (ps : List (merkle.position.Position F)) (ds : List D) : Prop :=
  List.Forall₂ (fun p d => GI.call g p = ok (some d)) ps ds

theorem gets_reads {ps : List (merkle.position.Position F)} {ds : List D} (h : Gets GI g ps ds) :
    Reads (NodeI) g ps ds := by
  refine List.Forall₂.imp (fun p d hp => ?_) h
  simp [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError,
    merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
    hp, core.option.Option.ok_or]

theorem bagList_append (z : D) : ∀ (xs : List D),
    bagList law (xs ++ [z]) = some (xs.foldr (fun d a => foldF law d a) z) := by
  intro xs
  induction xs with
  | nil => simp [bagList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [bagList]
    | cons y ys =>
      simp only [List.cons_append, bagList] at ih ⊢
      rw [ih]
      simp

theorem branch_ok_eq {α β : Type _} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok (E := β) v) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

theorem forall₂_snoc {α β : Type _} {R : α → β → Prop} : ∀ (l : List α) (a : α) (ds : List β),
    List.Forall₂ R (l ++ [a]) ds → ∃ ds' d, List.Forall₂ R l ds' ∧ R a d ∧ ds = ds' ++ [d] := by
  intro l
  induction l with
  | nil =>
    intro a ds h
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, List.Forall₂.nil, h1, rfl⟩
  | cons x l ih =>
    intro a ds h
    cases h with
    | cons h1 h2 =>
      obtain ⟨ds', d, h3, h4, rfl⟩ := ih a _ h2
      exact ⟨_ :: ds', d, List.Forall₂.cons h1 h3, h4, rfl⟩

set_option maxHeartbeats 4000000 in
/-- The part of `Blueprint::build_proof` after the leading accumulator. -/
theorem build_tail.spec (bp : merkle.proof.Blueprint F) (I : Std.Usize) (X : alloc.vec.Vec D)
    (dPA dAP dS dSib : List D)
    (hPA : Gets GI g (bp.prefix_active_peaks.val.map (·.pos)) dPA)
    (hAP : Gets GI g bp.after_peaks.val dAP)
    (hS : Gets GI g bp.suffix_peaks.val dS)
    (hSib : Gets GI g bp.siblings.val dSib)
    (room : X.length + dPA.length + dAP.length + 1 + dSib.length ≤ Std.Usize.max) :
    (do
      let (r, digests1) ← merkle.proof.push_subtrees FI NodeI g bp.prefix_active_peaks.deref X
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
        | core.ops.control_flow.ControlFlow.Continue a => do
          let (r1, digests2) ← merkle.proof.push_positions FI NodeI g bp.after_peaks.deref digests1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
            | core.ops.control_flow.ControlFlow.Continue a => do
              let o1 ← core.slice.Slice.split_last bp.suffix_peaks.deref
              match o1 with
                | none => do
                  let (r2, digests3) ← merkle.proof.push_positions FI NodeI g bp.siblings.deref digests2
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue a =>
                      ok (core.result.Result.Ok ({ leaves := bp.leaves, inactive_peaks := I, digests := digests3 } : merkle.proof.Proof F D))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
                        (core.convert.FromSame (merkle.Error F)) residual
                | some p =>
                  let (last_pos, rest) := p
                  do
                  let r2 ←
                    merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call FI
                        HI GI g last_pos
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue val => do
                      let r3 ← merkle.proof.bag_positions FI HI NodeI hasher g val rest
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                      match cf3 with
                        | core.ops.control_flow.ControlFlow.Continue val1 => do
                          let digests3 ← digests2.push val1
                          let (r2, digests3) ← merkle.proof.push_positions FI NodeI g bp.siblings.deref digests3
                          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                          match cf2 with
                            | core.ops.control_flow.ControlFlow.Continue a =>
                              ok
                                (core.result.Result.Ok
                                  { leaves := bp.leaves, inactive_peaks := I, digests := digests3 })
                            | core.ops.control_flow.ControlFlow.Break residual =>
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
                                (core.convert.FromSame (merkle.Error F)) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
                            (core.convert.FromSame (merkle.Error F)) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
                        (core.convert.FromSame (merkle.Error F)) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
                (core.convert.FromSame (merkle.Error F)) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (merkle.proof.Proof F D)
            (core.convert.FromSame (merkle.Error F)) residual) ⦃ r => ∃ proof, r = .Ok proof ∧
      proof.leaves = bp.leaves ∧ proof.inactive_peaks = I ∧
      proof.digests.val = X.val ++ dPA ++ dAP ++ (bagList law dS).toList ++ dSib ⦄ := by
  have lPA := List.Forall₂.length_eq hPA
  have lAP := List.Forall₂.length_eq hAP
  simp only [List.length_map] at lPA lAP
  simp only [alloc.vec.Vec.length] at room
  step with push_subtrees.spec NodeI g bp.prefix_active_peaks.deref X dPA
    (gets_reads GI g (by simpa [deref_val] using hPA)) (by simp only [alloc.vec.Vec.length]; omega)
    as ⟨r, d1, hr, hd1⟩
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step with push_positions.spec NodeI g bp.after_peaks.deref d1 dAP
    (gets_reads GI g (by simpa [deref_val] using hAP))
    (by simp only [alloc.vec.Vec.length, hd1, List.length_append]; omega)
    as ⟨r1, d2, hr1, hd2⟩
  simp only [hr1, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step as ⟨o1, ho1, ho2⟩
  cases o1 with
  | none =>
    have he : bp.suffix_peaks.val = [] := by simpa [deref_val] using ho1.mp rfl
    rw [he] at hS
    cases hS
    simp only
    step with push_positions.spec NodeI g bp.siblings.deref d2 dSib
      (gets_reads GI g (by simpa [deref_val] using hSib))
      (by simp only [alloc.vec.Vec.length, hd1, hd2, List.length_append]; omega)
      as ⟨r2, d3, hr2, hd3⟩
    simp only [hr2, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp [hd3, hd2, hd1, bagList]
  | some p =>
    obtain ⟨last, rest⟩ := p
    obtain ⟨hsv, -⟩ := ho2 last rest rfl
    rw [deref_val] at hsv
    rw [hsv] at hS
    obtain ⟨dR, dl, hR, hl, rfl⟩ := forall₂_snoc _ _ _ hS
    simp only
    have hcl : merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call
        FI HI GI g last = ok (.Ok dl) := by
      simp [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
        hl, core.option.Option.ok_or]
    simp only [uncurry, hcl, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with bag_positions.spec law NodeI g dl rest dR (gets_reads GI g hR) as ⟨r3, hr3⟩
    try simp only [hr3, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have hl2 : d2.val.length < Std.Usize.max := by
      simp only [hd1, hd2, List.length_append]; omega
    step as ⟨d3, hd3⟩
    step with push_positions.spec NodeI g bp.siblings.deref d3 dSib
      (gets_reads GI g (by simpa [deref_val] using hSib))
      (by simp only [alloc.vec.Vec.length, hd1, hd2, hd3, List.length_append, List.length_singleton]; omega)
      as ⟨r2, d4, hr2, hd4⟩
    simp only [hr2, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp [hd4, hd3, hd2, hd1, bagList_append law]

set_option maxHeartbeats 4000000 in
/-- `Blueprint::build_proof` lays out the digests `get_node` supplies: the fold of those of the
peaks folded before the range, those of the peaks listed, the bag of those of the peaks bagged
after it, and those of the siblings. -/
theorem build_proof.spec (bp : merkle.proof.Blueprint F) (I : Std.Usize)
    (dF dPA dAP dS dSib : List D)
    (hF : Gets GI g (bp.fold_prefix.val.map (·.pos)) dF)
    (hPA : Gets GI g (bp.prefix_active_peaks.val.map (·.pos)) dPA)
    (hAP : Gets GI g bp.after_peaks.val dAP)
    (hS : Gets GI g bp.suffix_peaks.val dS)
    (hSib : Gets GI g bp.siblings.val dSib)
    (room : bp.prefix_active_peaks.length + bp.after_peaks.length + bp.siblings.length + 2 ≤
      Std.Usize.max) :
    merkle.proof.Blueprint.build_proof FI HI GI bp hasher I g ⦃ r => ∃ proof, r = .Ok proof ∧
      proof.leaves = bp.leaves ∧ proof.inactive_peaks = I ∧
      proof.digests.val = (foldList law dF).toList ++ dPA ++ dAP ++ (bagList law dS).toList ++
        dSib ⦄ := by
  have lPA := List.Forall₂.length_eq hPA
  have lAP := List.Forall₂.length_eq hAP
  have lSib := List.Forall₂.length_eq hSib
  simp only [List.length_map] at lPA lAP lSib
  simp only [alloc.vec.Vec.length] at room
  have hsum : ∀ (a : Nat), a ≤ 1 → ∀ (b : Nat), b ≤ 1 →
      a + dPA.length + dAP.length + dSib.length + b ≤ Std.Usize.max := by
    intro a ha b hb
    omega
  unfold merkle.proof.Blueprint.build_proof
  obtain ⟨o, ho, hop⟩ := spec_exists (core.slice.Slice.split_first.spec bp.fold_prefix.deref)
  simp only [ho]
  step*
  all_goals by_cases hb : b = true <;> simp only [hb, ite_true, ite_false, Std.bind_ok, Bool.false_eq_true]
  all_goals step*
  all_goals by_cases hb1 : b1 = true <;> simp only [hb1, core.convert.num.FromUsizeBool.from,
    decide_true, decide_false, not_true_eq_false, not_false_eq_true, lift, Std.bind_ok, ite_true,
    ite_false, Bool.false_eq_true]
  all_goals step*
  all_goals try
    (have hnone : o = none := ‹_›
     have he : bp.fold_prefix.val = [] := by simpa [deref_val] using hop.1.mp hnone
     rw [he] at hF
     cases hF
     have ht := build_tail.spec law GI g bp I (alloc.vec.Vec.with_capacity D i8) dPA dAP dS dSib
       hPA hAP hS hSib
       (by
         simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.length]
         have := hsum 0 (by omega) 1 (by omega); omega)
     apply Std.WP.spec_mono ht
     rintro r ⟨proof, h1, h2, h3, h4⟩
     exact ⟨proof, h1, h2, h3, by
       rw [h4]; simp [foldList, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩)
  all_goals
    (obtain ⟨first, rest⟩ := p
     have hsome : o = some (first, rest) := ‹_›
     obtain ⟨hfv, -⟩ := hop.2 first rest hsome
     rw [deref_val] at hfv
     rw [hfv, List.map_cons] at hF
     obtain ⟨d0, dF', h0, hF', rfl⟩ : ∃ d0 dF', GI.call g first.pos = ok (some d0) ∧
         Gets GI g (rest.val.map (·.pos)) dF' ∧ dF = d0 :: dF' := by
       cases hF with
       | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
     have hcl : merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call
         FI HI GI g first.pos = ok (.Ok d0) := by
       simp [merkle.proof.Blueprint.build_proof.closure.Insts.CoreOpsFunctionFnTuplePositionResultClause1_DigestError.call,
         h0, core.option.Option.ok_or]
     simp only [uncurry, hcl, Std.bind_ok, branch_ok_eq]
     step with fold_subtrees.spec law NodeI g d0 rest dF' (gets_reads GI g hF') as ⟨r1, hr1⟩
     simp only [hr1, Std.bind_ok, branch_ok_eq]
     have hcap : (alloc.vec.Vec.with_capacity D i8).length < Std.Usize.max := by
       simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.length]
       have := hsum 1 (by omega) 1 (by omega); omega
     step as ⟨X, hX⟩
     have ht := build_tail.spec law GI g bp I X dPA dAP dS dSib hPA hAP hS hSib
       (by
         simp only [alloc.vec.Vec.length, hX]
         simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
         have := hsum 1 (by omega) 1 (by omega); omega)
     apply Std.WP.spec_mono ht
     rintro r ⟨proof, h1, h2, h3, h4⟩
     exact ⟨proof, h1, h2, h3, by
       rw [h4, hX]; simp [foldList, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]⟩)

end Proof

/-! ## The honest proof -/

section Honest

variable {A : core.convert.AsRef D (Slice Std.U8)} {hasher : H}
  (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
  (ret : surface.Returns FI HI)
  {T : Type _} (GI : core.ops.function.Fn T (merkle.position.Position F) (Option D)) (g : T)

omit ret in
theorem gets_map {α : Type _} (xs : List α) (fp : α → merkle.position.Position F) (fd : α → D)
    (h : ∀ x ∈ xs, GI.call g (fp x) = ok (some (fd x))) : Gets GI g (xs.map fp) (xs.map fd) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

omit ret in
/-- `FamilyNodes`' bagging is the hasher's. -/
theorem backward_eq (b : merkle.Bagging) (hb : HI.root_bagging hasher = ok b) :
    backwardF law = backwardOf b := by
  have := backward.spec law
  obtain ⟨o, ho, hp⟩ := spec_exists this
  simp only [merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes,
    merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.backward, hb,
    Std.bind_ok, merkle.Bagging.Insts.CoreCmpPartialEqBagging.eq] at ho
  rw [← hp]
  cases b <;> simp_all [backwardOf] <;> rw [← ho] <;> simp [read_discriminant, merkle.Bagging.read_discriminant]

omit ret in
theorem gets_flatMap {α : Type _} (f : α → List (merkle.position.Position F)) (h : α → List D) :
    ∀ (xs : List α), (∀ x ∈ xs, Gets GI g (f x) (h x)) → Gets GI g (xs.flatMap f) (xs.flatMap h) := by
  intro xs
  induction xs with
  | nil => intro _; exact List.Forall₂.nil
  | cons x xs ih =>
    intro hx
    simp only [List.flatMap_cons]
    exact List.rel_append (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))

theorem flatMap_sibs_length (s e : Nat) : ∀ (ps : List element.Peak),
    (ps.flatMap (fun pk => sibsN law s e pk.position pk.height.val pk.start.val)).length ≤
      widthN ps := by
  intro ps
  induction ps with
  | nil => simp [widthN]
  | cons pk ps ih =>
    have := sibsN_length_le law s e pk.height.val pk.position pk.start.val
    simp only [List.flatMap_cons, List.length_append, widthN, List.map_cons, List.sum_cons] at ih ⊢
    omega

set_option maxHeartbeats 4000000 in
include ret in
/-- `RangePlan::build` of the plan `RangePlan::new` gives, with a `get_node` that supplies the
honest digest of every peak and every sibling, lays out the honest proof. -/
theorem range_plan_build.spec (el : Nat → Slice Std.U8) (v s e : Std.U64)
    (l : alloc.vec.Vec element.Peak) (valid : ValidFrom l.val 0 v.val) (small : l.length ≤ 64)
    (room : v.val + 200 ≤ Std.Usize.max) (plan : merkle.proof.RangePlan F) (I : Std.Usize)
    (hI : I.val ≤ l.length)
    (hb : plan.before.val = (l.val.filter (IsBefore s.val)).map toSub)
    (ho : plan.overlapping.val = (l.val.filter (IsOver s.val e.val)).map toSub)
    (ha : plan.after.val = (l.val.filter (IsAfter s.val e.val)).map
      (fun pk => ((pk.position, ()) : merkle.position.Position F)))
    (hs : plan.siblings.val = ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
      sibsN law s.val e.val pk.position pk.height.val pk.start.val)).map
      (fun q => ((q.1, ()) : merkle.position.Position F)))
    (hpeak : ∀ pk ∈ l.val, GI.call g (pk.position, ()) = ok (some (peakDigestN law el pk)))
    (hsib : ∀ pk ∈ l.val.filter (IsOver s.val e.val),
      ∀ q ∈ sibsN law s.val e.val pk.position pk.height.val pk.start.val,
      GI.call g (q.1, ()) = ok (some (treeN law el q.1 q.2.1 q.2.2))) :
    merkle.proof.RangePlan.build FI HI GI plan hasher I g ⦃ r => ∃ proof, r = .Ok proof ∧
      proof.leaves = plan.leaves ∧ proof.inactive_peaks = I ∧
      proof.digests.val = proofDigests law el s.val e.val I.val l.val ⦄ := by
  have hfl := filters_length s.val e.val l.val
  have hw := validFrom_width l.val 0 v.val valid
  have hwf := width_filter_le (IsOver s.val e.val) l.val
  have hsl := flatMap_sibs_length law s.val e.val (l.val.filter (IsOver s.val e.val))
  obtain ⟨bg, hbg⟩ := ret.root_bagging hasher
  have hbw := backward_eq law bg hbg
  have hlb : plan.before.length = (l.val.filter (IsBefore s.val)).length := by
    simp [alloc.vec.Vec.length, hb]
  have hlo : plan.overlapping.length = (l.val.filter (IsOver s.val e.val)).length := by
    simp [alloc.vec.Vec.length, ho]
  have hla : plan.after.length = (l.val.filter (IsAfter s.val e.val)).length := by
    simp [alloc.vec.Vec.length, ha]
  simp only [alloc.vec.Vec.length] at small hlb hlo hla hI
  unfold merkle.proof.RangePlan.build
  rw [hbg]
  simp only [Std.bind_ok]
  step with from_plan.spec plan I bg (by simp only [alloc.vec.Vec.length]; omega)
    (by simp only [alloc.vec.Vec.length]; omega) as ⟨r, bp, hrb, hleaves, hsibs, hfp, hpa, haf, hsu⟩
  simp only [hrb, branch_ok_eq, Std.bind_ok]
  have hmemB : ∀ x ∈ l.val.filter (IsBefore s.val), x ∈ l.val := fun x hx => (List.mem_filter.mp hx).1
  have hmemA : ∀ x ∈ l.val.filter (IsAfter s.val e.val), x ∈ l.val :=
    fun x hx => (List.mem_filter.mp hx).1
  apply Std.WP.spec_mono (build_proof.spec law GI g bp I
    (((l.val.filter (IsBefore s.val)).take
      (if backwardOf bg then min I.val plan.before.length else plan.before.length)).map
      (peakDigestN law el))
    (((l.val.filter (IsBefore s.val)).drop
      (if backwardOf bg then min I.val plan.before.length else plan.before.length)).map
      (peakDigestN law el))
    (((l.val.filter (IsAfter s.val e.val)).take
      (if backwardOf bg then
        min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
      else plan.after.length)).map (peakDigestN law el))
    (((l.val.filter (IsAfter s.val e.val)).drop
      (if backwardOf bg then
        min (I.val - (plan.before.length + plan.overlapping.length)) plan.after.length
      else plan.after.length)).map (peakDigestN law el))
    ((l.val.filter (IsOver s.val e.val)).flatMap (fun pk =>
      (sibsN law s.val e.val pk.position pk.height.val pk.start.val).map
        (fun t => treeN law el t.1 t.2.1 t.2.2)))
    ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro r ⟨proof, h1, h2, h3, h4⟩
    refine ⟨proof, h1, by rw [h2, hleaves], h3, ?_⟩
    rw [h4]
    simp only [proofDigests, hbw, hlb, hlo, hla]
  · rw [hfp, hb, ← List.map_take, List.map_map]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemB x (List.mem_of_mem_take hx)))
  · rw [hpa, hb, ← List.map_drop, List.map_map]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemB x (List.mem_of_mem_drop hx)))
  · rw [haf, ha, ← List.map_take]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemA x (List.mem_of_mem_take hx)))
  · rw [hsu, ha, ← List.map_drop]
    exact gets_map GI g _ _ _ (fun x hx => hpeak x (hmemA x (List.mem_of_mem_drop hx)))
  · rw [hsibs, hs, List.map_flatMap]
    apply gets_flatMap
    intro pk hpk
    exact gets_map GI g _ _ _ (fun q hq => hsib pk hpk q hq)
  · have h1 := congrArg List.length hpa
    have h2 := congrArg List.length haf
    have h4 := congrArg List.length hs
    simp only [List.length_drop, List.length_take, List.length_map] at h1 h2 h4
    simp only [alloc.vec.Vec.length] at *
    rw [h1, h2, hsibs, h4]
    have : (List.filter (IsAfter s.val e.val) l.val).length ≤ l.val.length := List.length_filter_le _ _
    have : (List.filter (IsBefore s.val) l.val).length ≤ l.val.length := List.length_filter_le _ _
    omega

omit ret in
/-- Each subtree `sibsN` lists is a node of the honest subtree it lies in. -/
theorem sibsN_entries (el : Nat → Slice Std.U8) (s e : Nat) : ∀ (n : Nat) (p : Std.U64) (f : Nat),
    ∀ q ∈ sibsN law s e p n f, (q.1, treeN law el q.1 q.2.1 q.2.2) ∈ entriesN law el p n f := by
  intro n
  induction n with
  | zero =>
    intro p f q hq
    simp only [sibsN] at hq
    split_ifs at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact entriesN_mem_root law el p 0 f
    · simp at hq
  | succ n ih =>
    intro p f q hq
    simp only [sibsN] at hq
    split_ifs at hq
    · simp only [List.mem_singleton] at hq; subst hq; exact entriesN_mem_root law el p (n + 1) f
    · simp at hq
    · rcases List.mem_append.mp hq with h | h
      · exact (entriesN_children law el p n f).1 _ (ih _ _ q h)
      · exact (entriesN_children law el p n f).2 _ (ih _ _ q h)

end Honest

end commonware_storage.merkle.formal.prover

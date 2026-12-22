module

public import CommonwareStorage.Merkle.MultiSort

/-! # Rebuilding the peaks of a multi-proof

Pure models of `rebuild_multi`, `child`, `multi_peaks`, `multi_list` and `multi_root` in
`storage/src/merkle/proof/multi.rs`, and the specs that the extracted functions compute them.
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : merkle.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- What `child` returns for a subtree at `p`: the proof's digest if no element is selected,
otherwise the rebuilt digest, which must also be the proof's if the sibling is selected. -/
noncomputable def pickN (inputs : multi.Multi E D) (p : Std.U64) (empty : Bool)
    (rebuilt : Option D) (sib : Bool) : Option D :=
  if empty then witnessN inputs p.val
  else match rebuilt with
    | none => none
    | some d =>
      if sib then
        match witnessN inputs p.val with
        | some w => if viewF law w = viewF law d then some d else none
        | none => none
      else some d

/-- `rebuild_multi` as a pure function. -/
noncomputable def rebuildMN (inputs : multi.Multi E D) (p : Std.U64) (n f lo hi : Nat) :
    Option D :=
  if h : 64 ≤ n ∨ hi ≤ lo ∨ inputs.elements.length < hi then none
  else if n = 0 then
    (if hi - lo ≠ 1 then none
      else some (leafF law p (elemF ae (inputs.elements.val[lo]'(by
        simp only [Slice.length] at h; omega)))))
  else if U64.max - f < 2 ^ (n - 1) then none
  else
    match pickN law inputs (childrenN law p n).1
        (decide (splitN inputs.locations.val lo hi (f + 2 ^ (n - 1)) ≤ lo))
        (rebuildMN inputs (childrenN law p n).1 (n - 1) f lo
          (splitN inputs.locations.val lo hi (f + 2 ^ (n - 1))))
        (decide (splitN inputs.locations.val lo hi (f + 2 ^ (n - 1)) < hi)) with
    | none => none
    | some l =>
      match pickN law inputs (childrenN law p n).2
          (decide (hi ≤ splitN inputs.locations.val lo hi (f + 2 ^ (n - 1))))
          (rebuildMN inputs (childrenN law p n).2 (n - 1) (f + 2 ^ (n - 1))
            (splitN inputs.locations.val lo hi (f + 2 ^ (n - 1))) hi)
          (decide (lo < splitN inputs.locations.val lo hi (f + 2 ^ (n - 1)))) with
      | none => none
      | some r => some (nodeF law p l r)
termination_by n
decreasing_by all_goals omega

/-- `child` as a pure function. -/
noncomputable def childMN (inputs : multi.Multi E D) (p : Std.U64) (n f lo hi : Nat)
    (sib : Bool) : Option D :=
  pickN law inputs p (decide (hi ≤ lo)) (rebuildMN law ae inputs p n f lo hi) sib

set_option maxHeartbeats 4000000 in
include law ae in
/-- `rebuild_multi` and `child` compute `rebuildMN` and `childMN`. -/
theorem multi_specs (n : Nat) :
    (∀ (p : Std.U64) (height : Std.U32) (first : Std.U64) (inputs : multi.Multi E D)
        (lo hi : Std.Usize) (scratch : bytes.bytes_mut.BytesMut), WfInputs inputs → height.val = n →
      multi.rebuild_multi H AE A nodes p height first inputs lo hi scratch ⦃ o =>
        o.1 = rebuildMN law ae inputs p n first.val lo.val hi.val ⦄) ∧
    (∀ (p : Std.U64) (height : Std.U32) (first : Std.U64) (inputs : multi.Multi E D)
        (lo hi : Std.Usize) (sib : Bool) (scratch : bytes.bytes_mut.BytesMut),
        WfInputs inputs → height.val = n →
      multi.child H AE A nodes p height first inputs lo hi sib scratch ⦃ o =>
        o.1 = childMN law ae inputs p n first.val lo.val hi.val sib ⦄) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hr : ∀ (p : Std.U64) (height : Std.U32) (first : Std.U64) (inputs : multi.Multi E D)
      (lo hi : Std.Usize) (scratch : bytes.bytes_mut.BytesMut), WfInputs inputs → height.val = n →
      multi.rebuild_multi H AE A nodes p height first inputs lo hi scratch ⦃ o =>
        o.1 = rebuildMN law ae inputs p n first.val lo.val hi.val ⦄ := by
    intro p height first inputs lo hi scratch wf hn
    subst hn
    have sL := wf.locs
    have sP := wf.pos
    have hlen := wf.len
    unfold multi.rebuild_multi
    step*
    all_goals first
      | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac; done)
      | skip
    all_goals first
      | ((try simp only [u64_max_val, u64_rmax] at *); scalar_tac; done)
      | skip
    · exact fun x => decide (x < bound)
    · rw [rebuildMN, dif_pos (by scalar_tac)]
    · rw [rebuildMN, dif_pos (by scalar_tac)]
    · rw [rebuildMN, dif_pos (by simp only [Slice.length]; scalar_tac)]
    · rw [rebuildMN, dif_neg (by simp only [Slice.length]; scalar_tac), if_pos (by simp),
        if_pos (by scalar_tac)]
    · rw [rebuildMN, dif_neg (by simp only [Slice.length]; scalar_tac), if_pos (by simp),
        if_neg (by scalar_tac)]
      rw [t1_post, s_post, t_post]
    · rw [rebuildMN, dif_neg (by simp only [Slice.length]; scalar_tac), if_neg (by scalar_tac),
        if_pos (by rw [← i1_post, ← half_post]; simp only [u64_max_val, u64_rmax] at *; scalar_tac)]
    · intro x _
      rfl
    · exact partition_part inputs.locations.val sL lo.val hi.val s.val
        (by rw [s_post]; rfl) bound
    step*
    have hlt : i1.val < height.val := by scalar_tac
    step with (ih i1.val hlt).2 left i1 first inputs lo mid (decide (mid < hi)) scratch wf rfl
    have hh : height.val - 1 = i1.val := by scalar_tac
    have hc : childrenN law p height.val = (left, right) := by rw [childrenN_eq, left_post]
    have hm : splitN inputs.locations.val lo.val hi.val (first.val + 2 ^ (height.val - 1)) =
        mid.val := by
      have hsv : s.val = (inputs.locations.val.drop lo.val).take (hi.val - lo.val) := by
        rw [s_post]; rfl
      have := takeWhile_len_splitN inputs.locations.val sL lo.val hi.val bound.val (by scalar_tac)
        (by scalar_tac) s.val hsv (fun x => decide (x < bound)) (by
          intro x; apply decide_eq_decide.mpr; constructor <;> intro h <;> scalar_tac)
      rw [← i3_post] at this
      rw [bound_post, half_post] at this
      have bd := splitN_bounds inputs.locations.val lo.val hi.val (first.val + 2 ^ i1.val)
        (by scalar_tac)
      rw [hh, mid_post]
      scalar_tac
    have hR : rebuildMN law ae inputs p height.val first.val lo.val hi.val =
        match childMN law ae inputs left i1.val first.val lo.val mid.val (decide (mid < hi)) with
        | none => none
        | some l =>
          match childMN law ae inputs right i1.val bound.val mid.val hi.val (decide (lo < mid)) with
          | none => none
          | some r => some (nodeF law p l r) := by
      rw [rebuildMN, dif_neg (by simp only [Slice.length]; scalar_tac), if_neg (by scalar_tac),
        if_neg (by rw [hh, ← half_post]; simp only [u64_max_val, u64_rmax] at *; scalar_tac)]
      simp only [hc, hm, hh, childMN]
      have e3 : first.val + 2 ^ i1.val = bound.val := by rw [bound_post, half_post]
      have hm2 : splitN inputs.locations.val lo.val hi.val bound.val = mid.val := by
        rw [← e3, ← hh]; exact hm
      rw [e3, hm2]
      rfl
    rw [hR, ← o_post]
    cases o with
    | none => simp
    | some l =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, Std.bind_ok, bind_tc_ok]
      step with (ih i1.val hlt).2 right i1 bound inputs mid hi (decide (lo < mid)) scratch1 wf rfl
      rw [← o1_post]
      cases o1 with
      | none => simp
      | some r => step*
  refine ⟨hr, ?_⟩
  intro p height first inputs lo hi sib scratch wf hn
  have sL := wf.locs
  have sP := wf.pos
  unfold multi.child
  split
  · step*
    simp only [childMN, pickN, decide_eq_true (show hi.val ≤ lo.val by scalar_tac), if_true]
    assumption
  · step with hr p height first inputs lo hi scratch wf hn
    have he : decide (hi.val ≤ lo.val) = false := by simp; scalar_tac
    simp only [childMN, pickN, he, Bool.false_eq_true, if_false, ← o_post]
    cases o with
    | none => simp
    | some d =>
      simp only
      cases sib with
      | false => simp
      | true =>
        simp only [if_true]
        step*
        all_goals try (intro e; exact ⟨viewF law e, view_eq law e⟩)
        all_goals try simp only [elemF_view law] at *
        all_goals (cases hw : witnessN inputs p.val <;> simp_all)

include law ae in
@[step] theorem rebuild_multi.spec (p : Std.U64) (height : Std.U32) (first : Std.U64)
    (inputs : multi.Multi E D) (lo hi : Std.Usize) (scratch : bytes.bytes_mut.BytesMut)
    (wf : WfInputs inputs) :
    multi.rebuild_multi H AE A nodes p height first inputs lo hi scratch ⦃ o =>
      o.1 = rebuildMN law ae inputs p height.val first.val lo.val hi.val ⦄ :=
  (multi_specs law ae height.val).1 p height first inputs lo hi scratch wf rfl

include law ae in
@[step] theorem child.spec (p : Std.U64) (height : Std.U32) (first : Std.U64)
    (inputs : multi.Multi E D) (lo hi : Std.Usize) (sib : Bool) (scratch : bytes.bytes_mut.BytesMut)
    (wf : WfInputs inputs) :
    multi.child H AE A nodes p height first inputs lo hi sib scratch ⦃ o =>
      o.1 = childMN law ae inputs p height.val first.val lo.val hi.val sib ⦄ :=
  (multi_specs law ae height.val).2 p height first inputs lo hi sib scratch wf rfl

/-- `multi_peaks` as a pure function: the digests of `peaks[k..]`, the selected elements from
`lo` on going to the peaks that hold them. -/
noncomputable def multiPeaksN (inputs : multi.Multi E D) (peaks : List element.Peak)
    (k lo : Nat) : Option (List D) :=
  if h : peaks.length ≤ k then (if lo = inputs.locations.length then some [] else none)
  else
    match childMN law ae inputs peaks[k].position peaks[k].height.val peaks[k].start.val lo
        (splitN inputs.locations.val lo inputs.locations.length
          (peaks[k].start.val + 2 ^ peaks[k].height.val))
        (decide (splitN inputs.locations.val lo inputs.locations.length
          (peaks[k].start.val + 2 ^ peaks[k].height.val) - lo ≠ inputs.locations.length)) with
    | none => none
    | some d =>
      match multiPeaksN inputs peaks (k + 1)
          (splitN inputs.locations.val lo inputs.locations.length
            (peaks[k].start.val + 2 ^ peaks[k].height.val)) with
      | none => none
      | some ds => some (d :: ds)
termination_by peaks.length - k
decreasing_by omega

omit law ae in
/-- `splitN` stays within `lo` and `hi`, on any list. -/
theorem multiPeaks_splitN_bounds (l : List Std.U64) (lo hi b : Nat) (le : lo ≤ hi) :
    lo ≤ splitN l lo hi b ∧ splitN l lo hi b ≤ hi := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [splitN]
    split_ifs with h1 h2
    · have := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) (lo + (hi - lo) / 2 + 1) hi (by omega) rfl
      omega
    · have := ih ((lo + (hi - lo) / 2) - lo) (by omega) lo (lo + (hi - lo) / 2) (by omega) rfl
      omega
    · omega

omit law ae in
/-- The head of a valid list of peaks. -/
theorem validFrom_head (peaks : List element.Peak) (k x n : Nat) (hk : k < peaks.length)
    (v : ValidFrom (peaks.drop k) x n) :
    peaks[k].start.val = x ∧ peaks[k].height.val < 64 ∧ x + 2 ^ peaks[k].height.val ≤ U64.max ∧
      ValidFrom (peaks.drop (k + 1)) (x + 2 ^ peaks[k].height.val) n := by
  rw [List.drop_eq_getElem_cons hk] at v
  simpa only [ValidFrom] using v

include law ae in
theorem multiPeaksN_nil (inputs : multi.Multi E D) (peaks : List element.Peak) (k lo : Nat)
    (h : peaks.length ≤ k) :
    multiPeaksN law ae inputs peaks k lo =
      if lo = inputs.locations.length then some [] else none := by
  rw [multiPeaksN, dif_pos h]

include law ae in
theorem multiPeaksN_succ (inputs : multi.Multi E D) (peaks : List element.Peak) (k lo : Nat)
    (hk : k < peaks.length) (peak : element.Peak) (hp : peaks[k] = peak) (hi : Nat)
    (hhi : hi = splitN inputs.locations.val lo inputs.locations.length
      (peak.start.val + 2 ^ peak.height.val))
    (b : Bool) (hb : b = true ↔ hi - lo ≠ inputs.locations.length) :
    multiPeaksN law ae inputs peaks k lo =
      match childMN law ae inputs peak.position peak.height.val peak.start.val lo hi b with
      | none => none
      | some d =>
        match multiPeaksN law ae inputs peaks (k + 1) hi with
        | none => none
        | some ds => some (d :: ds) := by
  have hb' : b = decide (hi - lo ≠ inputs.locations.length) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hb
  subst hp hhi hb'
  rw [multiPeaksN, dif_neg (by omega)]

include law ae in
/-- `multi_peaks` over valid peaks computes `multiPeaksN` and appends its digests. -/
@[step] theorem multi_peaks.spec (peaks : Slice element.Peak) (k : Std.Usize)
    (inputs : multi.Multi E D) (lo : Std.Usize) (list : alloc.vec.Vec D)
    (scratch : bytes.bytes_mut.BytesMut) (x n : Nat)
    (valid : ValidFrom (peaks.val.drop k.val) x n) (small : peaks.length ≤ 64)
    (room : list.length + (peaks.length - k.val) ≤ 64)
    (hlo : lo.val ≤ inputs.locations.length) (wf : WfInputs inputs) :
    multi.multi_peaks H AE A nodes peaks k inputs lo list scratch ⦃ r =>
      match multiPeaksN law ae inputs peaks.val k.val lo.val with
      | some ds => r.1 = true ∧ r.2.1.val = list.val ++ ds
      | none => r.1 = false ⦄ := by
  unfold multi.multi_peaks
  step*
  · exact fun x => decide (x < «end»)
  · -- no peaks left
    rw [multiPeaksN_nil law ae inputs peaks.val k.val lo.val (by scalar_tac)]
    have e : (lo = inputs.locations.len) ↔ lo.val = inputs.locations.length := by
      constructor
      · intro h; rw [h]; simp
      · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
    split_ifs with h
    · simp [e.mpr h]
    · simp [e, h]
  · -- bound
    have hk : k.val < peaks.val.length := by scalar_tac
    have hv := validFrom_head peaks.val k.val x n hk valid
    rw [peak_post]; exact hv.2.1
  · -- hmax
    have hk : k.val < peaks.val.length := by scalar_tac
    have hv := validFrom_head peaks.val k.val x n hk valid
    rw [i1_post, peak_post]; omega
  · intro x _
    rfl
  · exact partition_part inputs.locations.val wf.locs lo.val inputs.locations.length s.val
      (by rw [s_post]; rfl) «end»
  step*
  · exact x + 2 ^ peak.height.val
  · exact n
  all_goals try (have hhi : hi.val = splitN inputs.locations.val lo.val inputs.locations.length (peak.start.val + 2 ^ peak.height.val) := by rw [hi_post, partition_split inputs.locations.val wf.locs lo.val hlo s.val (by rw [s_post]; rfl) «end» i2.val i2_post, end_post, i1_post])
  · -- the peak has no digest
    have hk : k.val < peaks.val.length := by scalar_tac
    have hb : (i3 != inputs.locations.len) = true ↔ hi.val - lo.val ≠ inputs.locations.length := by
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro h h2; apply h; apply UScalar.eq_of_val_eq; scalar_tac
      · intro h h2; apply h; have := congrArg UScalar.val h2; rw [Slice.len_val] at this; omega
    have hstep := multiPeaksN_succ law ae inputs peaks.val k.val lo.val hk peak peak_post.symm
      hi.val hhi (i3 != inputs.locations.len) hb
    rw [hstep, ← o_post, ‹o = none›]
    simp
  · -- valid
    have hk : k.val < peaks.val.length := by scalar_tac
    have hv := validFrom_head peaks.val k.val x n hk valid
    rw [i4_post, peak_post]; exact hv.2.2.2
  · -- room
    have hk : k.val < peaks.val.length := by scalar_tac
    have : list1.length = list.length + 1 := by rw [vec_length, vec_length, list1_post]; simp
    scalar_tac
  · have hk : k.val < peaks.val.length := by scalar_tac
    have hb : (i3 != inputs.locations.len) = true ↔ hi.val - lo.val ≠ inputs.locations.length := by
      simp only [bne_iff_ne, ne_eq]
      constructor
      · intro h h2; apply h; apply UScalar.eq_of_val_eq; scalar_tac
      · intro h h2; apply h; have := congrArg UScalar.val h2; rw [Slice.len_val] at this; omega
    have hstep := multiPeaksN_succ law ae inputs peaks.val k.val lo.val hk peak peak_post.symm
      hi.val hhi (i3 != inputs.locations.len) hb
    rw [hstep, ← o_post, ‹o = some digest›]
    simp only
    rw [← i4_post]
    cases hm : multiPeaksN law ae inputs peaks.val i4.val hi.val with
    | none => simp only [hm] at r_post ⊢; exact r_post
    | some ds =>
      simp only [hm] at r_post ⊢
      refine ⟨r_post.1, ?_⟩
      rw [r_post.2, list1_post]
      simp
termination_by peaks.length - k.val
decreasing_by all_goals scalar_decr_tac

open Classical in
/-- `multi_list` as a pure function. -/
noncomputable def multiListN (leaves : Std.U64) (inputs : multi.Multi E D) : Option (List D) :=
  if inputs.locations.length = 0 ∨ inputs.locations.length ≠ inputs.elements.length ∨
      inputs.positions.length ≠ inputs.digests.length ∨ ¬AscFrom inputs.locations.val 0 ∨
      ¬AscFrom inputs.positions.val 0 then none
  else match peaksF law leaves with
    | none => none
    | some peaks =>
      if peaks.length ≤ 64 ∧ ValidFrom peaks.val 0 leaves.val then
        multiPeaksN law ae inputs peaks.val 0 0
      else none

theorem slice_len_zero {α : Type _} (s : Slice α) : s.len = 0#usize ↔ s.length = 0 := by
  constructor
  · intro h
    have := congrArg UScalar.val h
    rw [Slice.len_val] at this
    simpa using this
  · intro h
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, h]
    rfl

theorem slice_len_bne {α β : Type _} (s : Slice α) (t : Slice β) :
    (s.len != t.len) = true ↔ s.length ≠ t.length := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h h2
    apply h
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.len_val, h2]
  · intro h h2
    apply h
    have := congrArg UScalar.val h2
    rw [Slice.len_val, Slice.len_val] at this
    exact this

open Classical in
include law ae in
theorem multiListN_eq (leaves : Std.U64) (inputs : multi.Multi E D)
    (h0 : inputs.locations.length ≠ 0) (h1 : inputs.locations.length = inputs.elements.length)
    (h2 : inputs.positions.length = inputs.digests.length)
    (h3 : AscFrom inputs.locations.val 0) (h4 : AscFrom inputs.positions.val 0) :
    multiListN law ae leaves inputs =
      match peaksF law leaves with
      | none => none
      | some peaks =>
        if peaks.length ≤ 64 ∧ ValidFrom peaks.val 0 leaves.val then
          multiPeaksN law ae inputs peaks.val 0 0
        else none := by
  rw [multiListN, if_neg]
  rintro (h | h | h | h | h)
  · exact h0 h
  · exact h h1
  · exact h h2
  · exact h h3
  · exact h h4

open Classical in
include law ae in
theorem multiListN_eq' (leaves : Std.U64) (inputs : multi.Multi E D) {b b1 b2 : Bool}
    (hb : (b = true) = (inputs.locations.length = 0)) (hnb : ¬b = true)
    (hne1 : ¬(inputs.locations.len != inputs.elements.len) = true)
    (hne2 : ¬(inputs.positions.len != inputs.digests.len) = true)
    (hb1 : b1 = true ↔ AscFrom inputs.locations.val 0)
    (hb2 : b2 = true ↔ AscFrom inputs.positions.val 0) (hb1t : b1 = true) (hb2t : b2 = true) :
    multiListN law ae leaves inputs =
      match peaksF law leaves with
      | none => none
      | some peaks =>
        if peaks.length ≤ 64 ∧ ValidFrom peaks.val 0 leaves.val then
          multiPeaksN law ae inputs peaks.val 0 0
        else none :=
  multiListN_eq law ae leaves inputs (fun h => hnb (by rw [hb]; exact h))
    (by by_contra h; exact hne1 ((slice_len_bne _ _).mpr h))
    (by by_contra h; exact hne2 ((slice_len_bne _ _).mpr h)) (hb1.mp hb1t) (hb2.mp hb2t)

include law ae in
@[step] theorem multi_list.spec (leaves : Std.U64) (inputs : multi.Multi E D) :
    multi.multi_list H AE A nodes leaves inputs ⦃ o =>
      o.map (fun l => l.val) = multiListN law ae leaves inputs ⦄ := by
  unfold multi.multi_list
  step*
  · exact 0
  · exact leaves.val
  · -- no selected locations
    show none = _
    rw [multiListN, if_pos (Or.inl (by have h := ‹b = true›; rw [b_post] at h; exact h))]
  · -- locations and elements differ in number
    show none = _
    rw [multiListN, if_pos (Or.inr (Or.inl ((slice_len_bne _ _).mp ‹_›)))]
  · -- positions and digests differ in number
    show none = _
    rw [multiListN, if_pos (Or.inr (Or.inr (Or.inl ((slice_len_bne _ _).mp ‹_›))))]
  · -- too many peaks
    show none = _
    have ho := opt_cont _ cf _ cf_post ‹cf = _›
    have hE := multiListN_eq' law ae leaves inputs b_post ‹¬b = true› ‹_› ‹_› b1_post b2_post ‹_› ‹_›
    rw [hE, ← ‹_ = peaksF law leaves›, ho]
    simp only
    rw [if_neg]
    intro h
    have e := len_val val
    have := ‹val.len > 64#usize›
    have h64 : val.val.length ≤ 64 := h.1
    scalar_tac
  · -- valid
    simpa using b3_post.mp ‹b3 = true›
  · -- small
    simp only [Slice.length, deref_val]
    have e := len_val val
    have := ‹¬val.len > 64#usize›
    scalar_tac
  · -- room
    simp only [vec_length, Slice.length, deref_val]
    simp [alloc.vec.Vec.new]
    have e := len_val val
    have := ‹¬val.len > 64#usize›
    scalar_tac
  · -- the inputs are well formed
    refine ⟨sorted_of_asc _ (b1_post.mp ‹b1 = true›), sorted_of_asc _ (b2_post.mp ‹b2 = true›), ?_⟩
    by_contra h
    exact ‹¬(inputs.locations.len != inputs.elements.len) = true› ((slice_len_bne _ _).mpr h)
  · -- the list
    have ho := opt_cont _ cf _ cf_post ‹cf = _›
    have h64 : val.val.length ≤ 64 := by
      have e := len_val val
      have := ‹¬val.len > 64#usize›
      scalar_tac
    have hv : ValidFrom val.val 0 leaves.val := by
      simpa [deref_val] using b3_post.mp ‹b3 = true›
    have hE := multiListN_eq' law ae leaves inputs b_post ‹¬b = true› ‹_› ‹_› b1_post b2_post ‹_› ‹_›
    rw [hE, ← ‹_ = peaksF law leaves›, ho]
    simp only
    rw [if_pos (show val.val.length ≤ 64 ∧ ValidFrom val.val 0 leaves.val from ⟨h64, hv⟩)]
    simp only [deref_val] at b4_post
    cases hm : multiPeaksN law ae inputs val.val 0 0 with
    | none =>
      simp only [hm] at b4_post
      simp [b4_post]
    | some ds =>
      simp only [hm] at b4_post
      simp [b4_post.1, b4_post.2, alloc.vec.Vec.new]
  · -- peaks are not valid
    show none = _
    have ho := opt_cont _ cf _ cf_post ‹cf = _›
    have hE := multiListN_eq' law ae leaves inputs b_post ‹¬b = true› ‹_› ‹_› b1_post b2_post ‹_› ‹_›
    rw [hE, ← ‹_ = peaksF law leaves›, ho]
    simp only
    rw [if_neg]
    intro h
    apply ‹¬b3 = true›
    apply b3_post.mpr
    simpa [deref_val] using h.2
  · -- no peaks
    have ho := opt_break _ cf _ cf_post ‹cf = _›
    have hE := multiListN_eq' law ae leaves inputs b_post ‹¬b = true› ‹_› ‹_› b1_post b2_post ‹_› ‹_›
    rw [hE, ← ‹_ = peaksF law leaves›, ho, o_post]
    rfl
  · -- positions are not ascending
    show none = _
    rw [multiListN, if_pos (Or.inr (Or.inr (Or.inr (Or.inr
      (fun h => ‹¬b2 = true› (b2_post.mpr h))))))]
  · -- locations are not ascending
    show none = _
    rw [multiListN, if_pos (Or.inr (Or.inr (Or.inr (Or.inl
      (fun h => ‹¬b1 = true› (b1_post.mpr h))))))]

include law ae in
@[step] theorem multi_root.spec (leaves : Std.U64) (inactive : Std.Usize)
    (inputs : multi.Multi E D) :
    multi.multi_root H AE A nodes leaves inactive inputs ⦃ o =>
      o = (multiListN law ae leaves inputs).bind (fun l =>
        (foldPeaksN law l inactive.val).map (commitF law leaves inactive)) ⦄ := by
  unfold multi.multi_root
  step*
  all_goals first
    | (have h1 := opt_cont _ cf _ cf_post ‹_›
       have h2 := opt_cont _ cf1 _ cf1_post ‹_›
       rw [← ‹Option.map _ _ = multiListN law ae leaves inputs›, h1]
       simp only [Option.map_some, Option.bind_some]
       rw [deref_val] at o1_post
       rw [← o1_post, h2, t_post]
       rfl)
    | (have h1 := opt_cont _ cf _ cf_post ‹_›
       have h2 := opt_break _ cf1 _ cf1_post ‹_›
       rw [o_post, ← ‹Option.map _ _ = multiListN law ae leaves inputs›, h1]
       simp only [Option.map_some, Option.bind_some]
       rw [deref_val] at o1_post
       rw [← o1_post, h2]
       rfl)
    | (have h1 := opt_break _ cf _ cf_post ‹_›
       rw [o_post, ← ‹Option.map _ _ = multiListN law ae leaves inputs›, h1]
       rfl)

end commonware_storage.merkle.formal

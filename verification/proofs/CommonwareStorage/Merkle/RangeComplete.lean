module

public import CommonwareStorage.Merkle.RangeProver
public import CommonwareStorage.Merkle.RangeHonest

/-! # `range_completeness` returns `true`

Proves `range_completeness` of `storage/src/merkle/formal/claims.rs`: production's prover
(`RangePlan::new` and `RangePlan::build`, `RangeProver.lean`) lays out the honest proof
(`HonestProof.lean`) from the honest nodes that `range_root` collects over every location, and
production's public `Proof::verify_range_inclusion` and `verify_element_inclusion`, which call
`range_root` on it, accept it with the honest root (`RangeHonest.lean`).
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.range_complete
open commonware_storage.merkle.proof
open commonware_storage.merkle.formal
open claims.terms environment.model

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

variable {F H D E PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {HI : merkle.hasher.Hasher H F D PT NT PHT}

set_option maxHeartbeats 4000000 in
/-- `verify_range_inclusion` accepts a nonempty range within the proof's leaves, at a valid leaf
count, when `range_root` gives a root that `eq` matches with `root`. -/
theorem verify_true {AE : core.convert.AsRef E (Slice Std.U8)} {T4 II : Type _}
    (IInst : core.iter.traits.collect.IntoIterator T4 E II)
    (EInst : core.iter.traits.exact_size.ExactSizeIterator II E)
    (proof : merkle.proof.Proof F D) (hasher : H) (start : merkle.location.Location F)
    (elements : T4) (root r : D) (els : Slice E) (it : II)
    (t : core.iter.adapters.take.Take II) (items : alloc.vec.Vec E)
    (hit : IInst.into_iter elements = ok it) (hlen : EInst.len it = ok els.len)
    (hne : els.length ≠ 0)
    (htake : EInst.iteratorInst.take it (core.num.Usize.saturating_add els.len 1#usize) = ok t)
    (hcoll : core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorTake EInst.iteratorInst)
      (core.iter.traits.collect.FromIteratorVec E) t = ok items)
    (hitems : items.deref = els)
    (m : merkle.location.Location F) (hm : FI.MAX_LEAVES = ok m)
    (hle : proof.leaves.1.val ≤ m.1.val)
    (hin : start.1.val + els.length ≤ proof.leaves.1.val)
    (nodes : alloc.vec.Vec (Std.U64 × D))
    (hr : merkle.proof.range.range_root (NI FI HI) (merkle.proof.LeafBytes.Blanket AE)
      { hasher, family := () } proof.leaves.1
      proof.inactive_peaks start.1 (UScalar.cast .U64 els.len) els proof.digests.deref false
      (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok r, nodes))
    (heq : HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
      root r = ok true) :
    merkle.proof.Proof.verify_range_inclusion FI HI.commonware_cryptographyDigestInst HI AE IInst
      EInst proof hasher start elements root = ok true := by
  obtain ⟨⟨n, _⟩, ip, ds⟩ := proof
  obtain ⟨s, _⟩ := start
  obtain ⟨mv, _⟩ := m
  have hne' : ¬els.len = 0#usize := fun h => hne (by
    have := congrArg UScalar.val h; simpa using this)
  simp only at hle hin hr
  unfold merkle.proof.Proof.verify_range_inclusion merkle.proof.Proof.verify_range_inclusion_leaves
    merkle.proof.Proof.reconstruct_root_inner
  simp only [hit, hlen, hne', ite_false, Std.bind_ok, merkle.location.Location.is_valid_index,
    merkle.location.Location.checked_add, merkle.location.Location.as_u64, hm,
    merkle.location.Location.new, merkle.proof.FamilyNodes.new, lift]
  have hlv : (UScalar.cast .U64 els.len).val = els.length := cast_len_u64 els
  have hsm : s < mv := by scalar_tac
  have hc := U64.checked_add_bv_spec s (UScalar.cast .U64 els.len)
  cases hco : U64.checked_add s (UScalar.cast .U64 els.len) with
  | none =>
    rw [hco] at hc
    simp only at hc
    have := n.hBounds
    scalar_tac
  | some v =>
    rw [hco] at hc
    obtain ⟨-, hv, -⟩ := hc
    have hvm : v ≤ mv := by scalar_tac
    have hvn : ¬ n < v := by scalar_tac
    simp only [hsm, decide_true, ite_true, hvm, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, surface.location_gt_pair, hvn,
      decide_false, Bool.false_eq_true, ite_false, htake, hcoll, hitems,
      merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref, hco]
    have hsm' : s.val < mv.val := by scalar_tac
    have hvm' : v.val ≤ mv.val := by scalar_tac
    have hvn' : ¬ v.val > n.val := by scalar_tac
    simp [hsm, hco, hvm, hvn, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      surface.location_gt_pair, hr, core.result.Result.map_err, heq, hsm', hvm', hvn']

/-- A location that `Position::try_from` converts is at most the family's `MAX_LEAVES`. -/
theorem try_from_le (l : merkle.location.Location F) (size : merkle.position.Position F)
    (m : merkle.location.Location F) (hm : FI.MAX_LEAVES = ok m)
    (h : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from FI l =
      ok (.Ok size)) : l.1.val ≤ m.1.val := by
  unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
    merkle.location.Location.is_valid at h
  obtain ⟨i, u⟩ := l
  simp only [hm, surface.location_as_u64_eq, Std.bind_ok] at h
  by_contra hc
  have : ¬ i.val ≤ m.1.val := by simpa using hc
  simp [this] at h

/-- `honest_node` reads the digest at a position as a multi-proof's `witness` does. -/
theorem honest_node_eq (C : core.marker.Copy D) (ps : Slice Std.U64) (ds : Slice D) (p : Std.U64)
    (hs : Sorted ps.val) :
    environment.model.honest_node C ps ds p =
      ok (witnessN ({ locations := ps, elements := ps, positions := ps, digests := ds } :
        multi.Multi Std.U64 D) p.val) := by
  unfold environment.model.honest_node witnessN
  obtain ⟨r, hr, hp⟩ := spec_exists (bsearch.spec ps hs p)
  rw [hr]
  simp only [Std.bind_ok]
  rcases r with i | i
  · simp only [core.result.Result.ok, Std.bind_ok, bind_tc_ok] at hp ⊢
    simp only [hp]
    split
    · rename_i hlt
      have h2 : ¬ i ≥ ds.len := by scalar_tac
      simp [h2]
      apply LawfulCheck.ok_of_spec
      step*
    · rename_i hlt
      have h2 : i ≥ ds.len := by scalar_tac
      simp [h2]
      scalar_tac
  · simp only [core.result.Result.ok, Std.bind_ok, bind_tc_ok] at hp ⊢
    simp only [hp]

/-- The nodes of a peak are among the nodes of the peaks. -/
theorem entries_mem {N : Type _} {H' : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
    {nodes : N} (law : Lawful H' A nodes) (el : Nat → Slice Std.U8) :
    ∀ (ps : List element.Peak), ∀ pk ∈ ps, ∀ x ∈ entriesN law el pk.position pk.height.val pk.start.val,
      x ∈ peakEntriesN law el ps := by
  intro ps
  induction ps with
  | nil => intro pk h; simp at h
  | cons q ps ih =>
    intro pk hpk x hx
    simp only [peakEntriesN, List.mem_append]
    rcases List.mem_cons.mp hpk with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih pk h x hx)

/-- A `u64` at most a slice's length casts to the same `usize`. -/
theorem cast_usize_le {α : Type _} (s : Slice α) (x : Std.U64) (le : x.val ≤ s.length) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := s.property
  simp only [Usize.max_def] at this
  have : 0 < 2 ^ Usize.numBits := Nat.two_pow_pos _
  have : UScalarTy.Usize.numBits = Usize.numBits := by simp [Usize.numBits_def]
  simp only [this]
  simp at le
  omega

theorem one_le_sat : 1 ≤ (core.num.Usize.saturating_add 1#usize 1#usize).val := by
  rw [core.num.Usize.saturating_add_val_spec, Nat.le_min]; constructor <;> scalar_tac

/-- A fold of a peak list folds at most as many entries as it has. -/
theorem foldPeaksN_le {N : Type _} {H' : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
    {nodes : N} (law : Lawful H' A nodes) (l : List D) (t : Nat) (d : D)
    (h : foldPeaksN law l t = some d) : t ≤ l.length := by
  unfold foldPeaksN at h
  by_cases hl : l = []
  · simp [hl] at h
  rw [dif_neg hl] at h
  simp only at h
  by_cases ht : t = 0
  · omega
  · rw [if_neg ht] at h
    by_contra hc
    rw [if_pos (by omega)] at h
    simp at h

set_option maxHeartbeats 8000000 in
theorem range_completeness_true {AE : core.convert.AsRef E (Slice Std.U8)}
    (ret : surface.Returns FI HI) (ae : ∀ e, ∃ s, AE.as_ref e = ok s) (hasher : H)
    (input : claims.inputs.RangeCompleteness E) :
    claims.range_completeness FI HI AE hasher input ⦃ r => r = true ⦄ := by
  have law := surface.lawful ret hasher
  obtain ⟨inactive, elementsV, start, count⟩ := input
  unfold claims.range_completeness
  dsimp only
  generalize alloc.vec.Vec.deref elementsV = elements
  step*
  subst fn_post
  have hleaves : leaves.val = elements.length := by rw [leaves_post]; exact cast_len_u64 elements
  have hmax : elements.length ≤ Std.Usize.max / 4 := by scalar_tac
  have hpos : 0 < leaves.val := by scalar_tac
  have hsl : start.val < leaves.val := by scalar_tac
  step with range_root_full law (leafBytes_blanket ae) leaves inactive elements s
    (alloc.vec.Vec.new (Std.U64 × D)) hleaves hpos (by simp [s_post])
    (by simp [alloc.vec.Vec.new]; scalar_tac) as ⟨ r, honest_nodes, hr ⟩
  cases r with
  | Err e => rcases hr with rfl | rfl <;> simp
  | Ok honest =>
    simp only at hr ⊢
    obtain ⟨peaks, hpk, hsmall, hvalid, hroot, hcol⟩ := hr
    step*
    obtain ⟨lv, ⟨⟩⟩ := l
    obtain ⟨l1v, ⟨⟩⟩ := l1
    obtain ⟨l2v, ⟨⟩⟩ := l2
    simp only at leaves_post start_post end_post
    subst lv l1v l2v
    have hb1 : HI.commonware_cryptographyDigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq
        honest honest = ok true := by
      rw [b1_post]; congr 1
    obtain ⟨op, hop, hope⟩ := spec_exists (_root_.commonware_storage.merkle.formal.peaks.spec law leaves)
    rw [hpk] at hope
    subst hope
    have hse : start.val < «end».val := by scalar_tac
    have hev : «end».val ≤ leaves.val := by scalar_tac
    step with prover.range_plan_new.spec law ret leaves start «end» peaks hop hvalid hsmall hse hev
      (by scalar_tac) as ⟨r1, plan, hplan, hpl, hpr, hpb, hpo, hpa, hps⟩
    subst hplan
    simp only
    -- The honest nodes, sorted, are read back by position.
    have hlenS : sorted_positions.val.length = sorted_digests.val.length := sorted_positions_post
    have hasc : AscFrom sorted_positions.deref.val 0 :=
      not_not.mp fun h => ‹¬b = true› (b_post.mpr h)
    have hlists : Lists (⟨sorted_positions.deref, sorted_positions.deref, sorted_positions.deref,
        sorted_digests.deref⟩ : multi.Multi Std.U64 D)
        (sorted_positions.val.zip sorted_digests.val) :=
      ⟨by rw [List.map_fst_zip (le_of_eq hlenS), deref_val],
        by rw [List.map_snd_zip (le_of_eq hlenS.symm), deref_val], hasc⟩
    have hsrt : Sorted sorted_positions.deref.val := sorted_of_asc _ hasc
    have hent : ∀ e ∈ peakEntriesN law (elemOf (leafBytes_blanket ae) elements.val) peaks.val,
        e ∈ sorted_positions.val.zip sorted_digests.val := by
      intro e he
      apply sorted_positions_post2
      simp only [List.drop_zero, deref_val, hcol]
      exact List.mem_append_right _ (peakEntriesN_below law _ _ e he)
    have hcall : ∀ (p : Std.U64) (d : D), (p, d) ∈ peakEntriesN law (elemOf (leafBytes_blanket ae) elements.val) peaks.val →
        (claims.range_completeness.closure.Insts.CoreOpsFunctionFnTuplePositionOption FI HI AE).call
          (sorted_positions, sorted_digests) (p, ()) = ok (some d) := by
      intro p d hm
      simp only [claims.range_completeness.closure.Insts.CoreOpsFunctionFnTuplePositionOption,
        claims.range_completeness.closure.Insts.CoreOpsFunctionFnTuplePositionOption.call,
        surface.position_deref.spec, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref,
        Std.bind_ok, honest_node_eq _ _ _ _ hsrt]
      simp
      rw [honest_node_eq _ _ _ _ hsrt, witnessN_entry _ _ hlists p d (hent _ hm)]
    have hI : inactive.val ≤ peaks.length := by
      simp only [honestRootN, Option.map_eq_some_iff] at hroot
      obtain ⟨f, hf, -⟩ := hroot
      have := foldPeaksN_le law _ _ _ hf
      simpa [alloc.vec.Vec.length] using this
    step with prover.range_plan_build.spec law ret _ _ (elemOf (leafBytes_blanket ae) elements.val) leaves start «end»
      peaks hvalid hsmall (by scalar_tac) plan inactive hI hpb hpo hpa hps
      (fun pk hpk => hcall _ _ (entries_mem law _ peaks.val pk hpk _
        (by simpa [peakDigestN] using entriesN_mem_root law _ pk.position pk.height.val pk.start.val)))
      (fun pk hpk q hq => hcall _ _ (entries_mem law _ peaks.val pk (List.mem_filter.mp hpk).1 _
        (prover.sibsN_entries law _ _ _ _ _ _ q hq)))
      as ⟨r2, proof, hproof, hpleaves, hpin, hpd⟩
    subst hproof
    simp only
    have hel : «end».val ≤ elements.length := by scalar_tac
    have hi4 : (UScalar.cast .Usize start).val = start.val := by
      have := cast_usize_val elements start (by scalar_tac); exact this
    have hi5 : (UScalar.cast .Usize «end»).val = «end».val := cast_usize_le elements «end» hel
    step*
    -- The proven range of elements.
    have hcount : «end».val = start.val + count.val := end_post
    have hrv : range.val = (elements.val.drop start.val).take count.val := by
      rw [range_post, i4_post, i5_post, hi4, hi5, hcount]
      simp [List.slice]
    have hrlen : range.length = count.val := by
      simp only [Slice.length, hrv, List.length_take, List.length_drop]; scalar_tac
    have hrelem : ∀ i (h : i < range.val.length),
        elemF (leafBytes_blanket ae) range.val[i] = elemOf (leafBytes_blanket ae) elements.val (start.val + i) := by
      intro i h
      have hi : start.val + i < elements.val.length := by
        simp only [Slice.length] at hrlen; simp only [hrv, List.length_take, List.length_drop] at h; scalar_tac
      simp only [hrv, List.getElem_take, List.getElem_drop]
      simp [elemOf, hi]
    -- The family's bound on leaf counts.
    obtain ⟨m, hm⟩ := ret.max_leaves
    obtain ⟨size, it, htf, -, -⟩ := prover.peaks_some_run (hasher := hasher) ret leaves peaks hop
    have hlm : leaves.val ≤ m.1.val := try_from_le (leaves, ()) size m hm htf
    -- `range_root` rebuilds the honest root from the proof.
    have hpd' : proof.digests.deref.val = proofDigests law (elemOf (leafBytes_blanket ae) elements.val) start.val
        (start.val + (UScalar.cast .U64 range.len).val) inactive.val peaks.val := by
      rw [deref_val, hpd, cast_len_u64, hrlen, hcount]
    obtain ⟨x, hx, hxp⟩ := spec_exists (range_root_honest law (leafBytes_blanket ae) leaves inactive start
      (UScalar.cast .U64 range.len) range proof.digests.deref (elemOf (leafBytes_blanket ae) elements.val) peaks hpk hsmall hvalid
      (by rw [cast_len_u64]; scalar_tac) (by rw [cast_len_u64]; scalar_tac) hI
      (by rw [cast_len_u64]) hrelem hpd' honest hroot)
    obtain ⟨xr, xn⟩ := x
    simp only at hxp
    subst hxp
    have hleaves' : proof.leaves.1 = leaves := by rw [hpleaves, hpl]
    obtain ⟨items, hitems, hitv⟩ := spec_exists
      (core.iter.traits.iterator.Iterator.collect.default.take_slice_iter.spec (T := E)
        ⟨{ slice := range, i := 0 }, core.num.Usize.saturating_add range.len 1#usize⟩)
    have hsat : range.length ≤ (core.num.Usize.saturating_add range.len 1#usize).val := by
      rw [core.num.Usize.saturating_add_val_spec, Nat.le_min]
      constructor <;> scalar_tac
    have hd : items.deref = range := by
      apply Slice.ext
      rw [deref_val, hitv, List.drop_zero]
      exact List.take_of_length_le hsat
    have hv := verify_true (FI := FI) (HI := HI) (AE := Shared0T.Insts.CoreConvertAsRef AE)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter E)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT E)
      proof hasher (start, ()) range honest honest range ⟨range, 0⟩
      ⟨⟨range, 0⟩, core.num.Usize.saturating_add range.len 1#usize⟩ items rfl
      (by simp [core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT,
        core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len])
      (by rw [hrlen]; scalar_tac) rfl hitems hd m hm (by rw [hleaves']; exact hlm)
      (by rw [hleaves']; simp only; scalar_tac) xn
      (by rw [hleaves', hpin]; simpa [Shared0T.Insts.CoreConvertAsRef_eq] using hx)
      (by simpa using hb1)
    rw [hv]
    simp only [Std.bind_ok, ite_true]
    by_cases hc1 : count = 1#u64
    · simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ite_false]
      have hs1 : start.val < elements.length := by scalar_tac
      have h_as_ref : ∀ e, AE.as_ref e ⦃ s => s = elemF (leafBytes_blanket ae) e ⦄ := fun e => by
        rw [Classical.choose_spec (ae e), elemF_blanket ae]; simp
      step*
      unfold merkle.proof.Proof.verify_element_inclusion
      -- The element as a one-element range.
      have ae' : ∀ x, ∃ y, (Shared0T.Insts.CoreConvertAsRef
          (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref x = ok y := fun x => ⟨x, rfl⟩
      have hE : ∀ x, elemF (leafBytes_blanket ae') x = x := fun x => by
        rw [elemF_blanket ae']
        have h1 : (Shared0T.Insts.CoreConvertAsRef
            (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref x = ok x := rfl
        have h2 := Classical.choose_spec (ae' x)
        exact Eq.mp ok.injEq (h2.symm.trans h1)
      obtain ⟨items1, hitems1, hitv1⟩ := spec_exists
        (core.iter.traits.iterator.Iterator.collect.default.take_array_into_iter.spec
          (T := Slice Std.U8) (N := 1#usize)
          ⟨⟨Array.make 1#usize [s3], 0⟩, core.num.Usize.saturating_add 1#usize 1#usize⟩)
      have hsat1 := one_le_sat
      have hiv : items1.deref.val = [s3] := by
        rw [deref_val, hitv1]
        simp only [List.drop_zero]
        exact List.take_of_length_le (by simp only [Array.make]; simpa using hsat1)
      have hil1 : items1.deref.length = 1 := by
        simp only [Slice.length, hiv, List.length_singleton]
      have hil : items1.deref.len = 1#usize := by
        apply UScalar.eq_of_val_eq; rw [Slice.len_val, hil1]; rfl
      have hcnt : (UScalar.cast .U64 items1.deref.len).val = 1 := by
        rw [cast_len_u64, hil1]
      have hpd1 : proof.digests.deref.val = proofDigests law (elemOf (leafBytes_blanket ae) elements.val) start.val
          (start.val + (UScalar.cast .U64 items1.deref.len).val) inactive.val peaks.val := by
        rw [deref_val, hpd, hcnt, hcount, hc1]; rfl
      obtain ⟨y, hy, hyp⟩ := spec_exists (range_root_honest law (leafBytes_blanket ae') leaves inactive start
        (UScalar.cast .U64 items1.deref.len) items1.deref proof.digests.deref (elemOf (leafBytes_blanket ae) elements.val) peaks hpk
        hsmall hvalid (by rw [hcnt]; omega) (by rw [hcnt]; omega) hI
        (by rw [hcnt]; exact hil1)
        (by
          intro i h
          simp only [hiv, List.length_singleton] at h
          obtain rfl : i = 0 := by omega
          simp only [hiv, List.getElem_singleton, hE, Nat.add_zero]
          rw [s3_post]
          simp [elemOf, hs1, t_post, i6_post, cast_usize_val elements start hs1])
        hpd1 honest hroot)
      obtain ⟨yr, yn⟩ := y
      simp only at hyp
      subst hyp
      have hv1 := verify_true (FI := FI) (HI := HI)
        (AE := Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8))
        (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (Slice Std.U8) 1#usize)
        (core.array.iter.IntoIter.Insts.CoreIterTraitsExact_sizeExactSizeIterator (Slice Std.U8) 1#usize)
        proof hasher (start, ()) (Array.make 1#usize [s3]) honest honest items1.deref
        ⟨Array.make 1#usize [s3], 0⟩
        ⟨⟨Array.make 1#usize [s3], 0⟩, core.num.Usize.saturating_add 1#usize 1#usize⟩ items1 rfl
        (by rw [hil]; rfl)
        (by simp [Slice.length, hiv])
        (by rw [hil]; rfl) hitems1 rfl m hm (by rw [hleaves']; exact hlm)
        (by rw [hleaves']; simp only [Slice.length, hiv, List.length_singleton]; omega) yn
        (by rw [hleaves', hpin]; exact hy)
        (by simpa using hb1)
      rw [hv1]
      simp
    · simp [hc1]

end commonware_storage.merkle.formal.range_complete

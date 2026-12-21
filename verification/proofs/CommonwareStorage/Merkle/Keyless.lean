module

public import CommonwareStorage.Merkle.Single
public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.Frame

/-! # What a proof of a keyless operation binds

Proofs of `value_binding` and `commit_binding` in `storage/src/qmdb/formal/claims.rs`: once
production's public range verifier accepts both single-operation proofs, the roots it rebuilt are
those of `range_root` (`Surface.lean`), which `root_digest` gives too (`Single.lean`), so root
binding (`extract_root` in `Pair.lean`) and the injectivity of the encoding (`Frame.lean`)
apply. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.qmdb.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.qmdb.operation
open claims.terms environment.harness

open commonware_storage.merkle.formal commonware_storage.merkle.formal.environment.extract

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location

variable {F H D PT NT PHT : Type _} {FI : merkle.Family F PT NT PHT}
  {CHI : commonware_cryptography.Hasher H D}

/-- The functions of `Family` and cryptographic `Hasher` that `ProofExt::verify` and `extract_root`
call return: hypotheses that `claim%` grants. -/

structure CryptoReturns (FI : merkle.Family F PT NT PHT)
    (CHI : commonware_cryptography.Hasher H D) : Prop where
  max_leaves : ∃ v, FI.MAX_LEAVES = ok v
  domain : ∃ v, FI.DOMAIN = ok v
  next : ∀ it, ∃ v, FI.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst.next it = ok v
  location_to_position : ∀ l, ∃ v, FI.location_to_position l = ok v
  peaks : ∀ p, ∃ v, FI.peaks p = ok v
  children : ∀ p h, ∃ v, FI.children p h = ok v
  hash : ∀ parts, ∃ d, CHI.hash parts = ok d
  eq : ∀ a b, ∃ v, CHI.DigestInst.commonware_utilssequenceArrayInst.SpanInst.corecmpOrdInst.eqInst.partialEqInst.eq a b = ok v
  as_ref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreconvertAsRefSelfSliceU8Inst.as_ref d = ok s
  deref : ∀ d, ∃ s, CHI.DigestInst.commonware_utilssequenceArrayInst.coreopsderefDerefSelfSliceU8Inst.deref d = ok s

/-- `Standard<H>`'s `merkle::hasher::Hasher` implementation returns whenever `FI` and `CHI` do. -/
theorem standard_returns (ret : CryptoReturns FI CHI) (ext : Externals) :
    surface.Returns FI (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext) where
  max_leaves := ret.max_leaves
  next := ret.next
  location_to_position := ret.location_to_position
  peaks := ret.peaks
  children := ret.children
  root_bagging h := ⟨h.bagging, by
    simp [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher,
      merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.root_bagging,
      merkle.hasher.Standard.root_bagging]⟩
  node_digest h p a b := by
    obtain ⟨p, _⟩ := p
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    simp only [hsa, hsb, Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  leaf_digest h p e := by
    obtain ⟨p, _⟩ := p
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
      merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref
    simp only [Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  fold h a b := by
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.hash
    obtain ⟨sa, hsa⟩ := ret.deref a
    obtain ⟨sb, hsb⟩ := ret.deref b
    simp only [hsa, hsb, Std.bind_ok, lift]
    simpa [Std.bind_ok] using ret.hash _
  root_from_folded_peaks h l i f := by
    obtain ⟨l, _⟩ := l
    dsimp only [merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher]
    unfold merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.hash
      merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher.root_bagging
      merkle.hasher.Standard.hash merkle.hasher.Standard.root_bagging
      merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref
    obtain ⟨dom, hdom⟩ := ret.domain
    obtain ⟨sf, hsf⟩ := ret.deref f
    simp only [hdom, hsf, Std.bind_ok, lift]
    cases h.bagging <;> simp only [merkle.Bagging.domain, Std.bind_ok] <;>
      by_cases hi : i = 0#usize <;> simp only [hi, ↓reduceIte, Std.bind_ok] <;>
      simpa [Std.bind_ok] using ret.hash _
  eq := ret.eq
  as_ref := ret.as_ref

abbrev BytesAsRef := bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8

theorem bytes_as_ref : ∀ b, ∃ s, (BytesAsRef).as_ref b = ok s :=
  fun b => ⟨b.data.deref, rfl⟩

theorem elemF_bytes (b : bytes.bytes.Bytes) : elemF bytes_as_ref b = b.data.deref := by
  have h1 : (BytesAsRef).as_ref b = ok b.data.deref := rfl
  have h2 := elem.spec bytes_as_ref b
  rw [h1, Std.WP.spec_ok] at h2
  exact h2.symm

/-- Collecting `Take (Map (Iter [op'] 0) encode) 2` yields `[b]` when `encode op' = ok b`. -/
private theorem collect_take_map_one {O : Type}
    (EI : commonware_codec.codec.Encode O) (ops : Slice O) (op' : O)
    (b : bytes.bytes.Bytes) (hone : ops.val = [op']) (henc : EI.encode op' = ok b) :
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorTake
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter O)
          (P.Insts.CoreOpsFunctionFnMutTupleShared0SelfBytes EI)))
      (core.iter.traits.collect.FromIteratorVec bytes.bytes.Bytes)
      ⟨⟨{ slice := ops, i := 0 }, EI.encode⟩, 2#usize⟩
      ⦃ v => v.val = [b] ⦄ := by
  have h1 := core.iter.traits.iterator.Iterator.Yields.sliceIter (T := O) { slice := ops, i := 0 }
  rw [List.drop_zero, hone] at h1
  have h2 := h1.map (fInst := P.Insts.CoreOpsFunctionFnMutTupleShared0SelfBytes EI)
    EI.encode (fun _ => b)
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      simp [P.Insts.CoreOpsFunctionFnMutTupleShared0SelfBytes.call_mut, henc])
  simp only [List.map_cons, List.map_nil] at h2
  have h3 := h2.take 2#usize
  simpa using h3.collect (by scalar_tac)

/-- Production's public `ProofExt::verify` accepts a proof of a single keyless operation `op'`
(encoding to `b`) only if `range_root` on `[b]` returns `r` with `start < leaves` and
`Accepts` for `b.data.deref`. -/
theorem verify_ext_one.spec (ret : CryptoReturns FI CHI) (ext : Externals)
    (proof : merkle.proof.Proof F D) (start : merkle.location.Location F)
    (ops : Slice (qmdb.keyless.operation.Operation F Raw))
    (op' : qmdb.keyless.operation.Operation F Raw) (b : bytes.bytes.Bytes)
    (hone : ops.val = [op']) (henc : (opVarEncodeInst FI).encode op' = ok b)
    (root : D) (room : proof.digests.deref.length < Usize.max) :
    merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify FI CHI.DigestInst CHI
      (opVarEncodeInst FI)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT _)
      ext proof start ops root ⦃ acc => acc = true → ∃ r,
        merkle.proof.range.range_root
          (FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes FI
            (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext))
          bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8
          ({ hasher := ⟨(), merkle.Bagging.BackwardFold⟩, family := () } :
            merkle.proof.FamilyNodes F (merkle.hasher.Standard H))
          proof.leaves.1 proof.inactive_peaks start.1 1#u64
          (Slice.from [b] (by simp; scalar_tac)) proof.digests.deref false
          (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        start.1.val < proof.leaves.1.val ∧
        Accepts (surface.lawful (standard_returns ret ext) ⟨(), merkle.Bagging.BackwardFold⟩)
          proof.leaves.1 proof.inactive_peaks start.1 b.data.deref proof.digests.deref r ⦄ := by
  generalize opVarEncodeInst FI = EI at henc ⊢
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext
  let sret := standard_returns ret ext
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨⟨n, _⟩, ip, ds⟩ := proof
  obtain ⟨s, _⟩ := start
  obtain ⟨⟨m, _⟩, hm⟩ := ret.max_leaves
  unfold merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify
    qmdb.hasher merkle.hasher.Standard.new qmdb.verify.encode_ops
    merkle.proof.Proof.verify_range_inclusion merkle.proof.Proof.reconstruct_root
    merkle.proof.Proof.reconstruct_root_inner
  simp only [qmdb.ROOT_BAGGING,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.iterator.Iterator.map.default,
    core.iter.traits.collect.IntoIterator.Blanket,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator,
    core.iter.adapters.map.Map.Insts.CoreIterTraitsExact_sizeExactSizeIterator.len,
    core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT,
    core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len,
    merkle.location.Location.is_valid_index, merkle.location.Location.checked_add,
    merkle.location.Location.as_u64, merkle.location.Location.new, merkle.proof.FamilyNodes.new,
    merkle.location.Location, hm, Std.bind_ok, lift]
  simp
  have hlen_ops : ops.val.length = 1 := by simp [hone]
  have hlen_u : ∀ h, Usize.ofNatCore ops.val.length h = 1#usize := fun _ => by
    apply UScalar.eq_of_val_eq; simp [hlen_ops]
  simp only [hlen_u, show ¬(1#usize = 0#usize) by decide, ite_false]
  by_cases hv : s.val < m.val
  · simp only [hv, ite_true]
    cases hc : s.checked_add (UScalar.cast UScalarTy.U64 1#usize) with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some v =>
      by_cases hvm : v.val ≤ m.val
      · simp only [hvm, ite_true, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_ok, core.cmp.PartialOrd.gt.trait_default, core.cmp.PartialOrd.gt.default,
          merkle.location.Location.Insts.CoreCmpPartialOrdLocation,
          merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
          merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.gt_body]
        by_cases hgt : n.val < v.val
        · simp [hgt, compare_gt_iff_gt]
        · simp [hgt, compare_gt_iff_gt, merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref]
          have hsat : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
            apply UScalar.eq_of_val_eq
            rw [core.num.Usize.saturating_add_val_spec]
            scalar_tac
          rw [hsat]
          obtain ⟨items, hitems, hitv⟩ := spec_exists
            (collect_take_map_one EI ops op' b hone henc)
          simp only [core.iter.traits.iterator.Iterator.take.default, Std.bind_ok, hitems]
          have hitems_eq : items.deref = Slice.from [b] (by simp; scalar_tac) := by
            apply Slice.ext; simp [deref_val, Slice.from_val, hitv]
          have hitems_len : items.deref.length = 1 := by simp [Slice.length, deref_val, hitv]
          have h1u : UScalar.cast UScalarTy.U64 1#usize = 1#u64 := by
            apply UScalar.eq_of_val_eq; simp
          have h1len : 1#u64 = UScalar.cast UScalarTy.U64 items.deref.len := by
            apply UScalar.eq_of_val_eq
            have : items.deref.len.val = 1 := by simpa [Slice.length] using hitems_len
            simp [this]
          obtain ⟨x, hx, hxp⟩ := spec_exists
            (range_root_listed law bytes_as_ref n ip s
              (UScalar.cast .U64 1#usize) items.deref ds.deref)
          rw [hx]; simp only [Std.bind_ok]
          obtain ⟨xr, xu⟩ := x
          obtain ⟨hxu, -⟩ := hxp
          simp only at hxu
          subst hxu
          cases xr with
          | Err e =>
            simp [core.result.Result.map_err,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          | Ok r =>
            obtain ⟨eqb, heqb⟩ := ret.eq root r
            simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, heqb]
            intro _
            rw [h1u] at hx
            refine ⟨r, ?_, ?_⟩
            · rw [← hitems_eq]; exact hx
            · have hx' := hx
              rw [h1len] at hx'
              have hrd := range_root_one law bytes_as_ref n ip s items.deref ds.deref
                hitems_len room r _ hx'
              have h0 : items.deref.val[0]'(by simp [deref_val, hitv]) = b := by
                simp [deref_val, hitv]
              simp only [h0, elemF_bytes] at hrd
              obtain ⟨y, hy, hp⟩ := spec_exists
                (root_digest_iff law n ip s b.data.deref ds.deref room)
              rw [hrd, ok.injEq] at hy
              subst hy
              exact (hp r).mp rfl
      · simp [hvm, UScalar.le_equiv, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
  · simp [hv, UScalar.lt_equiv]

set_option maxHeartbeats 4000000 in
theorem value_binding_true (ret : CryptoReturns FI CHI) (ext : Externals)
    (input : claims.inputs.ValueBinding F D) :
    claims.value_binding FI CHI ext input ⦃ r => r = true ⦄ := by
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext
  let sret := standard_returns ret ext
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨root, location, ⟨oa, pa⟩, ⟨ob, pb⟩⟩ := input
  unfold claims.value_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, qmdb.hasher,
    merkle.hasher.Standard.new, qmdb.ROOT_BAGGING, Std.bind_ok, lift]
  step*
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.len.val ≠ Usize.max := fun e => ‹¬pa.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.len.val ≠ Usize.max := fun e => ‹¬pb.digests.len = core.num.Usize.MAX›
      (UScalar.eq_of_val_eq (by simpa using e))
    simp [alloc.vec.Vec.len] at this
    simp [alloc.vec.Vec.deref]
    scalar_tac
  obtain ⟨ba, hba_eq, hba⟩ := spec_exists (operation_encode_variable.spec FI oa (b_post.mp ‹_›))
  obtain ⟨bb, hbb_eq, hbb⟩ := spec_exists (operation_encode_variable.spec FI ob (b1_post.mp ‹_›))
  replace hba_eq : (opVarEncodeInst FI).encode o = ok ba := by
    rcases oa with v | ⟨_ | m, f⟩ <;> simpa [o_post] using hba_eq
  replace hbb_eq : (opVarEncodeInst FI).encode o1 = ok bb := by
    rcases ob with v | ⟨_ | m, f⟩ <;> simpa [o1_post] using hbb_eq
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok]
  step with verify_ext_one.spec ret ext pa location ops_a.slice o ba (by exact ops_a_post) hba_eq root rooma
  split
  · step with verify_ext_one.spec ret ext pb location ops_b.slice o1 bb (by exact ops_b_post) hbb_eq root roomb
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b3_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b4_post ‹_›
      step; step; step; step; step
      · simp [Slice.length, deref_val, ea_post]
      step; step
      · simp [Slice.length, deref_val, eb_post]
      step
      have hva : va = ba := by
        cases va; cases ba; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [va_post, hba])
      have hvb : vb = bb := by
        cases vb; cases bb; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [vb_post, hbb])
      have hea : ea.deref = Slice.from [ba] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, ea_post, hva]
      have heb : eb.deref = Slice.from [bb] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, eb_post, hvb]
      have hb5 : b5 = ba := by simpa [hea, Slice.from_val] using b5_post
      have hb6 : b6 = bb := by simpa [heb, Slice.from_val] using b6_post
      have ha_eq : ba.data.deref = a := by
        apply Slice.ext; simp [deref_val, a_post, hb5]
      have hb_eq : bb.data.deref = b7 := by
        apply Slice.ext; simp [deref_val, b7_post, hb6]
      rw [ha_eq] at acca
      rw [hb_eq] at accb
      have hlea : UScalar.cast UScalarTy.U64 ea.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [hea, Slice.len, Slice.from_val]
      have hleb : UScalar.cast UScalarTy.U64 eb.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [heb, Slice.len, Slice.from_val]
      simp only [hlea, hleb]
      simp only [hea, heb, lift, Std.bind_ok]
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      · -- Equal encodings of different operations: the metadata encodings conflict.
        have h : encV oa = encV ob := by
          have := congrArg Slice.val (b9_post.mp ‹_›)
          simpa [a_post, b7_post, hb5, hb6, hba, hbb] using this
        rcases encV_inj oa ob h with same | conflict
        · exact absurd (b2_post.mpr same) ‹¬b2 = true›
        · exact r_post.mpr conflict
      all_goals
        have cond : a ≠ b7 ∨ pa.leaves.1 ≠ pb.leaves.1 ∨ pa.inactive_peaks ≠ pb.inactive_peaks :=
          Or.inl (fun h => ‹¬b9 = true› (b9_post.mpr h))
        obtain ⟨c, hc, coll⟩ := o2_post cond ra rb ina acca inb accb (b8_post.mp ‹_›)
        simp_all
    · simp
  · simp

set_option maxHeartbeats 4000000 in
theorem commit_binding_true (ret : CryptoReturns FI CHI) (ext : Externals)
    (input : claims.inputs.CommitBinding F D) :
    claims.commit_binding FI CHI ext input ⦃ r => r = true ⦄ := by
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext
  let sret := standard_returns ret ext
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨root, ⟨la, oa, pa⟩, ⟨lb, ob, pb⟩⟩ := input
  unfold claims.commit_binding
  simp only [surface.location_as_u64_eq, surface.nodes_new_eq, qmdb.hasher,
    merkle.hasher.Standard.new, qmdb.ROOT_BAGGING, Std.bind_ok, lift]
  step*
  have rooma : pa.digests.deref.length < Usize.max := by
    have h := pa.digests.deref.property
    have : pa.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pa.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  have roomb : pb.digests.deref.length < Usize.max := by
    have h := pb.digests.deref.property
    have : pb.digests.deref.len.val ≠ Usize.max := fun e =>
      ‹¬pb.digests.deref.len = core.num.Usize.MAX› (UScalar.eq_of_val_eq (by simpa using e))
    simp at this
    scalar_tac
  obtain ⟨ba, hba_eq, hba⟩ := spec_exists (operation_encode_variable.spec FI oa (b2_post.mp ‹_›))
  obtain ⟨bb, hbb_eq, hbb⟩ := spec_exists (operation_encode_variable.spec FI ob (b3_post.mp ‹_›))
  replace hba_eq : (opVarEncodeInst FI).encode o = ok ba := by
    rcases oa with v | ⟨_ | m, f⟩ <;> simpa [o_post] using hba_eq
  replace hbb_eq : (opVarEncodeInst FI).encode o1 = ok bb := by
    rcases ob with v | ⟨_ | m, f⟩ <;> simpa [o1_post] using hbb_eq
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok]
  step with verify_ext_one.spec ret ext pa la ops_a.slice o ba (by exact ops_a_post) hba_eq root rooma
  split
  · step with verify_ext_one.spec ret ext pb lb ops_b.slice o1 bb (by exact ops_b_post) hbb_eq root roomb
    split
    · obtain ⟨ra, hra, ina, acca⟩ := b5_post ‹_›
      obtain ⟨rb, hrb, inb, accb⟩ := b6_post ‹_›
      step; step; step; step; step
      · simp [Slice.length, deref_val, ea_post]
      step; step
      · simp [Slice.length, deref_val, eb_post]
      step
      have hva : va = ba := by
        cases va; cases ba; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [va_post, hba])
      have hvb : vb = bb := by
        cases vb; cases bb; congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [vb_post, hbb])
      have hea : ea.deref = Slice.from [ba] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, ea_post, hva]
      have heb : eb.deref = Slice.from [bb] (by simp; scalar_tac) := by
        apply Slice.ext; simp [deref_val, Slice.from_val, eb_post, hvb]
      have hb7 : b7 = ba := by simpa [hea, Slice.from_val] using b7_post
      have hb8 : b8 = bb := by simpa [heb, Slice.from_val] using b8_post
      have ha_eq : ba.data.deref = a := by
        apply Slice.ext; simp [deref_val, a_post, hb7]
      have hb_eq : bb.data.deref = b9 := by
        apply Slice.ext; simp [deref_val, b9_post, hb8]
      rw [ha_eq] at acca
      rw [hb_eq] at accb
      have hlea : UScalar.cast UScalarTy.U64 ea.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [hea, Slice.len, Slice.from_val]
      have hleb : UScalar.cast UScalarTy.U64 eb.deref.len = 1#u64 := by
        apply UScalar.eq_of_val_eq; simp [heb, Slice.len, Slice.from_val]
      simp only [hlea, hleb]
      simp only [hea, heb, lift, Std.bind_ok]
      rw [hra]
      simp only [Std.bind_ok, uncurry]
      rw [hrb]
      simp only [Std.bind_ok, uncurry]
      step*
      -- Equal encodings of different commits: the metadata encodings conflict.
      all_goals first
        | (have h : encV oa = encV ob := by
             have := congrArg Slice.val (b11_post.mp ‹_›)
             simpa [a_post, b9_post, hb7, hb8, hba, hbb] using this
           rcases encV_inj oa ob h with same | conflict
           · exact absurd (b4_post.mpr same) ‹¬b4 = true›
           · exact r_post.mpr conflict
           done)
        | skip
      -- Otherwise the elements or the sizes differ, and both commits are last, so at one
      -- location if the sizes agree: `extract_root` finds the collision.
      all_goals
        have cond : (a ≠ b9 ∧ la.1 = lb.1) ∨ pa.leaves.1 ≠ pb.leaves.1 ∨
            pa.inactive_peaks ≠ pb.inactive_peaks := by
          first
            | exact Or.inr (Or.inr ‹¬pa.inactive_peaks = pb.inactive_peaks›)
            | exact Or.inr (Or.inl ‹¬pa.leaves.1 = pb.leaves.1›)
            | (left
               refine ⟨fun h => ‹¬b11 = true› (b11_post.mpr h), ?_⟩
               have e1 : la.1.val = i1.val := by simpa using ‹¬(la.1 != i1) = true›
               have e2 : lb.1.val = i3.val := by simpa using ‹¬(lb.1 != i3) = true›
               have e3 := congrArg UScalar.val ‹pa.leaves.1 = pb.leaves.1›
               apply UScalar.eq_of_val_eq
               omega)
        try rw [‹pa.leaves.1 = pb.leaves.1›] at cond ina acca
        try rw [‹pa.inactive_peaks = pb.inactive_peaks›] at cond acca
        obtain ⟨c, hc, coll⟩ := o2_post cond ra rb ina acca inb accb (b10_post.mp ‹_›)
        simp_all
    · simp
  · simp

end commonware_storage.qmdb.formal

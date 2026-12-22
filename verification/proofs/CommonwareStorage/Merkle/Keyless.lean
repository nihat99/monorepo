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

theorem elemF_bytes (b : bytes.bytes.Bytes) :
    elemF (leafBytes_blanket bytes_as_ref) b = b.data.deref := by
  rw [elemF_blanket bytes_as_ref]
  have h1 : (BytesAsRef).as_ref b = ok b.data.deref := rfl
  have h2 := Classical.choose_spec (bytes_as_ref b)
  exact Eq.mp ok.injEq (h2.symm.trans h1)

/-- Collecting `Take (Map (Iter [op'] 0) WriteLeaf.constructor) 2` yields `[op']`. -/
private theorem collect_take_map_one {O : Type}
    (ops : Slice O) (op' : O) (hone : ops.val = [op']) :
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorTake
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorSliceIter O)
          (P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf O)))
      (core.iter.traits.collect.FromIteratorVec (merkle.proof.WriteLeaf O))
      ⟨⟨{ slice := ops, i := 0 }, merkle.proof.WriteLeaf.constructor⟩, 2#usize⟩
      ⦃ v => v.val = [op'] ⦄ := by
  have h1 := core.iter.traits.iterator.Iterator.Yields.sliceIter (T := O) { slice := ops, i := 0 }
  rw [List.drop_zero, hone] at h1
  have h2 := h1.map (fInst := P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf O)
    merkle.proof.WriteLeaf.constructor (fun _ => op')
    (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      simp [P.Insts.CoreOpsFunctionFnMutTupleSharedATWriteLeaf.call_mut,
        merkle.proof.WriteLeaf.constructor])
  simp only [List.map_cons, List.map_nil] at h2
  have h3 := h2.take 2#usize
  simpa using h3.collect (by scalar_tac)

private theorem spec_self {α : Type _} {m : RustM α} (h : m ⦃ _ => True ⦄) :
    m ⦃ res => m = ok res ⦄ := by
  obtain ⟨v, hv, _⟩ := spec_exists h
  rw [hv]; simp

private theorem ok_of_spec {α : Type _} {m : RustM α} {v : α} (h : m ⦃ x => x = v ⦄) :
    m = ok v := by
  obtain ⟨x, hx, rfl⟩ := spec_exists h
  exact hx

/-- `WriteLeaf::as_bytes` on a fitting keyless operation with an empty scratch buffer writes the
same bytes as `variable`. -/
private theorem writeLeaf_op_as_bytes (op : Op) (fit : Fits op)
    (op' : qmdb.keyless.operation.Operation F Raw)
    (hop : op' = match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ()))
    (b : bytes.bytes.Bytes) (hb : b.data.val = encV op) :
    ∃ scratch',
      (merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes
        (opVarEncodeInst FI).WriteInst).as_bytes op'
        { data := alloc.vec.Vec.new Std.U8 } = ok (b.data.deref, scratch') := by
  have hw_spec : (opVarEncodeInst FI).WriteInst.write
      bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut op'
      { data := alloc.vec.Vec.new Std.U8 } ⦃ v => v.data.val = encV op ⦄ := by
    subst hop
    dsimp only [opVarEncodeInst, rawVarValueInst, commonware_codec.codec.Encode.Blanket,
      qmdb.value.VariableValue.Blanket, commonware_codec.codec.CodecShared.Blanket,
      commonware_codec.codec.Codec.Blanket]
    unfold qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite.write
      qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec
      qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec.write_operation
      qmdb.keyless.operation.variable.write_append
      qmdb.keyless.operation.variable.write_commit qmdb.operation.write_commit_variable
      core.option.Option.Insts.Commonware_codecCodecWrite.write
    rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;>
      simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
        APPEND_CONTEXT, COMMIT_CONTEXT, Std.bind_ok] <;>
      step* <;> simp_all [encV, alloc.vec.Vec.length]; try scalar_tac
  obtain ⟨sc2, hsc2, hsc2v⟩ := spec_exists hw_spec
  have hlen0 : bytes.bytes_mut.BytesMut.len { data := alloc.vec.Vec.new Std.U8 } = ok 0#usize := by
    simp only [bytes.bytes_mut.BytesMut.len, alloc.vec.Vec.new]
    exact congrArg ok (UScalar.eq_of_val_eq (by simp))
  have hderef : bytes.bytes_mut.BytesMut.Insts.CoreOpsDerefDerefSliceU8.deref sc2 = ok sc2.data.deref := rfl
  have hidx_spec : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sc2.data.deref { start := 0#usize }
      ⦃ s1 => s1 = b.data.deref ⦄ := by
    step as ⟨s1, hs1⟩
    exact Slice.ext _ _ (by simp [hs1, deref_val, hsc2v, hb])
  obtain ⟨s1, hs1, hs1eq⟩ := spec_exists hidx_spec
  subst hs1eq
  refine ⟨sc2, ?_⟩
  dsimp only [opVarEncodeInst, rawVarValueInst, commonware_codec.codec.Encode.Blanket,
    qmdb.value.VariableValue.Blanket, commonware_codec.codec.CodecShared.Blanket,
    commonware_codec.codec.Codec.Blanket] at hsc2
  dsimp only [merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes]
  unfold merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes.as_bytes
  simp only [hlen0, hsc2, hderef, hs1, Std.bind_ok]

private theorem outside_spec (first start «end» : Std.U64) (height : Std.U32)
    (h64 : height.val < 64) :
    (if first >= «end» then ok true
      else if first < start then do let i ← start - first; let i1 ← 1#u64 <<< height; ok (i >= i1)
      else ok false) ⦃ b =>
        b = decide (first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ height.val)) ⦄ := by
  by_cases h1 : first >= «end»
  · simp only [h1, ↓reduceIte, Std.WP.spec_ok, show first.val ≥ «end».val by scalar_tac, true_or, decide_true]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : first < start
    · simp only [h2, ↓reduceIte]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hge : ¬first.val ≥ «end».val := by scalar_tac
      have hlt : first.val < start.val := by scalar_tac
      by_cases h3 : i >= i1
      · simp [h3, hge, hlt]; scalar_tac
      · simp [h3, hge, hlt]; scalar_tac
    · simp only [h2, ↓reduceIte, Std.WP.spec_ok]
      have hge : ¬first.val ≥ «end».val := by scalar_tac
      have hlt : ¬first.val < start.val := by scalar_tac
      simp [hge, hlt]

private abbrev emptyBuf : bytes.bytes_mut.BytesMut := { data := alloc.vec.Vec.new Std.U8 }

/-- `rebuild` with `AE1` on `els1` returns the same result as `rebuild` with `AE2` on `els2`
for a 1-element range (`end = start + 1`) when both slices have the same length and produce the
same leaf bytes at each index on an empty scratch buffer. -/
private theorem rebuild_eq {N E1 E2 : Type _} {HN : merkle.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.proof.LeafBytes E1} {AE2 : merkle.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (start «end» : Std.U64) (hcount : «end».val = start.val + 1) (siblings : Slice D)
    (els1 : Slice E1) (els2 : Slice E2) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1')) :
    ∀ (n : Nat) (pos : Std.U64) (height : Std.U32) (first : Std.U64) (cursor : Std.Usize)
      (collected : alloc.vec.Vec (Std.U64 × D)) (sc1 sc2 : bytes.bytes_mut.BytesMut),
      height.val = n →
      (first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ n) → sc1 = emptyBuf) →
      merkle.proof.range.rebuild HN AE1 nodes pos height first ⟨start, «end», els1, siblings⟩
        cursor false collected sc1 ⦃ res =>
          ((first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ n)) → res.2.2 = sc1) ∧
          ∃ sc2', merkle.proof.range.rebuild HN AE2 nodes pos height first ⟨start, «end», els2, siblings⟩
            cursor false collected sc2 = ok (res.1, res.2.1, sc2') ⦄ := by
  have hlen' : els1.len = els2.len := UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length] using hlen)
  intro n
  induction n with
  | zero =>
    intro pos height first cursor collected sc1 sc2 hh hsc
    rw [merkle.proof.range.rebuild]
    have h64 : ¬height >= 64#u32 := by scalar_tac
    have hz : height = 0#u32 := UScalar.eq_of_val_eq (by simpa using hh)
    simp only [h64, ↓reduceIte]
    obtain ⟨outside, hout, hout_eq⟩ := spec_exists (outside_spec first start «end» height (by omega))
    rw [hout]; simp only [Std.bind_ok]
    cases outside with
    | true =>
      simp only [↓reduceIte]
      by_cases hc : cursor >= siblings.len
      · simp only [hc, ↓reduceIte, Std.WP.spec_ok]
        refine ⟨fun _ => trivial, sc2, ?_⟩
        rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]; simp [hc, Std.bind_ok]
      · simp only [hc, ↓reduceIte]
        step as ⟨t, ht⟩
        step as ⟨i1, hi1⟩
        refine ⟨fun _ => trivial, sc2, ?_⟩
        rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
        have ht' : Slice.index_usize siblings cursor = ok t := by
          rw [ht]; simp [Slice.index_usize, show cursor.val < siblings.val.length by scalar_tac]
        have hi1' : cursor + 1#usize = ok i1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        simp [hc, ht', hi1', Std.bind_ok]
    | false =>
      have hin : first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ 0) := by
        rw [hh] at hout_eq; have h := hout_eq.symm
        simp only [decide_eq_false_iff_not, not_or, not_and, not_le] at h
        exact ⟨by omega, h.2⟩
      have hsc_eq : sc1 = emptyBuf := hsc hin
      have hnot_out : ¬(first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ 0)) := by
        omega
      simp only [Bool.false_eq_true, ↓reduceIte, hz]
      step as ⟨index1, hidx1⟩
      step as ⟨i1, hi1⟩
      have hidx1' : first - start = ok index1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
      have hout0 := hout
      rw [hz] at hout0
      by_cases hge : index1 >= i1
      · simp only [hge, ↓reduceIte, Std.WP.spec_ok]
        refine ⟨fun h => absurd h hnot_out, sc2, ?_⟩
        have hge2 : ¬index1.val < els2.val.length := by
          have := cast_len_u64 els1; have : els1.length = els2.val.length := by simpa [Slice.length] using hlen
          scalar_tac
        rw [merkle.proof.range.rebuild]; simp only [show ¬(0#u32 >= 64#u32) by decide, ↓reduceIte]; rw [hout0]
        simp [hidx1', hi1, hlen', hge, hge2, lift, Std.bind_ok]
      · simp only [hge, ↓reduceIte]
        step as ⟨i2, hi2⟩
        have hlt1 : i2.val < els1.val.length := by
          have hi_lt : index1.val < els1.length := by
            have := cast_len_u64 els1; scalar_tac
          have hcast := cast_usize_val els1 index1 hi_lt
          rw [hi2, hcast]; exact hi_lt
        have hlt2 : i2.val < els2.val.length := by simpa [Slice.length, hlen] using hlt1
        step as ⟨t1, ht1⟩
        obtain ⟨sc1', hsc1'⟩ := heq i2.val hlt1 hlt2
        rw [ht1, hsc_eq, hsc1']; simp only [Std.bind_ok]
        obtain ⟨sc2', hsc2'⟩ := Classical.choose_spec (ae2 (els2.val[i2.val]'hlt2)) sc2
        step as ⟨d, hd⟩
        refine ⟨fun h => absurd h hnot_out, sc2', ?_⟩
        have hlt_idx : index1.val < els2.val.length := by
          have := cast_len_u64 els1; have : els1.length = els2.val.length := by simpa [Slice.length] using hlen
          scalar_tac
        rw [merkle.proof.range.rebuild]; simp only [show ¬(0#u32 >= 64#u32) by decide, ↓reduceIte]; rw [hout0]
        have ht2 : Slice.index_usize els2 i2 = ok (els2.val[i2.val]'hlt2) := by
          simp [Slice.index_usize, hlt2]
        have hld : HN.leaf_digest nodes pos (elemF ae2 (els2.val[i2.val]'hlt2)) = ok d :=
          ok_of_spec (by step as ⟨v, hv⟩; rw [hv, ← hd])
        dsimp only [elemF] at hld
        simp [hidx1', hi1, hlen', hge, show ¬els2.val.length ≤ index1.val by omega, ← hi2, ht2, hsc2', hld, lift, Std.bind_ok]
  | succ n ih =>
    intro pos height first cursor collected sc1 sc2 hh hsc
    rw [merkle.proof.range.rebuild]
    by_cases h64 : height >= 64#u32
    · simp only [h64, ↓reduceIte, Std.WP.spec_ok]
      refine ⟨fun _ => trivial, sc2, ?_⟩
      rw [merkle.proof.range.rebuild]; simp [h64]
    · simp only [h64, ↓reduceIte]
      obtain ⟨outside, hout, hout_eq⟩ := spec_exists (outside_spec first start «end» height (by scalar_tac))
      rw [hout]; simp only [Std.bind_ok]
      cases outside with
      | true =>
        simp only [↓reduceIte]
        by_cases hc : cursor >= siblings.len
        · simp only [hc, ↓reduceIte, Std.WP.spec_ok]
          refine ⟨fun _ => trivial, sc2, ?_⟩
          rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]; simp [hc, Std.bind_ok]
        · simp only [hc, ↓reduceIte]
          step as ⟨t, ht⟩
          step as ⟨i1, hi1⟩
          refine ⟨fun _ => trivial, sc2, ?_⟩
          rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
          have ht' : Slice.index_usize siblings cursor = ok t := by
            rw [ht]; simp [Slice.index_usize, show cursor.val < siblings.val.length by scalar_tac]
          have hi1' : cursor + 1#usize = ok i1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
          simp [hc, ht', hi1', Std.bind_ok]
      | false =>
        have hin : first.val < «end».val ∧ (first.val < start.val → start.val - first.val < 2 ^ (n + 1)) := by
          rw [hh] at hout_eq; have h := hout_eq.symm
          simp only [decide_eq_false_iff_not, not_or, not_and, not_le] at h
          exact ⟨by omega, h.2⟩
        have hsc_eq : sc1 = emptyBuf := hsc hin
        have hnot_out : ¬(first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ (n + 1))) := by
          omega
        have hnz : ¬height = 0#u32 := fun e => by rw [e] at hh; simp at hh
        simp only [Bool.false_eq_true, ↓reduceIte, hnz]
        step as ⟨left, right, hch⟩
        step as ⟨i, hi⟩
        step as ⟨half, hhalf⟩
        have hmax_le : first.val ≤ (core.num.U64.MAX).val := by rw [u64_max_val]; scalar_tac
        step as ⟨i1_, hi1⟩
        have hch' : HN.children nodes pos height = ok (left, right) :=
          ok_of_spec (by step as ⟨p, hp⟩; exact hp.trans hch.symm)
        have hi' : height - 1#u32 = ok i := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        have hhalf' : 1#u64 <<< i = ok half := ok_of_spec (by step; apply UScalar.eq_of_val_eq; simp [hhalf, *])
        have hi1' : core.num.U64.MAX - first = ok i1_ := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        by_cases hgt : half > i1_
        · simp only [hgt, ↓reduceIte, Std.WP.spec_ok]
          have hgt_lt : i1_.val < half.val := by scalar_tac
          refine ⟨fun h => absurd h hnot_out, sc2, ?_⟩
          rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
          simp [hnz, hch', hi', hhalf', hi1', hgt, hgt_lt, Std.bind_ok]
        · simp only [hgt, ↓reduceIte]
          have hle_i1 : half.val ≤ i1_.val := by scalar_tac
          have hnot_lt : ¬i1_.val < half.val := by omega
          step with ih left i first cursor collected sc1 sc2 (by omega) (fun _ => hsc_eq)
            as ⟨rL, col1, sc1_1, hL_out, sc2_1, hL2⟩
          cases rL with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            refine ⟨fun h => absurd h hnot_out, sc2_1, ?_⟩
            rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
            simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
          | Ok valL =>
            obtain ⟨ld, cur1⟩ := valL
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            have hfh : first.val + half.val ≤ U64.max := by
              have hrm : U64.rMax = U64.max := by simpa [UScalar.rMax, UScalar.max] using UScalar.rMax_eq_max .U64
              omega
            step as ⟨i2, hi2⟩
            have hi2' : first + half = ok i2 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
            have hscR : i2.val < «end».val ∧ (i2.val < start.val → start.val - i2.val < 2 ^ n) →
                sc1_1 = emptyBuf := by
              intro hR_in
              have hhalf_v : half.val = 2 ^ n := by rw [hhalf]; congr 1; omega
              have hpos := Nat.two_pow_pos n
              have hL_out' : first.val ≥ «end».val ∨ (first.val < start.val ∧ start.val - first.val ≥ 2 ^ n) := by
                right; omega
              rw [hL_out hL_out', hsc_eq]
            step with ih right i i2 cur1 col1 sc1_1 sc2_1 (by omega) hscR
              as ⟨rR, col2, sc1_2, _, sc2_2, hR2⟩
            cases rR with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
              refine ⟨fun h => absurd h hnot_out, sc2_2, ?_⟩
              rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
              simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2, hi2', hR2,
                core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            | Ok valR =>
              obtain ⟨rd, cur2⟩ := valR
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
              step as ⟨nd, hnd⟩
              refine ⟨fun h => absurd h hnot_out, sc2_2, ?_⟩
              rw [merkle.proof.range.rebuild]; simp only [h64, ↓reduceIte]; rw [hout]
              have hnd' : HN.node_digest nodes pos ld rd = ok nd :=
                ok_of_spec (by step as ⟨v, hv⟩; rw [hv, ← hnd])
              simp [hnz, hch', hi', hhalf', hi1', hgt, hle_i1, hnot_lt, hL2, hi2', hR2, hnd',
                core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]

private theorem rebuild_peaks_eq {N E1 E2 : Type _} {HN : merkle.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.proof.LeafBytes E1} {AE2 : merkle.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (peaks : Slice merkle.proof.element.Peak) (start «end» : Std.U64)
    (hcount : «end».val = start.val + 1) (siblings : Slice D)
    (els1 : Slice E1) (els2 : Slice E2) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1'))
    (hdisj : ∀ a b (ha : a < peaks.val.length) (hb : b < peaks.val.length), a < b →
      (peaks.val[a]'ha).start.val + 2 ^ (peaks.val[a]'ha).height.val ≤ (peaks.val[b]'hb).start.val) :
    ∀ (m : Nat) (k last : Std.Usize) (cursor : Std.Usize)
      (collected : alloc.vec.Vec (Std.U64 × D)) (list : alloc.vec.Vec D)
      (sc1 sc2 : bytes.bytes_mut.BytesMut),
      last.val - k.val = m → list.length + m ≤ Std.Usize.max →
      (∀ (hk : k.val < peaks.val.length), (peaks.val[k.val]'hk).start.val < «end».val → sc1 = emptyBuf) →
      merkle.proof.range.rebuild_peaks HN AE1 nodes peaks k last ⟨start, «end», els1, siblings⟩
        cursor false collected list sc1 ⦃ res =>
          res.2.2.1.length ≤ list.length + m ∧
          ∃ sc2', merkle.proof.range.rebuild_peaks HN AE2 nodes peaks k last ⟨start, «end», els2, siblings⟩
            cursor false collected list sc2 = ok (res.1, res.2.1, res.2.2.1, sc2') ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k last cursor collected list sc1 sc2 hm _ _
    rw [merkle.proof.range.rebuild_peaks]
    have hge : k >= last := by scalar_tac
    simp only [hge, ↓reduceIte, Std.WP.spec_ok]
    refine ⟨by omega, sc2, ?_⟩
    rw [merkle.proof.range.rebuild_peaks]; simp [hge]
  | succ m ih =>
    intro k last cursor collected list sc1 sc2 hm hroom hsc
    rw [merkle.proof.range.rebuild_peaks]
    have hlt : ¬k >= last := by scalar_tac
    simp only [hlt, ↓reduceIte]
    by_cases hki : k >= peaks.len
    · simp only [hki, ↓reduceIte, Std.WP.spec_ok]
      refine ⟨by omega, sc2, ?_⟩
      rw [merkle.proof.range.rebuild_peaks]; simp [hlt, hki]
    · simp only [hki, ↓reduceIte]
      have hklt : k.val < peaks.val.length := by scalar_tac
      step as ⟨peak, hpeak⟩
      step with rebuild_eq law ae2 start «end» hcount siblings els1 els2 hlen heq peak.height.val
        peak.position peak.height peak.start cursor collected sc1 sc2 rfl
        (fun h => hsc hklt (by rw [← hpeak]; exact h.1))
        as ⟨r0, col1, sc1_1, hr0_out, sc2_1, hr02⟩
      have hpeak' : Slice.index_usize peaks k = ok peak := by
        rw [hpeak]; simp [Slice.index_usize, hklt]
      cases r0 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
        refine ⟨sc2_1, ?_⟩
        rw [merkle.proof.range.rebuild_peaks]
        simp [hlt, hki, hpeak', hr02, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
      | Ok val =>
        obtain ⟨digest, cur1⟩ := val
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        step as ⟨list1, hlist1⟩
        step as ⟨k1, hk1⟩
        have hlist1' : alloc.vec.Vec.push list digest = ok list1 :=
          ok_of_spec (by step as ⟨v, hv⟩; exact (alloc.vec.Vec.eq_iff _ _).mpr (by rw [hv, hlist1]))
        have hk1' : k + 1#usize = ok k1 := ok_of_spec (by step; apply UScalar.eq_of_val_eq; omega)
        have hsc1 : ∀ (hk1lt : k1.val < peaks.val.length),
            (peaks.val[k1.val]'hk1lt).start.val < «end».val → sc1_1 = emptyBuf := by
          intro hk1lt hlt1
          have hd := hdisj k.val k1.val hklt hk1lt (by scalar_tac)
          have hpos := Nat.two_pow_pos (peaks.val[k.val]'hklt).height.val
          have hpk_out : peak.start.val ≥ «end».val ∨
              (peak.start.val < start.val ∧ start.val - peak.start.val ≥ 2 ^ peak.height.val) := by
            rw [hpeak]; right; omega
          rw [hr0_out hpk_out]
          exact hsc hklt (by omega)
        step with ih k1 last cur1 col1 list1 sc1_1 sc2_1 (by omega) (by
          have := congrArg List.length hlist1
          simp only [List.length_append, List.length_singleton, alloc.vec.Vec.length] at this hroom ⊢
          omega) hsc1 as ⟨res, hres_len, sc2', hrec2⟩
        refine ⟨by
          have := congrArg List.length hlist1
          simp only [List.length_append, List.length_singleton, alloc.vec.Vec.length] at this hres_len ⊢
          omega, sc2', ?_⟩
        rw [merkle.proof.range.rebuild_peaks]
        simp [hlt, hki, hpeak', hr02, hlist1', hk1', hrec2, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_ok]

private theorem validFrom_ge : ∀ (peaks : List merkle.proof.element.Peak) (s leaves : Nat),
    ValidFrom peaks s leaves →
    ∀ c (hc : c < peaks.length), s ≤ (peaks[c]'hc).start.val := by
  intro peaks
  induction peaks with
  | nil => intro _ _ _ c hc; simp at hc
  | cons q qs ih =>
    intro s leaves hv c hc
    obtain ⟨hqst, _, _, hvq⟩ := hv
    cases c with
    | zero => simp [hqst]
    | succ c' =>
      have := ih (s + 2 ^ q.height.val) leaves hvq c' (by simpa using hc)
      have hp := Nat.two_pow_pos q.height.val
      simp only [List.getElem_cons_succ]
      omega

private theorem validFrom_disj : ∀ (peaks : List merkle.proof.element.Peak) (s leaves : Nat),
    ValidFrom peaks s leaves →
    ∀ a b (ha : a < peaks.length) (hb : b < peaks.length), a < b →
      (peaks[a]'ha).start.val + 2 ^ (peaks[a]'ha).height.val ≤ (peaks[b]'hb).start.val := by
  intro peaks
  induction peaks with
  | nil => intro _ _ _ a _ ha; simp at ha
  | cons p rest ih =>
    intro s leaves hv a b ha hb hab
    obtain ⟨hst, _, _, hv'⟩ := hv
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hst]
        exact validFrom_ge rest (s + 2 ^ p.height.val) leaves hv' b' (by simpa using hb)
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem_cons_succ]
        exact ih _ _ hv' a' b' (by simpa using ha) (by simpa using hb) (by omega)

set_option maxHeartbeats 800000 in
private theorem range_root_eq {N E1 E2 : Type _} {HN : merkle.proof.element.Nodes N D}
    {AD : core.convert.AsRef D (Slice Std.U8)} {nodes : N} (law : Lawful HN AD nodes)
    {AE1 : merkle.proof.LeafBytes E1} {AE2 : merkle.proof.LeafBytes E2}
    (ae2 : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE2.as_bytes e scratch = ok (s, scratch'))
    (leaves : Std.U64) (inactive : Std.Usize) (start : Std.U64)
    (els1 : Slice E1) (els2 : Slice E2) (digests : Slice D) (hlen : els1.length = els2.length)
    (heq : ∀ (i : Nat) (h1 : i < els1.val.length) (h2 : i < els2.val.length),
      ∃ sc1', AE1.as_bytes (els1.val[i]'h1) emptyBuf = ok (elemF ae2 (els2.val[i]'h2), sc1')) :
    merkle.proof.range.range_root HN AE1 nodes leaves inactive start 1#u64 els1 digests false
      (alloc.vec.Vec.new (Std.U64 × D)) ⦃ res =>
        merkle.proof.range.range_root HN AE2 nodes leaves inactive start 1#u64 els2 digests false
          (alloc.vec.Vec.new (Std.U64 × D)) = ok res ⦄ := by
  have hrl : merkle.proof.range.range_list HN AE1 nodes leaves inactive start 1#u64 els1 digests false
      (alloc.vec.Vec.new (Std.U64 × D)) ⦃ res =>
        merkle.proof.range.range_list HN AE2 nodes leaves inactive start 1#u64 els2 digests false
          (alloc.vec.Vec.new (Std.U64 × D)) = ok res ⦄ := by
    unfold merkle.proof.range.range_list
    have hc0 : ¬1#u64 = 0#u64 := by decide
    simp only [hc0, ↓reduceIte]
    by_cases hsl : start >= leaves
    · simp only [hsl, ↓reduceIte, Std.WP.spec_ok]
    simp only [hsl, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := spec_exists (U64.sub_spec (x := leaves) (y := start) (by scalar_tac))
    rw [hi]; simp only [Std.bind_ok]
    by_cases hci : 1#u64 > i
    · simp only [hci, ↓reduceIte, Std.WP.spec_ok]
    simp only [hci, ↓reduceIte]
    obtain ⟨«end», hend, hendv⟩ := spec_exists (U64.add_spec (x := start) (y := 1#u64) (by scalar_tac))
    rw [hend]; simp only [Std.bind_ok]
    obtain ⟨o, ho⟩ := law.peaks_ok leaves
    simp only [ho, Std.bind_ok]
    cases o with
    | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
    | some val =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      by_cases h64 : val.len > 64#usize
      · simp only [h64, ↓reduceIte, Std.WP.spec_ok]
      simp only [h64, ↓reduceIte]
      obtain ⟨b, hb, hbv⟩ := spec_exists (valid_peaks.spec val.deref 0#usize 0#u64 leaves)
      rw [hb]; simp only [Std.bind_ok]
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.WP.spec_ok]
      | true =>
        simp only [↓reduceIte]
        have hvf : ValidFrom val.deref.val 0 leaves.val := by
          have := hbv.mp rfl; simpa using this
        obtain ⟨b1, hb1⟩ := law.backward_ok
        simp only [hb1, Std.bind_ok]
        obtain ⟨o1, ho1, ho1v⟩ := spec_exists (range_layout.spec val.deref inactive b1 start «end»)
        rw [ho1]; simp only [Std.bind_ok]
        cases o1 with
        | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
        | some val1 =>
          simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
          have hlay := ho1v val1 rfl
          have hval_le : val.length ≤ 64 := by scalar_tac
          have hval_len : val.len.val = val.deref.length := by simp [alloc.vec.Vec.len, Slice.length, deref_val]
          have hval_dlen : val.deref.length ≤ 64 := by simpa [Slice.length, deref_val] using hval_le
          have hfold_le : val1.folded.val ≤ val1.first.val := by
            have := hlay.2.2.2.2.2.2.2.1; split_ifs at this <;> omega
          have hla_le : val1.listed_after.val ≤ val.deref.length - val1.last.val := by
            have := hlay.2.2.2.2.2.2.2.2; split_ifs at this <;> omega
          obtain ⟨leading, hlead, hleadv⟩ : ∃ leading, (if val1.folded > 0#usize then ok 1#usize else ok 0#usize) = ok leading ∧ leading.val ≤ 1 := by
            by_cases h : val1.folded > 0#usize <;> [exact ⟨1#usize, by simp [h], by scalar_tac⟩; exact ⟨0#usize, by simp [h], by scalar_tac⟩]
          rw [hlead]; simp only [Std.bind_ok]
          obtain ⟨after, hafter, hafterv⟩ := spec_exists (Usize.sub_spec (x := val.len) (y := val1.last) (by omega))
          rw [hafter]; simp only [Std.bind_ok]
          obtain ⟨trailing, htrail, htrailv⟩ : ∃ trailing, (if val1.listed_after < after then ok 1#usize else ok 0#usize) = ok trailing ∧ trailing.val ≤ 1 := by
            by_cases h : val1.listed_after < after <;> [exact ⟨1#usize, by simp [h], by scalar_tac⟩; exact ⟨0#usize, by simp [h], by scalar_tac⟩]
          rw [htrail]; simp only [Std.bind_ok]
          obtain ⟨listed_before, hlb, hlbv⟩ := spec_exists (Usize.sub_spec (x := val1.first) (y := val1.folded) (by omega))
          rw [hlb]; simp only [Std.bind_ok]
          obtain ⟨i3, hi3, hi3v⟩ := spec_exists (Usize.add_spec (x := leading) (y := listed_before) (by scalar_tac))
          rw [hi3]; simp only [Std.bind_ok]
          obtain ⟨i4, hi4, hi4v⟩ := spec_exists (Usize.add_spec (x := i3) (y := val1.listed_after) (by scalar_tac))
          rw [hi4]; simp only [Std.bind_ok]
          obtain ⟨head, hhead, hheadv⟩ := spec_exists (Usize.add_spec (x := i4) (y := trailing) (by scalar_tac))
          rw [hhead]; simp only [Std.bind_ok]
          obtain ⟨o2, ho2, ho2v⟩ := spec_exists (total_siblings.spec val.deref val1.first val1.last start «end»)
          rw [ho2]; simp only [Std.bind_ok]
          cases o2 with
          | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
          | some val2 =>
            simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            by_cases hi5 : digests.len < head
            · simp only [hi5, ↓reduceIte, Std.WP.spec_ok]
            simp only [hi5, ↓reduceIte]
            obtain ⟨i7, hi7, hi7v⟩ := spec_exists (Usize.sub_spec (x := digests.len) (y := head) (by scalar_tac))
            rw [hi7]; simp only [Std.bind_ok]
            by_cases h7lt : i7 < val2
            · simp only [h7lt, ↓reduceIte, Std.WP.spec_ok]
            simp only [h7lt, ↓reduceIte]
            by_cases h7gt : i7 > val2
            · simp only [h7gt, ↓reduceIte, Std.WP.spec_ok]
            simp only [h7gt, ↓reduceIte]
            obtain ⟨⟨collected1, list⟩, hl0, hl0v⟩ := spec_exists
              (range_list_loop0.spec digests (alloc.vec.Vec.new (Std.U64 × D)) val val1.folded
                leading listed_before (alloc.vec.Vec.new D) 0#usize
                (by scalar_tac) (by scalar_tac) (by simp [alloc.vec.Vec.length]; scalar_tac))
            rw [hl0]; simp only [Std.bind_ok]
            have hs3_spec : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice D)
                digests { start := head } ⦃ _ => True ⦄ := by step*
            obtain ⟨s3, hs3, _⟩ := spec_exists hs3_spec
            rw [hs3]; simp only [Std.bind_ok]
            have hnew : bytes.bytes_mut.BytesMut.new = ok emptyBuf := rfl
            rw [hnew]; simp only [Std.bind_ok]
            have hroom : list.length + (val1.last.val - val1.first.val) ≤ Std.Usize.max := by
              have : list.length ≤ 65 := by simp [alloc.vec.Vec.length, hl0v]; scalar_tac
              scalar_tac
            refine WP.spec_bind (rebuild_peaks_eq law ae2 val.deref start «end» (by simpa using hendv) s3 els1 els2 hlen heq
              (validFrom_disj val.deref.val 0 leaves.val hvf)
              (val1.last.val - val1.first.val) val1.first val1.last 0#usize collected1 list
              emptyBuf emptyBuf rfl hroom (fun _ _ => rfl)) ?_
            rintro ⟨r3, col2, list1, sc1'⟩ ⟨hlist1_len, sc2', hr3_2⟩
            cases r3 with
            | Err e =>
              simp [hr3_2, core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
            | Ok val3 =>
              have hlen' : els1.len = els2.len := UScalar.eq_of_val_eq (by simpa [Slice.len_val, Slice.length] using hlen)
              have hlist1_bd : list1.length ≤ 130 := by
                have : list.length ≤ 65 := by simp [alloc.vec.Vec.length, hl0v]; scalar_tac
                scalar_tac
              simp [hr3_2, hlen', core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
              refine spec_self ?_
              step as ⟨collected3, list2, hcol3, hlist2⟩
              have hlist2_bd : list2.length ≤ 200 := by
                have := congrArg List.length hlist2
                simp only [List.length_append, List.length_take, List.length_drop, alloc.vec.Vec.length] at this hlist1_bd ⊢
                omega
              have hlast_la : val1.last.val + val1.listed_after.val ≤ Usize.max := by scalar_tac
              by_cases htr : trailing = 1#usize
              · simp only [htr, ↓reduceIte]
                have hhd : 1 ≤ head.val := by rw [hheadv, htr]; scalar_tac
                step as ⟨i10, hi10⟩
                step as ⟨t, ht⟩
                step as ⟨list3, hlist3⟩
                step as ⟨i11, hi11⟩
                by_cases h11 : 1 < i11.val
                · simp [h11]
                · simp only [h11, ↓reduceIte]
                  by_cases hv3 : val3.val = s3.val.length
                  · simp only [hv3, ↓reduceIte]
                    step; step
                  · simp [hv3]
              · simp only [htr, ↓reduceIte, Std.bind_ok]
                step as ⟨i11, hi11⟩
                by_cases h11 : 1 < i11.val
                · simp [h11]
                · simp only [h11, ↓reduceIte]
                  by_cases hv3 : val3.val = s3.val.length
                  · simp only [hv3, ↓reduceIte]
                    step; step
                  · simp [hv3]
  unfold merkle.proof.range.range_root
  step with hrl as ⟨r, col1, hrl2⟩
  rw [hrl2]; simp only [Std.bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
  | Ok val =>
    clear hrl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    obtain ⟨o, ho, _⟩ := spec_exists (fold_peaks.spec law val.to_fold val.list.deref)
    rw [ho]; simp only [Std.bind_ok]
    cases o with
    | none =>
      simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, Std.bind_assoc, Std.bind_ok]
    | some v =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      obtain ⟨t, ht⟩ := law.commit_ok leaves inactive v
      simp [ho, ht, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]

/-- Production's public `ProofExt::verify` accepts a proof of a single keyless operation `op'`
(encoding to `b`) only if `range_root` on `[b]` returns `r` with `start < leaves` and
`Accepts` for `b.data.deref`. -/
theorem verify_ext_one.spec (ret : CryptoReturns FI CHI) (ext : Externals)
    (proof : merkle.proof.Proof F D) (start : merkle.location.Location F)
    (ops : Slice (qmdb.keyless.operation.Operation F Raw))
    (op : Op) (fit : Fits op)
    (op' : qmdb.keyless.operation.Operation F Raw) (b : bytes.bytes.Bytes)
    (hop : op' = match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ()))
    (hone : ops.val = [op']) (hb : b.data.val = encV op)
    (root : D) (room : proof.digests.deref.length < Usize.max) :
    merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify FI CHI.DigestInst CHI
      (opVarEncodeInst FI)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter _)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT _)
      ext proof start ops root ⦃ acc => acc = true → ∃ r,
        merkle.proof.range.range_root
          (FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes FI
            (merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext))
          (merkle.proof.LeafBytes.Blanket bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8)
          ({ hasher := ⟨(), merkle.Bagging.BackwardFold⟩, family := () } :
            merkle.proof.FamilyNodes F (merkle.hasher.Standard H))
          proof.leaves.1 proof.inactive_peaks start.1 1#u64
          (Slice.from [b] (by simp; scalar_tac)) proof.digests.deref false
          (alloc.vec.Vec.new (Std.U64 × D)) =
          ok (.Ok r, alloc.vec.Vec.new (Std.U64 × D)) ∧
        start.1.val < proof.leaves.1.val ∧
        Accepts (surface.lawful (standard_returns ret ext) ⟨(), merkle.Bagging.BackwardFold⟩)
          proof.leaves.1 proof.inactive_peaks start.1 b.data.deref proof.digests.deref r ⦄ := by
  let HI := merkle.hasher.Standard.Insts.Commonware_storageMerkleHasherHasher FI CHI ext
  let sret := standard_returns ret ext
  let hasher : merkle.hasher.Standard H := ⟨(), merkle.Bagging.BackwardFold⟩
  have law := surface.lawful sret hasher
  obtain ⟨⟨n, _⟩, ip, ds⟩ := proof
  obtain ⟨s, _⟩ := start
  obtain ⟨⟨m, _⟩, hm⟩ := ret.max_leaves
  unfold merkle.proof.Proof.Insts.Commonware_storageQmdbVerifyProofExt.verify
    qmdb.hasher merkle.hasher.Standard.new qmdb.verify.leaf_ops
    merkle.proof.Proof.verify_range_inclusion_leaves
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
            (collect_take_map_one ops op' hone)
          simp only [core.iter.traits.iterator.Iterator.take.default, Std.bind_ok, hitems]
          let bslice : Slice bytes.bytes.Bytes := Slice.from [b] (by simp; scalar_tac)
          have hitems_len : items.deref.length = 1 := by simp [Slice.length, deref_val, hitv]
          have hbslice_len : bslice.length = 1 := by simp [bslice, Slice.length, Slice.from_val]
          have h1u : UScalar.cast UScalarTy.U64 1#usize = 1#u64 := by
            apply UScalar.eq_of_val_eq; simp
          have h1len : 1#u64 = UScalar.cast UScalarTy.U64 bslice.len := by
            apply UScalar.eq_of_val_eq
            have : bslice.len.val = 1 := by simpa [Slice.length] using hbslice_len
            simp [this]
          obtain ⟨x, hx, hxp⟩ := spec_exists
            (range_root_listed law (leafBytes_blanket bytes_as_ref) n ip s
              (UScalar.cast .U64 1#usize) bslice ds.deref)
          rw [h1u] at hx ⊢
          obtain ⟨x1, hx1, hx1eq⟩ := spec_exists (range_root_eq law (leafBytes_blanket bytes_as_ref)
            (AE1 := merkle.proof.WriteLeaf.Insts.Commonware_storageMerkleProofLeafBytes
              (opVarEncodeInst FI).WriteInst)
            n ip s items.deref bslice ds.deref
            (by rw [hitems_len, hbslice_len])
            (fun i h1 h2 => by
              have hi0 : i = 0 := by simp [Slice.length, deref_val, hitv] at h1; omega
              subst hi0
              have he1 : items.deref.val[0]'h1 = op' := by simp [deref_val, hitv]
              have he2 : bslice.val[0]'h2 = b := by simp [bslice, Slice.from_val]
              rw [he1, he2, elemF_bytes]
              exact writeLeaf_op_as_bytes (FI := FI) op fit op' hop b hb))
          have hxeq : x1 = x := Eq.mp ok.injEq (hx1eq.symm.trans hx)
          subst hxeq
          rw [hx1]; simp only [Std.bind_ok]
          obtain ⟨xr, xu⟩ := x1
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
            refine ⟨r, hx, ?_⟩
            · have hx' := hx
              rw [h1len] at hx'
              have hrd := range_root_one law (leafBytes_blanket bytes_as_ref) n ip s bslice ds.deref
                hbslice_len room r _ hx'
              have h0 : bslice.val[0]'(by simp [bslice, Slice.from_val]) = b := by
                simp [bslice, Slice.from_val]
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
  step with verify_ext_one.spec ret ext pa location ops_a.slice oa (b_post.mp ‹_›) o ba (by rcases oa with v | ⟨_ | m, f⟩ <;> simpa using o_post) (by exact ops_a_post) hba root rooma
  split
  · step with verify_ext_one.spec ret ext pb location ops_b.slice ob (b1_post.mp ‹_›) o1 bb (by rcases ob with v | ⟨_ | m, f⟩ <;> simpa using o1_post) (by exact ops_b_post) hbb root roomb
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
  step with verify_ext_one.spec ret ext pa la ops_a.slice oa (b2_post.mp ‹_›) o ba (by rcases oa with v | ⟨_ | m, f⟩ <;> simpa using o_post) (by exact ops_a_post) hba root rooma
  split
  · step with verify_ext_one.spec ret ext pb lb ops_b.slice ob (b3_post.mp ‹_›) o1 bb (by rcases ob with v | ⟨_ | m, f⟩ <;> simpa using o1_post) (by exact ops_b_post) hbb root roomb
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

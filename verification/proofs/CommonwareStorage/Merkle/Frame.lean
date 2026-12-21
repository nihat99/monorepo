module

public import CommonwareStorage.Gen.Funs
public import LawfulCheck.Slice
import all Aeneas.Data.List.List

/-! # The encoding of keyless operations

Specs of production's `keyless::operation::{variable,fixed}::{write_append,write_commit}` and
`storage/src/qmdb/formal/environment/harness.rs`, and proofs of `variable_injective` and
`fixed_injective` in `storage/src/qmdb/formal/claims.rs`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.qmdb.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof commonware_storage.qmdb.operation
open claims.terms environment.harness

/-! ## The encodings as lists -/

/-- A keyless operation, given by the encodings of its parts. -/
abbrev Op := claims.inputs.Operation

/-- Standard 7-bit LEB128 varint encoding of a natural number. -/
def encVarint (n : Nat) : List Std.U8 :=
  if n < 128 then
    [UScalar.ofNatCore (n % 256) (by simp [U8.size]; omega)]
  else
    UScalar.ofNatCore (n % 128 + 128) (by simp [U8.size]; omega) :: encVarint (n / 128)

/-- Big-endian 8-byte encoding of a `u64`. -/
def encBE (x : Std.U64) : List Std.U8 :=
  (core.num.U64.to_be_bytes x).val

/-- The variable encoding of a keyless operation. -/
def encV : Op → List Std.U8
  | .Append v => 4#u8 :: v.val
  | .Commit (some m) f => 0#u8 :: 1#u8 :: (m.val ++ encVarint f.val)
  | .Commit none f => 0#u8 :: 0#u8 :: encVarint f.val

/-- The fixed encoding of a keyless operation, for values of `n` bytes. -/
def encF (n : Nat) : Op → List Std.U8
  | .Append v => 4#u8 :: (v.val ++ List.replicate 9 0#u8)
  | .Commit (some m) f => 0#u8 :: 1#u8 :: (m.val ++ encBE f)
  | .Commit none f => 0#u8 :: 0#u8 :: (List.replicate n 0#u8 ++ encBE f)

/-- Every variable-size part of the operation has at most a quarter of `Usize.max` bytes. -/
def Fits : Op → Prop
  | .Append v => v.length ≤ Usize.max / 4
  | .Commit (some m) _ => m.length ≤ Usize.max / 4
  | .Commit none _ => True

/-- The parts of the operation have the sizes of the fixed encoding. -/
def FixedSizes (n : Nat) : Op → Prop
  | .Append v => v.length = n
  | .Commit (some m) _ => m.length = n
  | .Commit none _ => True

/-- Two commits carry metadata of which one is a prefix of the other. -/
def Conflict : Op → Op → Prop
  | .Commit (some x) _, .Commit (some y) _ => x.val <+: y.val ∨ y.val <+: x.val
  | _, _ => False

/-! ## Properties of varint and big-endian encodings -/

theorem encVarint_length_le_pow : ∀ k n : Nat, n < 128 ^ (k + 1) → (encVarint n).length ≤ k + 1
  | 0, n, h => by
    conv_lhs => unfold encVarint
    rw [ite_eq_left (by simp at h; omega)]
    simp
  | k + 1, n, h => by
    conv_lhs => unfold encVarint
    split
    · simp
    · simp only [List.length_cons]
      have hdiv : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.pow_succ'] at h
        exact Nat.div_lt_of_lt_mul h
      have ih := encVarint_length_le_pow k (n / 128) hdiv
      omega

theorem encVarint_length_le (x : Std.U64) : (encVarint x.val).length ≤ 10 := by
  apply encVarint_length_le_pow 9 x.val
  scalar_tac

theorem encVarint_inj (a : Nat) : ∀ b : Nat, encVarint a = encVarint b → a = b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b h
    unfold encVarint at h
    split at h <;> split at h
    · have hv := congrArg (fun l => (l.head?.map UScalar.val)) h
      simp at hv
      omega
    · have hv := congrArg (fun l => (l.head?.map UScalar.val)) h
      simp at hv
      omega
    · have hv := congrArg (fun l => (l.head?.map UScalar.val)) h
      simp at hv
      omega
    · simp only [List.cons.injEq] at h
      have hhead := congrArg UScalar.val h.1
      simp at hhead
      have hdiv : a / 128 = b / 128 := ih (a / 128) (by omega) (b / 128) h.2
      omega

theorem listN_cast_toList {α : Type _} {n m : Nat} (h : n = m) (l : Data.ListN.ListN α n) :
    (cast (congrArg (Data.ListN.ListN α) h) l).toList = l.toList := by
  subst h; rfl

theorem listN_toList_fromList {α : Type _} (l : List α) :
    (Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

theorem encBE_val (x : Std.U64) : encBE x = List.map (UScalar.mk (ty := .U8)) x.bv.toBEBytes := by
  unfold encBE core.num.U64.to_be_bytes
  simp only [Array.val, Array.from]
  rw [listN_cast_toList (by simp [BitVec.toBEBytes]), listN_toList_fromList]

theorem encBE_inj (a b : Std.U64) (h : encBE a = encBE b) : a = b := by
  rw [encBE_val, encBE_val] at h
  have hmap : a.bv.toBEBytes = b.bv.toBEBytes := by
    have h' := congrArg (List.map (fun (x : Std.U8) => x.bv)) h
    simpa [List.map_map] using h'
  have hle : a.bv.toLEBytes = b.bv.toLEBytes :=
    List.reverse_injective (by simpa [BitVec.toBEBytes] using hmap)
  have hnat : (BitVec.fromLEBytes a.bv.toLEBytes).toNat =
      (BitVec.fromLEBytes b.bv.toLEBytes).toNat := by
    rw [hle]
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.fromLEBytes_toLEBytes (by decide)] at hnat
  simp only [BitVec.toNat_cast] at hnat
  exact UScalar.eq_of_val_eq hnat

/-! ## Collecting bytes in `BytesMut` -/

@[step] theorem extend_from_slice.spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (room : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left_of_eq_true (eq_true room)]
  apply Std.WP.spec_bind (List.clone_spec (by
    intro x _; simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, liftFun1]))
  intro l hl
  simp [hl.1]

@[step] theorem vec_clone_u8.spec (v : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone Slice.clone
  apply Std.WP.spec_bind (Pₘ := fun s => s.val = v.val)
  · apply Std.WP.spec_bind (List.clone_spec (by
      intro x _; simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, liftFun1]))
    intro l hl
    simp only [Std.WP.spec_ok, Slice.from, Slice.val, listN_toList_fromList]
    exact hl.1
  · intro s hs
    simp only [Std.WP.spec_ok, alloc.vec.Vec.val]
    exact hs

@[step] theorem bytes_mut_new.spec :
    bytes.bytes_mut.BytesMut.new ⦃ r => r.data.val = [] ⦄ := by
  unfold bytes.bytes_mut.BytesMut.new
  simp [alloc.vec.Vec.new]

@[step] theorem bytes_mut_freeze.spec (b : bytes.bytes_mut.BytesMut) :
    bytes.bytes_mut.BytesMut.freeze b ⦃ r => r.data.val = b.data.val ⦄ := by
  unfold bytes.bytes_mut.BytesMut.freeze
  simp

@[step] theorem bytes_deref.spec (b : bytes.bytes.Bytes) :
    bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b ⦃ r => r.val = b.data.val ⦄ := by
  unfold bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
  simp [alloc.vec.Vec.deref]

@[step] theorem bytes_mut_extend_from_slice.spec (b : bytes.bytes_mut.BytesMut) (s : Slice Std.U8)
    (room : b.data.length + s.length ≤ Usize.max) :
    bytes.bytes_mut.BytesMut.extend_from_slice b s ⦃ r => r.data.val = b.data.val ++ s.val ⦄ := by
  unfold bytes.bytes_mut.BytesMut.extend_from_slice
  step*

@[step] theorem bytes_mut_put_slice.spec (b : bytes.bytes_mut.BytesMut) (s : Slice Std.U8)
    (room : b.data.length + s.length ≤ Usize.max) :
    bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_slice b s ⦃ r =>
      r.data.val = b.data.val ++ s.val ⦄ := by
  unfold bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_slice
  step*

@[step] theorem bytes_mut_put_u8.spec (b : bytes.bytes_mut.BytesMut) (x : Std.U8)
    (room : b.data.length < Usize.max) :
    bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_u8 b x ⦃ r =>
      r.data.val = b.data.val ++ [x] ⦄ := by
  unfold bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_u8
  step*

/-- Growing a list by `count` elements appends `count` copies of the filler. -/
theorem resize_grow (l : List Std.U8) (count : Nat) (x : Std.U8) :
    l.resize (l.length + count) x = l ++ List.replicate count x := by
  simp [List.resize]

theorem hcast_isize_max_val :
    (IScalar.hcast .Usize core.num.Isize.MAX).val = Usize.max / 2 := by
  have h1 : (IScalar.hcast .Usize core.num.Isize.MAX).val = Isize.max.toNat := by
    unfold IScalar.hcast
    change (BitVec.signExtend UScalarTy.Usize.numBits core.num.Isize.MAX.bv).toNat = _
    rw [BitVec.signExtend_eq_setWidth_of_le _ (by simp [UScalarTy.numBits, IScalarTy.numBits, Usize.numBits, Isize.numBits]),
      BitVec.toNat_setWidth]
    have hbv : core.num.Isize.MAX.bv.toNat = Isize.max.toNat := by
      unfold core.num.Isize.MAX IScalar.ofIntCore
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Isize.max, IScalar.max, Isize.numBits, IScalarTy.numBits, h]
    rw [hbv]
    have hlt2 : Isize.max.toNat < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Isize.max, IScalar.max, Isize.numBits, Usize.numBits, IScalarTy.numBits,
          UScalarTy.numBits, h]
    exact Nat.mod_eq_of_lt hlt2
  rw [h1]
  have : Isize.max = (Usize.max / 2 : Nat) := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, IScalar.max, UScalar.max, Isize.numBits, Usize.numBits,
        IScalarTy.numBits, UScalarTy.numBits, h]
  omega

@[step] theorem bytes_mut_put_bytes.spec (b : bytes.bytes_mut.BytesMut) (x : Std.U8)
    (cnt : Std.Usize) (room : b.data.length + cnt.val ≤ Usize.max / 2) :
    bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_bytes b x cnt ⦃ r =>
      r.data.val = b.data.val ++ List.replicate cnt.val x ⦄ := by
  unfold bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut.put_bytes
  have hmax : (IScalar.hcast .Usize core.num.Isize.MAX).val = Usize.max / 2 := hcast_isize_max_val
  have hlen : b.data.len.val = b.data.length := by simp [alloc.vec.Vec.len]
  step*
  simp_all [resize_grow]

/-! ## Spec of `commonware_codec::varint::write` on `u64` and `BytesMut` -/

theorem or_128_eq (k : Nat) (hk : k < 256) : k ||| 128 = k % 128 + 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi7 : i < 7
  · have h128 : Nat.testBit 128 i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hdiv : (k % 128 + 128) / 2 ^ i % 2 = k / 2 ^ i % 2 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [h128, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv]
  · by_cases hi7eq : i = 7
    · subst hi7eq
      have h128 : Nat.testBit 128 7 = true := by decide
      have hrhs : Nat.testBit (k % 128 + 128) 7 = true := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        have : (k % 128 + 128) / 2 ^ 7 = 1 := by omega
        rw [this]; decide
      simp [h128, hrhs]
    · have h2p : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ i)
      have hk0 : Nat.testBit k i = false := Nat.testBit_lt_two_pow (by omega)
      have h128 : Nat.testBit 128 i = false := Nat.testBit_lt_two_pow (by omega)
      have hrhs : Nat.testBit (k % 128 + 128) i = false := Nat.testBit_lt_two_pow (by omega)
      simp [hk0, h128, hrhs]

theorem cast_u8_or_128 (val : Std.U64) :
    (UScalar.cast .U8 val ||| 128#u8) =
      UScalar.ofNatCore (val.val % 128 + 128) (by simp [U8.size]; omega) := by
  apply UScalar.eq_of_val_eq
  change ((BitVec.setWidth 8 val.bv) ||| 128#8).toNat = val.val % 128 + 128
  rw [BitVec.toNat_or, BitVec.toNat_setWidth]
  have h8 : (128#8 : BitVec 8).toNat = 128 := by decide
  have hlt : val.bv.toNat % 2 ^ 8 < 256 := Nat.mod_lt val.bv.toNat (by omega)
  rw [h8, or_128_eq (val.bv.toNat % 2 ^ 8) hlt]
  change val.val % 256 % 128 + 128 = val.val % 128 + 128
  omega

theorem list_take_set_eq (l : List Std.U8) (i : Nat) (x : Std.U8) (hi : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact ih i (by simpa using hi)

theorem encVarint_lt_128 (val : Std.U64) (hv : val.val < 128) :
    encVarint val.val = [UScalar.cast .U8 val] := by
  conv_lhs => unfold encVarint
  rw [ite_eq_left hv]
  congr 1

theorem varint_write_loop.spec (buf : bytes.bytes_mut.BytesMut)
    (bytes1 : Array Std.U8 19#usize) (len : Std.Usize) (val : Std.U64)
    (hroom : len.val + (encVarint val.val).length ≤ 19) :
    commonware_codec.varint.write_loop U64.Insts.Commonware_codecVarintSealedUPrim
      bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut buf 128#u64 bytes1 false len val
      ⦃ res =>
        let (buf', bytes2, len', val') := res
        buf' = buf ∧
        val'.val < 128 ∧
        len'.val + 1 = len.val + (encVarint val.val).length ∧
        bytes2.val.take len'.val ++ [UScalar.cast .U8 val'] =
          bytes1.val.take len.val ++ encVarint val.val ⦄ := by
  unfold commonware_codec.varint.write_loop
  dsimp only [U64.Insts.Commonware_codecVarintSealedUPrim, core.cmp.PartialOrdU64,
    U64.Insts.Commonware_codecVarintSealedUPrim.as_u8,
    core.ops.bit.ShrAssignU64Usize, core.ops.bit.ShrAssignU64Usize.shr_assign,
    liftFun2, core.cmp.impls.PartialOrdU64.ge, lift]
  simp only [commonware_codec.varint.CONTINUATION_BIT_MASK,
    commonware_codec.varint.DATA_BITS_PER_BYTE,
    Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  split
  · rename_i hge
    have hv : 128 ≤ val.val := by simpa using hge
    have henc : encVarint val.val =
        UScalar.ofNatCore (val.val % 128 + 128) (by simp [U8.size]; omega) ::
          encVarint (val.val / 128) := by
      conv_lhs => unfold encVarint
      rw [ite_eq_right (by omega)]
    have hlen_lt : len.val < 19 := by
      rw [henc] at hroom
      simp only [List.length_cons] at hroom
      have hpos : 0 < (encVarint (val.val / 128)).length := by
        unfold encVarint; split <;> simp
      omega
    step as ⟨a, a_post⟩
    step as ⟨len2, len2_post⟩
    step as ⟨val1, val1_post⟩
    have hval1 : val1.val = val.val / 128 := by
      simp [val1_post, Nat.shiftRight_eq_div_pow]
    have hroom' : len2.val + (encVarint val1.val).length ≤ 19 := by
      rw [hval1]
      rw [henc] at hroom
      simp only [List.length_cons] at hroom
      omega
    step with varint_write_loop.spec buf a len2 val1 hroom' as ⟨res, res_post⟩
    rcases res with ⟨buf', bytes2, len', val'⟩
    simp only at res_post ⊢
    obtain ⟨rfl, hv', hlen', htake⟩ := res_post
    refine ⟨rfl, hv', ?_, ?_⟩
    · rw [henc]; simp only [List.length_cons]; rw [hval1] at hlen'; omega
    · rw [htake, a_post, len2_post, Array.set_val_eq,
        list_take_set_eq bytes1.val len.val _ (by simp [bytes1.property]; omega),
        List.append_assoc, List.singleton_append, cast_u8_or_128, hval1, henc]
  · rename_i hge
    have hv : val.val < 128 := by simpa using hge
    simp [encVarint_lt_128 val hv, hv]
termination_by val.val
decreasing_by omega

theorem div_ceil_64_7 : core.num.Usize.div_ceil 64#usize 7#usize = ok 10#usize := by
  unfold core.num.Usize.div_ceil UScalar.div_ceil
  rw [dite_eq_right (by decide)]
  congr 1

theorem array_index_rti {T : Type _} {N : Usize} (a : Std.Array T N)
    (r : core.ops.range.RangeToInclusive Usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToInclusiveUsizeSlice T)) a r =
    core.slice.index.SliceIndexRangeToInclusiveUsizeSlice.index r a.to_slice := rfl

@[step] theorem array_index_rti.step {T : Type _} {N : Usize} (a : Std.Array T N)
    (r : core.ops.range.RangeToInclusive Usize) (h : r.end.val < N.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToInclusiveUsizeSlice T)) a r
      ⦃ s => s.val = a.val.slice 0 (r.end.val + 1) ⦄ := by
  rw [array_index_rti]
  have hts : a.to_slice.length = N.val := by simp [Array.to_slice, Slice.length]
  step with core.slice.index.SliceIndexRangeToInclusiveUsizeSlice.index.step_spec r a.to_slice
    (by omega) as ⟨s, hs⟩
  simpa [Array.to_slice] using hs

@[step] theorem varint_write_u64.spec (val : Std.U64) (buf : bytes.bytes_mut.BytesMut)
    (room : buf.data.length + 10 ≤ Usize.max) :
    commonware_codec.varint.write U64.Insts.Commonware_codecVarintSealedUPrim
      bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut val buf
      ⦃ r => r.data.val = buf.data.val ++ encVarint val.val ⦄ := by
  unfold commonware_codec.varint.write
  dsimp only [U64.Insts.Commonware_codecVarintSealedUPrim.from_u8,
    U64.Insts.Commonware_codecVarintSealedUPrim.as_u8,
    core.cmp.PartialOrdU64, liftFun2, core.cmp.impls.PartialOrdU64.lt, lift]
  simp only [U64.Insts.Commonware_codecVarintSealedUPrim.BITS, core.mem.size_of_U64,
    commonware_codec.varint.BITS_PER_BYTE, commonware_codec.varint.DATA_BITS_PER_BYTE,
    commonware_codec.varint.CONTINUATION_BIT_MASK, Std.bind_ok]
  step as ⟨i, hi⟩
  have hi64 : i = 64#usize := by scalar_tac
  subst hi64
  have h64 : ¬ (64#usize ≤ 7#usize) := by decide
  rw [ite_eq_right h64]
  have hct : core.convert.num.FromU64U8.from 128#u8 = 128#u64 := by decide
  rw [hct]
  split
  · rename_i hlt
    have hv : val.val < 128 := by simpa using hlt
    rw [encVarint_lt_128 val hv]
    step*
  · rename_i hlt
    rw [div_ceil_64_7]
    simp only [Std.bind_ok]
    have hfl : ¬ (10#usize > (Array.to_slice (Array.repeat 19#usize 0#u8)).len) := by
      simp [Array.to_slice, Slice.len, Array.repeat]
    simp only [hfl, decide_false, ↓reduceIte, Std.bind_ok]
    have hlen10 := encVarint_length_le val
    step with varint_write_loop.spec buf (Array.repeat 19#usize 0#u8) 0#usize val (by simp; omega)
      as ⟨buf1, bytes2, len, val', hres⟩
    obtain ⟨rfl, hv', hlen', htake⟩ := hres
    simp only [List.take_zero, List.nil_append] at htake
    have hlen_lt : len.val < 19 := by omega
    step*
    have hslice : List.slice 0 (len.val + 1) bytes3.val = encVarint val.val := by
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      rw [bytes3_post, Array.set_val_eq,
        list_take_set_eq bytes2.val len.val _ (by simp [bytes2.property]; omega), htake]
    simp_all

/-! ## Codec `Write` specs for `U8`, `Bool`, `Option`, `Location`, `Raw`, `FixedRaw` -/

@[step] theorem u8_write.spec (x : Std.U8) (buf : bytes.bytes_mut.BytesMut)
    (room : buf.data.length < Usize.max) :
    U8.Insts.Commonware_codecCodecWrite.write bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut
      x buf ⦃ r => r.data.val = buf.data.val ++ [x] ⦄ := by
  unfold U8.Insts.Commonware_codecCodecWrite.write
  step*

@[step] theorem bool_write.spec (x : Bool) (buf : bytes.bytes_mut.BytesMut)
    (room : buf.data.length < Usize.max) :
    Bool.Insts.Commonware_codecCodecWrite.write bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut
      x buf ⦃ r => r.data.val = buf.data.val ++ [if x then 1#u8 else 0#u8] ⦄ := by
  unfold Bool.Insts.Commonware_codecCodecWrite.write
  cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> step*

@[step] theorem raw_write.spec (v : Raw) (buf : bytes.bytes_mut.BytesMut)
    (room : buf.data.length + v.length ≤ Usize.max) :
    Raw.Insts.Commonware_codecCodecWrite.write bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut
      v buf ⦃ r => r.data.val = buf.data.val ++ v.val ⦄ := by
  unfold Raw.Insts.Commonware_codecCodecWrite.write
  step*
  · simp [alloc.vec.Vec.deref]; omega
  · simp [r_post, alloc.vec.Vec.deref]

@[step] theorem fixed_raw_write.spec {S : Type _} (FL : FixedLen S)
    (v : alloc.vec.Vec Std.U8 × core.marker.PhantomData S)
    (buf : bytes.bytes_mut.BytesMut) (room : buf.data.length + v.1.length ≤ Usize.max) :
    FixedRaw.Insts.Commonware_codecCodecWrite.write FL
      bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut v buf
      ⦃ r => r.data.val = buf.data.val ++ v.1.val ⦄ := by
  unfold FixedRaw.Insts.Commonware_codecCodecWrite.write
  rcases v with ⟨v, pd⟩
  simp only []
  step*
  · simp [alloc.vec.Vec.deref]; omega
  · simp [r_post, alloc.vec.Vec.deref]

@[step] theorem location_write.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (loc : merkle.location.Location F) (buf : bytes.bytes_mut.BytesMut)
    (room : buf.data.length + 10 ≤ Usize.max) :
    merkle.location.Location.Insts.Commonware_codecCodecWrite.write FI
      bytes.bytes_mut.BytesMut.Insts.BytesBufBuf_mutBufMut loc buf
      ⦃ r => r.data.val = buf.data.val ++ encVarint loc.1.val ⦄ := by
  unfold merkle.location.Location.Insts.Commonware_codecCodecWrite.write
    commonware_codec.varint.UInt.Insts.Commonware_codecCodecWrite.write
  rcases loc with ⟨i, pd⟩
  simp only []
  step*

@[step] theorem location_new.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (loc : Std.U64) :
    merkle.location.Location.new FI loc ⦃ r => r.1 = loc ⦄ := by
  unfold merkle.location.Location.new merkle.location.Location
  simp

@[step] theorem location_as_u64.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (loc : merkle.location.Location F) :
    merkle.location.Location.as_u64 FI loc ⦃ r => r = loc.1 ⦄ := by
  unfold merkle.location.Location.as_u64
  rcases loc with ⟨i, pd⟩
  simp

/-! ## The harness encodings and terms -/

@[step] theorem part_fits.spec (v : Slice Std.U8) :
    part_fits v ⦃ r => (r = true ↔ v.length ≤ Usize.max / 4) ⦄ := by
  unfold part_fits
  step*

@[step] theorem fits.spec (op : Op) : fits op ⦃ r => (r = true ↔ Fits op) ⦄ := by
  unfold fits
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [] <;> step* <;>
    simp_all [Fits, alloc.vec.Vec.deref]

@[step] theorem fixed_sizes.spec (op : Op) (n : Std.Usize) :
    fixed_sizes op n ⦃ r => (r = true ↔ (n.val ≤ Usize.max / 4 ∧ FixedSizes n.val op)) ⦄ := by
  unfold fixed_sizes
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [] <;> step* <;>
    simp_all [FixedSizes, core.num.Usize.MAX] <;> scalar_tac

@[step] theorem is_commit.spec (op : Op) :
    is_commit op ⦃ r => (r = true ↔ ∃ m f, op = .Commit m f) ⦄ := by
  unfold is_commit
  rcases op with v | ⟨m, f⟩ <;> simp

@[step] theorem bytes_mut_with_capacity.spec (c : Std.Usize) :
    bytes.bytes_mut.BytesMut.with_capacity c ⦃ b => b.data.val = [] ⦄ := by
  unfold bytes.bytes_mut.BytesMut.with_capacity
  simp [alloc.vec.Vec.with_capacity]

@[step] theorem bytes_mut_len.spec (b : bytes.bytes_mut.BytesMut) :
    bytes.bytes_mut.BytesMut.len b ⦃ n => n.val = b.data.val.length ⦄ := by
  unfold bytes.bytes_mut.BytesMut.len
  simp [alloc.vec.Vec.len]

theorem encVarint_len_eq (n : Nat) :
    (encVarint n).length = if n = 0 then 1 else Nat.log 2 n / 7 + 1 := by
  by_cases h128 : n < 128
  · rw [encVarint_lt_128_len n h128]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlog : Nat.log 2 n < 7 := Nat.log_lt_of_lt_pow h0 (by omega)
      omega
  · have hpos : n ≠ 0 := by omega
    have hge : 128 ≤ n := by omega
    have hdiv : n / 128 ≠ 0 := by omega
    conv_lhs => unfold encVarint
    rw [ite_eq_right h128]
    simp only [List.length_cons, hpos, ↓reduceIte]
    rw [encVarint_len_eq (n / 128)]
    simp only [hdiv, ↓reduceIte]
    have hlog : Nat.log 2 n = Nat.log 2 (n / 128) + 7 := by
      have h1 : 1 < 2 := by omega
      have h2 : 2 ^ 7 ≤ n := by omega
      have := Nat.log_div_base (b := 2) (n := n)
      have h7 : ∀ k m, 2 ^ k ≤ m → Nat.log 2 m = Nat.log 2 (m / 2 ^ k) + k := by
        intro k
        induction k with
        | zero => intro m _; simp
        | succ k ih =>
          intro m hm
          have hm2 : 2 ≤ m := by
            have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hstep : Nat.log 2 m = Nat.log 2 (m / 2) + 1 := by
            rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
            constructor
            · have := Nat.pow_log_le_self 2 (show m / 2 ≠ 0 by omega)
              rw [Nat.pow_succ]; omega
            · have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m / 2)
              rw [Nat.pow_succ]; omega
          have hm' : 2 ^ k ≤ m / 2 := by rw [Nat.pow_succ] at hm; omega
          rw [hstep, ih (m / 2) hm', Nat.div_div_eq_div_mul, Nat.pow_succ]
          ring_nf
      exact h7 7 n h2
    omega
where
  encVarint_lt_128_len (n : Nat) (h : n < 128) : (encVarint n).length = 1 := by
    conv_lhs => unfold encVarint
    rw [ite_eq_left h]; rfl

@[step] theorem varint_size_u64.spec (v : Std.U64) :
    commonware_codec.varint.UInt.Insts.Commonware_codecCodecEncodeSize.encode_size
      U64.Insts.Commonware_codecVarintSealedUPrim v ⦃ n => n.val = (encVarint v.val).length ⦄ := by
  unfold commonware_codec.varint.UInt.Insts.Commonware_codecCodecEncodeSize.encode_size
    commonware_codec.varint.size
  dsimp only [U64.Insts.Commonware_codecVarintSealedUPrim]
  unfold U64.Insts.Commonware_codecVarintSealedUPrim.leading_zeros
    U64.Insts.Commonware_codecVarintSealedUPrim.BITS
  simp only [commonware_codec.varint.DATA_BITS_PER_BYTE, commonware_codec.varint.BITS_PER_BYTE,
    lift, Std.bind_ok]
  have hle : BitVec.leadingZeros v.bv ≤ 64 := by
    unfold BitVec.leadingZeros; split <;> omega
  have hlz : (core.num.U64.leading_zeros v).val = BitVec.leadingZeros v.bv := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros v.bv)).toNat = BitVec.leadingZeros v.bv
    rw [BitVec.toNat_ofNat]
    omega
  have hcast : (UScalar.cast .Usize (core.num.U64.leading_zeros v)).val = BitVec.leadingZeros v.bv := by
    rw [UScalar.cast_val_eq, hlz]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨i1, i1_post⟩
  step as ⟨data_bits, data_bits_post⟩
  step as ⟨i2, i2_post⟩
  simp only [Std.WP.spec_ok, core.cmp.impls.OrdUsize.max_val, encVarint_len_eq]
  have hv_bv : v.bv = 0 ↔ v.val = 0 := by
    constructor
    · intro h; change v.bv.toNat = 0; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; exact h
  have hbv_val : v.bv.toNat = v.val := rfl
  have h1u : (1#usize).val = 1 := rfl
  rw [h1u]
  unfold BitVec.leadingZeros at hcast
  by_cases h0 : v.val = 0
  · have hbv0 : v.bv = 0 := hv_bv.mpr h0
    simp only [h0, hbv0, ↓reduceIte] at hcast ⊢
    have hdb : data_bits.val = 0 := by omega
    have hi2 : i2.val = 0 := by
      rw [i2_post, hdb]; decide
    omega
  · have hbv0 : v.bv ≠ 0 := fun h => h0 (hv_bv.mp h)
    simp only [h0, hbv0, ↓reduceIte] at hcast ⊢
    rw [hbv_val] at hcast
    have hlog_lt : Nat.log 2 v.val < 64 := Nat.log_lt_of_lt_pow h0 (by have := v.hBounds; simpa [U64.size] using this)
    have hdb : data_bits.val = Nat.log 2 v.val + 1 := by omega
    have hceil : ∀ k, k ≤ 64 → (k ⌈/⌉ 7) = (k + 6) / 7 := by decide
    have hi2 : i2.val = (Nat.log 2 v.val + 1 + 6) / 7 := by
      rw [i2_post, hdb, hceil _ (by omega)]
    omega

@[step] theorem variable_op.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (op : Op) :
    variable_op FI op ⦃ r =>
      match op with
      | .Append v => r = .Append v
      | .Commit none f => r = .Commit none (f, ())
      | .Commit (some m) f => r = .Commit (some m) (f, ()) ⦄ := by
  unfold variable_op
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [] <;> step*
  · congr 1; exact (alloc.vec.Vec.eq_iff _ _).mpr v1_post
  · rcases l with ⟨l1, ⟨⟩⟩; simp_all
  · rcases l with ⟨l1, ⟨⟩⟩
    have hv : v = m := (alloc.vec.Vec.eq_iff _ _).mpr v_post
    subst hv; subst f_post; rfl

abbrev rawVarValueInst :=
  qmdb.value.VariableValue.Blanket
    (commonware_codec.codec.CodecShared.Blanket
      (commonware_codec.codec.Codec.Blanket
        (commonware_codec.codec.Encode.Blanket Raw.Insts.Commonware_codecCodecWrite
          Raw.Insts.Commonware_codecCodecEncodeSize)
        (commonware_codec.codec.Decode.Blanket Raw.Insts.Commonware_codecCodecReadTuple)))
    Raw.Insts.CoreCloneClone

abbrev opVarEncodeInst {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT) :=
  commonware_codec.codec.Encode.Blanket
    (qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite FI
      (qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec
        rawVarValueInst))
    (qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecEncodeSize FI rawVarValueInst)

@[step] theorem operation_encode_variable.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (op : Op) (fit : Fits op) :
    let op_val : qmdb.keyless.operation.Operation F Raw := match op with
      | .Append v => .Append v
      | .Commit none f => .Commit none (f, ())
      | .Commit (some m) f => .Commit (some m) (f, ())
    (opVarEncodeInst FI).encode op_val ⦃ r => r.data.val = encV op ⦄ := by
  dsimp only [opVarEncodeInst, rawVarValueInst, commonware_codec.codec.Encode.Blanket,
    qmdb.value.VariableValue.Blanket, commonware_codec.codec.CodecShared.Blanket,
    commonware_codec.codec.Codec.Blanket]
  unfold qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecEncodeSize.encode_size
    qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite.write
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec.write_operation
    qmdb.keyless.operation.variable.write_append
    qmdb.keyless.operation.variable.write_commit qmdb.operation.write_commit_variable
    qmdb.operation.commit_variable_payload_size
    core.option.Option.Insts.Commonware_codecCodecWrite.write
    core.option.Option.Insts.Commonware_codecCodecEncodeSize.encode_size
    merkle.location.Location.Insts.Commonware_codecCodecEncodeSize.encode_size
    merkle.location.Location.Insts.Commonware_codecCodecWrite.write
    commonware_codec.varint.UInt.Insts.Commonware_codecCodecWrite.write
    Raw.Insts.Commonware_codecCodecEncodeSize.encode_size
  have hvarlen : ∀ (f : Std.U64), (encVarint f.val).length ≤ 10 := by
    intro f
    rw [encVarint_len_eq]
    by_cases h0 : f.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have : Nat.log 2 f.val < 64 := Nat.log_lt_of_lt_pow h0 (by have := f.hBounds; simpa [U64.size] using this)
      omega
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;>
    simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      core.option.Option.as_ref, core.option.Option.map_or,
      commonware_codec.types.primitives.EncodeSizeOption.encode_size.closure.Insts.CoreOpsFunctionFnOnceTupleShared0TUsize.call_once,
      Raw.Insts.Commonware_codecCodecEncodeSize.encode_size,
      APPEND_CONTEXT, COMMIT_CONTEXT, Std.bind_ok]
  · step*
    split
    · step*; simp_all [encV]
    · exfalso; apply ‹¬_ = _›; apply UScalar.eq_of_val_eq; simp_all; omega
  · have := hvarlen f
    step*
    split
    · step*; simp_all [encV]
    · exfalso; apply ‹¬_ = _›; apply UScalar.eq_of_val_eq; simp_all; omega
  · have := hvarlen f
    step*
    · simp_all [alloc.vec.Vec.length]; scalar_tac
    · split
      · step*; simp_all [encV]
      · exfalso; apply ‹¬_ = _›; apply UScalar.eq_of_val_eq; simp_all; omega

@[step] theorem variable.spec {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (op : Op) (fit : Fits op) :
    «variable» FI op ⦃ r => r.data.val = encV op ⦄ := by
  unfold «variable» variable_op
    qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite.write
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec
    qmdb.value.VariableEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodec.write_operation
    qmdb.keyless.operation.variable.write_append
    qmdb.keyless.operation.variable.write_commit qmdb.operation.write_commit_variable
    core.option.Option.Insts.Commonware_codecCodecWrite.write
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;>
    simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      APPEND_CONTEXT, COMMIT_CONTEXT, Std.bind_ok] <;>
    step* <;> simp_all [encV, alloc.vec.Vec.length]; scalar_tac

@[step] theorem fixed.spec {F S PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (FL : FixedLen S) (n : Std.Usize) (hsize : FL.SIZE = ok n)
    (op : Op) (fit : Fits op) (fn : n.val ≤ Usize.max / 4) :
    fixed FI FL op ⦃ r => r.data.val = encF n.val op ⦄ := by
  unfold fixed
    qmdb.keyless.operation.Operation.Insts.Commonware_codecCodecWrite.write
    qmdb.value.FixedEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodecTupleVTuple
    qmdb.value.FixedEncoding.Insts.Commonware_storageQmdbKeylessOperationOperationCodecTupleVTuple.write_operation
    qmdb.keyless.operation.fixed.write_append
    qmdb.keyless.operation.fixed.write_commit qmdb.operation.write_commit_fixed
    qmdb.keyless.operation.fixed.op_size qmdb.operation.commit_fixed_operation_size
  dsimp only [FixedRaw.Insts.Commonware_codecCodecFixedSize,
    qmdb.value.FixedValue.Blanket,
    commonware_codec.codec.CodecFixedShared.Blanket,
    commonware_codec.codec.CodecFixed.Blanket,
    commonware_codec.codec.Codec.Blanket,
    commonware_codec.codec.Encode.Blanket]
  unfold FixedRaw.Insts.Commonware_codecCodecFixedSize.SIZE
    U64.Insts.Commonware_codecCodecFixedSize.SIZE
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;>
    simp only [hsize, APPEND_CONTEXT, COMMIT_CONTEXT, core.mem.size_of_U64, Std.bind_ok]
  · step*
    have h9 : 2 + n.val + 7 - n.val = 9 := by omega
    simp_all [encF]
  · step*
    simp_all [encF, encBE_val, Array.to_slice, show 1 + n.val = n.val + 1 by omega,
      List.replicate_succ]
  · step*
    · scalar_tac
    · simp_all [encF, encBE_val, Array.to_slice]

/-! ## Injectivity of the encodings, as lists -/

theorem vec_eq_iff (a b : alloc.vec.Vec Std.U8) : a = b ↔ a.val = b.val :=
  alloc.vec.Vec.eq_iff a b

theorem encV_inj (a b : Op) (h : encV a = encV b) : a = b ∨ Conflict a b := by
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;>
    simp [encV, Conflict, vec_eq_iff] at h ⊢
  · exact h
  · exact UScalar.eq_of_val_eq (encVarint_inj fa.val fb.val h)
  · right
    rcases List.append_eq_append_iff.mp h with ⟨t, hb, -⟩ | ⟨t, ha, -⟩
    · exact Or.inl ⟨t, hb.symm⟩
    · exact Or.inr ⟨t, ha.symm⟩

theorem encF_inj (n : Nat) (a b : Op) (sa : FixedSizes n a) (sb : FixedSizes n b)
    (h : encF n a = encF n b) : a = b := by
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;>
    simp [encF, FixedSizes, vec_eq_iff] at h sa sb ⊢
  · exact h
  · exact encBE_inj fa fb h
  · obtain ⟨hm, hf⟩ := List.append_inj h (by rw [sa, sb])
    exact ⟨hm, encBE_inj fa fb hf⟩

/-! ## Comparing bytes -/

/-- `bytes_eq` decides equality. -/
@[step] theorem bytes_eq.spec (a b : Slice Std.U8) :
    bytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold bytes_eq
  exact LawfulCheck.slice_eq_u8.spec a b

theorem is_prefix_loop.spec (a b : Slice Std.U8) (i : Std.Usize) (len : a.length ≤ b.length)
    (le : i.val ≤ a.length) (prefix_eq : a.val.take i.val = b.val.take i.val) :
    is_prefix_loop a b i ⦃ r => (r = true ↔ a.val <+: b.val) ⦄ := by
  unfold is_prefix_loop
  step*
  · simp only [Bool.false_eq_true, false_iff]
    intro hp
    have lt : i.val < a.val.length := by scalar_tac
    have := hp.getElem lt
    have differ : ¬i2 = i3 := by simpa using ‹(i2 != i3) = true›
    exact differ (by rw [i2_post, i3_post, this])
  · have same : i2 = i3 := UScalar.eq_of_val_eq (by simpa using ‹¬(i2 != i3) = true›)
    have lt : i.val < a.val.length := by scalar_tac
    have ltb : i.val < b.val.length := by scalar_tac
    rw [i4_post, List.take_add_one, List.take_add_one, prefix_eq]
    simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem ltb, ← i2_post, ← i3_post,
      same]
  · have done : a.length ≤ i.val := by scalar_tac
    rw [List.take_of_length_le done] at prefix_eq
    simp only [true_iff]
    rw [List.prefix_iff_eq_take, prefix_eq]
    congr 1
    scalar_tac
termination_by a.length - i.val
decreasing_by scalar_decr_tac

/-- `is_prefix` decides whether one list is a prefix of the other. -/
@[step] theorem is_prefix.spec (a b : Slice Std.U8) :
    is_prefix a b ⦃ r => (r = true ↔ a.val <+: b.val) ⦄ := by
  unfold is_prefix
  simp only []
  split
  · simp only [Std.WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.length_le
    scalar_tac
  · exact is_prefix_loop.spec a b 0#usize (by scalar_tac) (by simp) (by simp)

theorem slice_eq_iff (a b : Slice Std.U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, Slice.ext a b⟩

theorem deref_eq_iff (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.deref a = alloc.vec.Vec.deref b ↔ a = b := by
  rw [slice_eq_iff, vec_eq_iff]
  simp [alloc.vec.Vec.deref]

/-- `same_operation` decides equality. -/
@[step] theorem same_operation.spec (a b : Op) :
    same_operation a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold same_operation
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;> simp only [] <;>
    (try step*) <;> simp_all [deref_eq_iff, core.cmp.impls.PartialEqU64.eq, lift]

/-- `prefix_conflict` decides whether two commits carry metadata of which one is a prefix of
the other. -/
@[step] theorem prefix_conflict.spec (a b : Op) :
    prefix_conflict a b ⦃ r => (r = true ↔ Conflict a b) ⦄ := by
  unfold prefix_conflict
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;> simp only [] <;>
    (try step*) <;> simp_all [Conflict, alloc.vec.Vec.deref]

/-! ## The claims -/

theorem variable_injective_true {F PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (input : claims.inputs.VariableInjective) :
    claims.variable_injective FI input ⦃ r => r = true ⦄ := by
  obtain ⟨oa, ob⟩ := input
  unfold claims.variable_injective
  dsimp only
  step*
  have h : encV oa = encV ob := by
    have := congrArg Slice.val (b5_post.mp (by assumption))
    simpa [s_post, s1_post, b3_post, b4_post] using this
  rcases encV_inj oa ob h with same | conflict
  all_goals simp_all

theorem fixed_injective_true {F S PT NT PHT : Type _} (FI : merkle.Family F PT NT PHT)
    (FL : FixedLen S) (input : claims.inputs.FixedInjective) (hsize : ∃ n, FL.SIZE = ok n) :
    claims.fixed_injective FI FL input ⦃ r => r = true ⦄ := by
  obtain ⟨oa, ob⟩ := input
  obtain ⟨n, hn⟩ := hsize
  unfold claims.fixed_injective
  dsimp only
  rw [hn]
  simp only [Std.bind_ok]
  step*
  by_cases hb7 : b7 = true
  · exfalso
    have h : encF n.val oa = encF n.val ob := by
      have := congrArg Slice.val (b7_post.mp hb7)
      simpa [s_post, s1_post, b5_post, b6_post] using this
    have := encF_inj n.val oa ob (by simp_all) (by simp_all) h
    exact ‹¬b4 = true› (b4_post.mpr this)
  · simp_all

end commonware_storage.qmdb.formal

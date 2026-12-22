module

public import CommonwareStorage.Merkle.Surface
public import CommonwareStorage.Merkle.MultiWitness

/-! # The positions `multi_proof_positions` selects

At a leaf count at which `FamilyNodes::peaks` lists peaks that tile the leaves, production's
`multi_proof_positions` of `proof.rs` returns, for strictly ascending locations inside the leaves,
a permutation of the positions of the nodes `peakReadsN` lists, sorted: exactly the witnesses
`multi_root` reads (`multi_proof_positions.reads`). The walk over the peaks follows the run of
the iterator of peaks that `FamilyNodes::peaks` accepts (`TraceL`), and `collect_multi_siblings`
lists the positions of `readsMN` (`collect_multi_siblings.reads`). Checked; nothing here is
trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.surface
open commonware_storage.merkle.proof

local notation "NI" => merkle.proof.FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes
local notation "NX" FI:max =>
  core.iter.traits.iterator.Iterator.next
    (merkle.Family.coreitertraitsiteratorIteratorSelf_peaks_tyPairPositionU32Inst FI)

set_option allowUnsafeReducibility true in
attribute [local reducible] merkle.location.Location merkle.position.Position

variable {F H D E PT NT PHT : Type _}
variable {FI : merkle.Family F PT NT PHT} {HI : merkle.hasher.Hasher H F D PT NT PHT}

/-! ## The peaks the iterator yields -/

/-- The run of the iterator of peaks `it` of `FI` yields the positions and heights of `peaks`, in
order, and then ends. -/
inductive TraceL (FI : merkle.Family F PT NT PHT) : PT → List element.Peak → Prop
  | done {it it' : PT} : (NX FI) it = ok (none, it') → TraceL FI it []
  | step {it it' : PT} {p : merkle.position.Position F} {h : Std.U32} {pk : element.Peak}
      {rest : List element.Peak} :
      (NX FI) it = ok (some (p, h), it') → pk.position = p.1 → pk.height = h →
      TraceL FI it' rest → TraceL FI it (pk :: rest)

/-- A list of peaks that the loop of `FamilyNodes::peaks` returns extends the list it started
with by the peaks the iterator yields. -/
theorem peaks_loop.spec_list (next : ∀ it, ∃ v, (NX FI) it = ok v) :
    ∀ (m : Nat) (it : PT) (start : Std.U64) (peaks : alloc.vec.Vec element.Peak),
      peaks.length + m = 64 →
      FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks_loop FI it start peaks
        ⦃ o => ∀ l, o = some l → ∃ rest, l.val = peaks.val ++ rest ∧ TraceL FI it rest ⦄ := by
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
      exact TraceL.done ho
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
      exact TraceL.done ho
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
        · obtain ⟨rest, h1, h2⟩ := o_post _ ‹_›
          refine ⟨_ :: rest, ?_,
            TraceL.step (pk := { position := i1, height := h, start := start }) ho ?_ rfl h2⟩
          · rw [h1, peaks1_post]; simp
          · simp only
            rw [i1_post]


section Walk

variable (ret : Returns FI HI)
include ret

/-- A leaf count at which `FamilyNodes::peaks` lists peaks gives the run of the iterator of peaks
that yields them. -/
theorem peaks_some_list (nodes : merkle.proof.FamilyNodes F H) (v : Std.U64)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI nodes v =
      ok (some l))
    (size : merkle.position.Position F)
    (hs : FI.location_to_position (v, ()) = ok size)
    (it : PT) (hit : FI.peaks size = ok it) : TraceL FI it l.val := by
  unfold FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks at hp
  obtain ⟨r, hr, hrp⟩ := spec_exists (position_try_from.spec ret (v, ()))
  rw [location_new_eq, Std.bind_ok, hr] at hp
  cases r with
  | Err e => simp at hp
  | Ok s' =>
  simp only at hrp
  rw [hs] at hrp
  simp only [Std.Result.ok.injEq] at hrp
  subst hrp
  simp only [Std.bind_ok, core.result.Result.ok_Ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch_some, hit] at hp
  have h := peaks_loop.spec_list ret.next 64 it 0#u64 (alloc.vec.Vec.new _) (by simp)
  rw [hp, Std.WP.spec_ok] at h
  obtain ⟨rest, h1, h2⟩ := h l rfl
  simpa [h1] using h2

omit ret in
/-- `childrenN` over `FamilyNodes` is the family's `children`. -/
theorem childrenN_family (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (p : merkle.position.Position F) (h : Std.U32) (lp rp : merkle.position.Position F)
    (hc : FI.children p h = ok (lp, rp)) : childrenN law p.1 h.val = (lp.1, rp.1) := by
  rw [childrenN_eq]
  have e := children_eq law p.1 h
  obtain ⟨i, u⟩ := p
  simp only [FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes,
    FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.children,
    merkle.position.Position.new, merkle.position.Position.Insts.CoreOpsDerefDerefU64.deref,
    merkle.position.Position, Std.bind_ok] at e
  rw [show ((i, ()) : merkle.position.Position F) = (i, u) from rfl, hc] at e
  obtain ⟨a, _⟩ := lp
  obtain ⟨b, _⟩ := rp
  simp at e
  simpa using e.symm

omit ret in
/-- `Subtree::children` of a subtree of height `n + 1` whose leaves end by `u64::MAX`: the
family's children, two subtrees of height `n` that split its leaves. -/
theorem subtree_children.full (t : merkle.proof.Subtree F) (n : Nat)
    (hh : t.height.val = n + 1) (h64 : n + 1 < 64)
    (hs : t.leaf_start.1.val + 2 ^ (n + 1) ≤ Std.U64.max) (lp rp : merkle.position.Position F)
    (hc : FI.children t.pos t.height = ok (lp, rp)) :
    merkle.proof.Subtree.children FI t ⦃ l r =>
      l.pos = lp ∧ r.pos = rp ∧ l.height.val = n ∧ r.height.val = n ∧
      l.leaf_start.1.val = t.leaf_start.1.val ∧
      r.leaf_start.1.val = t.leaf_start.1.val + 2 ^ n ⦄ := by
  unfold merkle.proof.Subtree.children
  rw [hc]
  simp only [Std.bind_ok]
  step*

omit ret in
/-- On a strictly ascending list, the locations of `lo..hi` below `b` are those before the
partition point `splitN`. -/
theorem takeWhile_splitN (L : List Std.U64) (s : Sorted L) (lo hi b : Nat) (le : lo ≤ hi)
    (hl : hi ≤ L.length) (locs : List (merkle.location.Location F))
    (hlocs : locs.map (fun x => x.1) = (L.drop lo).take (hi - lo)) :
    (locs.takeWhile (fun x => decide (x.1.val < b))).length = splitN L lo hi b - lo := by
  have hlen : locs.length = hi - lo := by
    have := congrArg List.length hlocs
    simp only [List.length_map, List.length_take, List.length_drop] at this
    omega
  have hget : ∀ k (hk : k < locs.length), (locs[k]'hk).1 = L[lo + k]'(by omega) := by
    intro k hk
    have e := congrArg (fun l => l[k]?) hlocs
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at e
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at e
    simp only [Option.map_some, show k < hi - lo from by omega, ite_true, Option.some.injEq] at e
    exact e
  have bd := splitN_bounds L lo hi b le
  have P := splitN_part L s lo hi b le hl
  apply List.length_takeWhile_eq_of_getElem _ _ _ (by omega)
  · intro k hk hk'
    simp only [hget, decide_eq_true_eq]
    exact P.1 (lo + k) (by omega) (by omega) (by omega)
  · intro k hk hk'
    simp only [hget, decide_eq_false_iff_not, not_lt]
    exact P.2 (lo + k) (by omega) (by omega) (by omega)


/-- `collect_multi_siblings` of the subtree `t` of height `n`, given the selected locations
`lo..hi` of the strictly ascending `L`, which it holds, appends the positions of the nodes
`readsMN` lists. -/
theorem collect_multi_siblings.reads (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (el : Nat → Slice Std.U8) (L : List Std.U64) (sL : Sorted L) :
    ∀ (n : Nat) (t : merkle.proof.Subtree F) (locs : Slice (merkle.location.Location F))
      (out : alloc.vec.Vec (merkle.position.Position F)) (lo hi : Nat),
      t.height.val = n → n < 64 → t.leaf_start.1.val + 2 ^ n ≤ Std.U64.max →
      locs.val.map (fun x => x.1) = (L.drop lo).take (hi - lo) → lo < hi → hi ≤ L.length →
      (∀ j (hj : j < L.length), lo ≤ j → j < hi →
        t.leaf_start.1.val ≤ (L[j]'hj).val ∧ (L[j]'hj).val < t.leaf_start.1.val + 2 ^ n) →
      out.length + n * (hi - lo) ≤ Std.Usize.max →
      merkle.proof.Subtree.collect_multi_siblings_by FI (locIdFn FI) t locs () out ⦃ out' =>
        out'.val.map (fun x => x.1) = out.val.map (fun x => x.1) ++
          (readsMN law el L t.pos.1 n t.leaf_start.1.val lo hi).map Prod.fst ⦄ := by
  intro n
  induction n with
  | zero =>
    intro t locs out lo hi hh _ _ _ _ _ _ _
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : t.height = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using hh
    simp [this, readsMN]
  | succ n ih =>
    intro t locs out lo hi hh h64 hs hlocs hlh hhi hin hout
    rw [merkle.proof.Subtree.collect_multi_siblings_by]
    have : ¬ t.height = 0#u32 := fun e => by rw [e] at hh; simp at hh
    simp only [this, ite_false]
    obtain ⟨⟨lp, rp⟩, hc⟩ := ret.children t.pos t.height
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hlen : locs.val.length = hi - lo := by
      have := congrArg List.length hlocs
      simp only [List.length_map, List.length_take, List.length_drop] at this
      omega
    have hget : ∀ k (hk : k < locs.val.length), (locs.val[k]'hk).1 = L[lo + k]'(by omega) := by
      intro k hk
      have e := congrArg (fun l => l[k]?) hlocs
      simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at e
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at e
      simp only [Option.map_some, show k < hi - lo from by omega, ite_true,
        Option.some.injEq] at e
      exact e
    have hch := childrenN_family hasher law t.pos t.height lp rp hc
    rw [hh] at hch
    obtain ⟨⟨left, right⟩, hlr, hlrp⟩ := spec_exists (subtree_children.full t n hh h64 hs lp rp hc)
    obtain ⟨hlp, hrp, hlh', hrh', hls, hrs⟩ := hlrp
    rw [hlr, Std.bind_ok]
    have bd := splitN_bounds L lo hi (t.leaf_start.1.val + 2 ^ n) (by omega)
    have P := splitN_part L sL lo hi (t.leaf_start.1.val + 2 ^ n) (by omega) hhi
    generalize hm : splitN L lo hi (t.leaf_start.1.val + 2 ^ n) = m at bd P
    step with core.slice.Slice.partition_point.spec
      (merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        FI (locIdFn FI)) locs ((), right.leaf_start) (fun x => decide (x.1.val < right.leaf_start.1.val))
      (by
        intro x _
        simp only [merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
          merkle.proof.Subtree.collect_multi_siblings_by.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
          locIdFn,
          merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
          merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
          location_lt_eq, Std.bind_ok]; rfl)
      (by
        intro i j hi' hj hij hp
        simp only [decide_eq_true_eq] at hp ⊢
        have e1 := hget i hi'
        have e2 := hget j hj
        have := sL (lo + i) (lo + j) (by omega) (by simp only [Slice.length] at hj; omega)
        rw [e1]
        rw [e2] at hp
        omega) as ⟨ i, hi1, hi2 ⟩
    have hiv : i.val = m - lo := by
      rw [hi1, takeWhile_splitN L sL lo hi _ (by omega) hhi locs.val hlocs, hrs, hm]
    step with core.slice.Slice.split_at.spec locs i (by omega) as ⟨ ll, rl, hll1, hrl1, hll, hrl ⟩
    have hllm : ll.val.map (fun x => x.1) = (L.drop lo).take (m - lo) := by
      rw [hll, List.map_take, hlocs, List.take_take, hiv]
      congr 1; omega
    have hrlm : rl.val.map (fun x => x.1) = (L.drop m).take (hi - m) := by
      rw [hrl, List.map_drop, hlocs, List.drop_take, List.drop_drop, hiv,
        show lo + (m - lo) = m by omega, show hi - lo - (m - lo) = hi - m by omega]
    have k1 : n * (m - lo) + n * (hi - m) = n * (hi - lo) := by
      rw [← Nat.mul_add]; congr 1; omega
    have k2 : (n + 1) * (hi - lo) = n * (hi - lo) + (hi - lo) := by ring
    have k3 : n * (m - lo) ≤ n * (hi - lo) := Nat.mul_le_mul_left _ (by omega)
    have k4 : n * (hi - m) ≤ n * (hi - lo) := Nat.mul_le_mul_left _ (by omega)
    have hread : readsMN law el L t.pos.1 (n + 1) t.leaf_start.1.val lo hi =
        (if lo < m then readsMN law el L lp.1 n t.leaf_start.1.val lo m else []) ++
        (if m < hi then (lp.1, treeN law el lp.1 n t.leaf_start.1.val) ::
          readsMN law el L rp.1 n (t.leaf_start.1.val + 2 ^ n) m hi else []) ++
        (if lo < m then [(rp.1, treeN law el rp.1 n (t.leaf_start.1.val + 2 ^ n))] else []) := by
      rw [readsMN, hch, hm]
    rw [hread]
    have inL : ∀ j (hj : j < L.length), lo ≤ j → j < m →
        left.leaf_start.1.val ≤ (L[j]'hj).val ∧
          (L[j]'hj).val < left.leaf_start.1.val + 2 ^ n := by
      intro j hj h1 h2
      have a := P.1 j hj h1 (by omega)
      have b := hin j hj h1 (by omega)
      rw [hls]; omega
    have inR : ∀ j (hj : j < L.length), m ≤ j → j < hi →
        right.leaf_start.1.val ≤ (L[j]'hj).val ∧
          (L[j]'hj).val < right.leaf_start.1.val + 2 ^ n := by
      intro j hj h1 h2
      have a := P.2 j hj h1 h2
      have b := hin j hj (by omega) h2
      rw [hrs]; omega
    have hsl : left.leaf_start.1.val + 2 ^ n ≤ Std.U64.max := by
      calc left.leaf_start.1.val + 2 ^ n = t.leaf_start.1.val + 2 ^ n := by rw [hls]
        _ ≤ t.leaf_start.1.val + 2 ^ (n + 1) := by rw [hpow]; omega
        _ ≤ Std.U64.max := hs
    have hsr : right.leaf_start.1.val + 2 ^ n ≤ Std.U64.max := by
      rw [hrs, Nat.add_assoc, ← hpow]; exact hs
    have r1 := readsMN_length law el L n left.pos.1 left.leaf_start.1.val lo m
    have r2 := readsMN_length law el L n right.pos.1 right.leaf_start.1.val m hi
    generalize hRL : readsMN law el L left.pos.1 n left.leaf_start.1.val lo m = RL at r1
    generalize hRR : readsMN law el L right.pos.1 n right.leaf_start.1.val m hi = RR at r2
    generalize hA : n * (m - lo) = A at k1 k3 r1
    generalize hB : n * (hi - m) = B at k1 k4 r2
    generalize hC : n * (hi - lo) = C at k1 k2 k3 k4
    generalize hC' : (n + 1) * (hi - lo) = C' at k2 hout
    step with core.slice.Slice.is_empty_spec ll as ⟨ b, hb ⟩
    by_cases h1 : lo < m
    · have hb' : b = false := by
        have hb2 : (b = true) ↔ ll.length = 0 := by rw [hb]
        cases b
        · rfl
        · exact absurd (hb2.mp rfl) (by simp only [Slice.length] at *; omega)
      subst hb'
      simp only [Bool.false_eq_true, ite_false, h1, ite_true]
      step with ih left ll out lo m hlh' (by omega) hsl hllm h1 (by omega) inL
        (by rw [hA]; have := r1 h1; simp only [alloc.vec.Vec.length] at *; omega) as ⟨ out1, ho1 ⟩
      have hl1 := congrArg List.length ho1
      simp only [List.length_map, List.length_append] at hl1
      rw [hRL] at hl1
      have r1' := r1 h1
      step with core.slice.Slice.is_empty_spec rl as ⟨ b1, hb1 ⟩
      by_cases h2 : m < hi
      · have hb1' : b1 = false := by
          have hb2 : (b1 = true) ↔ rl.length = 0 := by rw [hb1]
          cases b1
          · rfl
          · exact absurd (hb2.mp rfl) (by simp only [Slice.length] at *; omega)
        subst hb1'
        simp only [Bool.false_eq_true, ite_false, h2, ite_true]
        have hp1 : out1.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at *; omega
        step as ⟨ out3, ho3 ⟩
        have hl3 : out3.val.length = out1.val.length + 1 := by rw [ho3]; simp
        have ho3' : out3.val.map (fun x => x.1) = out1.val.map (fun x => x.1) ++ [lp.1] := by
          rw [ho3]; simp [hlp]
        have r2' := r2 h2
        step with ih right rl out3 m hi hrh' (by omega) hsr hrlm h2 hhi inR
          (by rw [hB]; simp only [alloc.vec.Vec.length] at *; omega) as ⟨ out2, ho2 ⟩
        have hl2 := congrArg List.length ho2
        simp only [List.length_map, List.length_append] at hl2
        rw [hRR] at hl2
        have hp2 : out2.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at *; omega
        step as ⟨ out4, ho4 ⟩
        rw [ho4, List.map_append, ho2, ho3', ho1, hlp, hrp, hls, hrs]
        simp
      · have hb1' : b1 = true := by
          have hb2 : (b1 = true) ↔ rl.length = 0 := by rw [hb1]
          cases b1
          · exact absurd (hb2.mpr (by simp only [Slice.length] at *; omega)) (by simp)
          · rfl
        subst hb1'
        simp only [ite_true, h2, ite_false]
        have hp1 : out1.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at *; omega
        step as ⟨ out4, ho4 ⟩
        rw [ho4, List.map_append, ho1, hlp, hrp, hls]
        simp
    · have hb' : b = true := by
        have hb2 : (b = true) ↔ ll.length = 0 := by rw [hb]
        cases b
        · exact absurd (hb2.mpr (by simp only [Slice.length] at *; omega)) (by simp)
        · rfl
      subst hb'
      simp only [ite_true, h1, ite_false]
      have h2 : m < hi := by omega
      step with core.slice.Slice.is_empty_spec rl as ⟨ b1, hb1 ⟩
      have hb1' : b1 = false := by
        have hb2 : (b1 = true) ↔ rl.length = 0 := by rw [hb1]
        cases b1
        · rfl
        · exact absurd (hb2.mp rfl) (by simp only [Slice.length] at *; omega)
      subst hb1'
      simp only [Bool.false_eq_true, ite_false, h2, ite_true]
      have hp0 : out.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at *; omega
      step as ⟨ out3, ho3 ⟩
      have hl3 : out3.val.length = out.val.length + 1 := by rw [ho3]; simp
      have r2' := r2 h2
      step with ih right rl out3 m hi hrh' (by omega) hsr hrlm h2 hhi inR
        (by rw [hB]; simp only [alloc.vec.Vec.length] at *; omega) as ⟨ out2, ho2 ⟩
      rw [ho2, ho3, hlp, hrp, hrs]
      simp


/-- The walk of `multi_proof_positions` over the peaks the iterator yields, given the selected
locations of the strictly ascending `L` from `lo` on, which lie in those peaks, appends the
positions of the nodes `peakReadsN` lists. -/
theorem multi_proof_positions_loop.reads (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (el : Nat → Slice Std.U8) (L : List Std.U64) (sL : Sorted L) (leaves : Nat)
    (locations : Slice (merkle.location.Location F))
    (hL : locations.val.map (fun x => x.1) = L) (hLne : L.length ≠ 0) {it : PT}
    {peaks : List element.Peak}
    (tr : TraceL FI it peaks) :
    ∀ (positions : alloc.vec.Vec (merkle.position.Position F))
      (remaining : Slice (merkle.location.Location F)) (leaf_start : merkle.location.Location F)
      (lo : Nat),
      ValidFrom peaks leaf_start.1.val leaves →
      remaining.val.map (fun x => x.1) = L.drop lo → lo ≤ L.length →
      (∀ j (hj : j < L.length), lo ≤ j →
        leaf_start.1.val ≤ (L[j]'hj).val ∧ (L[j]'hj).val < leaves) →
      positions.length + 63 * (L.length - lo) + peaks.length ≤ Std.Usize.max →
      merkle.proof.multi_proof_positions_by_loop0_loop0 FI (locIdFn FI) it locations () positions remaining
        leaf_start ⦃ r => r.val.map (fun x => x.1) = positions.val.map (fun x => x.1) ++
          (peakReadsN law el L peaks lo).map Prod.fst ⦄ := by
  induction tr with
  | done ho =>
    intro positions remaining leaf_start lo _ _ _ _ _
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp [ho, peakReadsN]
  | @step it it' p h pk rest ho hpos hh tr ih =>
    intro positions remaining leaf_start lo hv hrem hlo hin hroom
    simp only [List.length_cons] at hroom
    rw [merkle.proof.multi_proof_positions_by_loop0_loop0]
    simp only [ho, Std.bind_ok]
    simp only [ValidFrom] at hv
    obtain ⟨hst, hh64, hfit, hv'⟩ := hv
    rw [hh] at hh64 hfit hv'
    have hpos2 : 0 < 2 ^ h.val := Nat.two_pow_pos _
    have hlenL : locations.val.length = L.length := by rw [← hL]; simp
    have hremlen : remaining.val.length = L.length - lo := by
      have := congrArg List.length hrem; simp at this; omega
    have hget : ∀ k (hk : k < remaining.val.length),
        (remaining.val[k]'hk).1 = L[lo + k]'(by omega) := by
      intro k hk
      have e := congrArg (fun l => l[k]?) hrem
      simp only [List.getElem?_map, List.getElem?_drop] at e
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at e
      simpa using e
    step with subtree_leaf_end.spec { pos := p, height := h, leaf_start } hh64 (by simp only; omega)
      as ⟨ ls1, hls1 ⟩
    have bd := splitN_bounds L lo L.length (leaf_start.1.val + 2 ^ h.val) hlo
    have P := splitN_part L sL lo L.length (leaf_start.1.val + 2 ^ h.val) hlo (le_refl _)
    generalize hm : splitN L lo L.length (leaf_start.1.val + 2 ^ h.val) = m at bd P
    step with core.slice.Slice.partition_point.spec
      (merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool
        FI (locIdFn FI)) remaining ((), ls1) (fun x => decide (x.1.val < ls1.1.val))
      (by
        intro x _
        simp only [merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool,
          merkle.proof.multi_proof_positions_by.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,
          locIdFn,
          merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
          merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
          location_lt_eq, Std.bind_ok]; rfl)
      (by
        intro i j hi' hj hij hp
        simp only [decide_eq_true_eq] at hp ⊢
        have e1 := hget i hi'
        have e2 := hget j hj
        have := sL (lo + i) (lo + j) (by omega) (by simp only [Slice.length] at hj; omega)
        rw [e1]
        rw [e2] at hp
        omega) as ⟨ i, hi1, hi2 ⟩
    have hiv : i.val = m - lo := by
      rw [hi1, takeWhile_splitN L sL lo L.length _ hlo (le_refl _) remaining.val
        (by rw [hrem, List.take_of_length_le (by simp)]), hls1, hm]
    step with core.slice.Slice.split_at.spec remaining i (by omega)
      as ⟨ sel, rst, hsel1, hrst1, hsel, hrst ⟩
    have hselm : sel.val.map (fun x => x.1) = (L.drop lo).take (m - lo) := by
      rw [hsel, List.map_take, hrem, hiv]
    have hrstm : rst.val.map (fun x => x.1) = L.drop m := by
      rw [hrst, List.map_drop, hrem, List.drop_drop, hiv, show lo + (m - lo) = m by omega]
    have hsellen : sel.length = m - lo := by rw [hsel1, hiv]
    have hread : peakReadsN law el L (pk :: rest) lo =
        (if lo < m then readsMN law el L p.1 h.val leaf_start.1.val lo m else []) ++
        (if m - lo ≠ L.length then [(p.1, peakDigestN law el pk)] else []) ++
        peakReadsN law el L rest m := by
      rw [peakReadsN, hpos, hh, hst, hm]
    rw [hread]
    have r1 := readsMN_length law el L h.val p.1 leaf_start.1.val lo m
    have k1 : h.val * (m - lo) ≤ 63 * (m - lo) := Nat.mul_le_mul_right _ (by omega)
    generalize hRL : readsMN law el L p.1 h.val leaf_start.1.val lo m = RL at r1
    generalize hA : h.val * (m - lo) = A at r1 k1
    have hin' : ∀ j (hj : j < L.length), m ≤ j →
        ls1.1.val ≤ (L[j]'hj).val ∧ (L[j]'hj).val < leaves := by
      intro j hj h1
      have a := P.2 j hj h1 hj
      have b := hin j hj (by omega) 
      rw [hls1]; omega
    step with core.slice.Slice.is_empty_spec sel as ⟨ b, hb ⟩
    have hb2 : (b = true) ↔ sel.length = 0 := by rw [hb]
    by_cases h1 : lo < m
    · have hb' : b = false := by
        cases b
        · rfl
        · exact absurd (hb2.mp rfl) (by omega)
      subst hb'
      simp only [Bool.false_eq_true, ite_false, h1, ite_true]
      step with collect_multi_siblings.reads ret hasher law el L sL h.val
        { pos := p, height := h, leaf_start } sel positions lo m rfl hh64 (by simp only; omega)
        hselm h1 bd.2
        (fun j hj h2 h3 => by
          simp only
          have a := P.1 j hj h2 h3
          have b := hin j hj h2
          omega)
        (by rw [hA]; omega) as ⟨ pos1, hp1 ⟩
      rw [hRL] at hp1
      have hl1 := congrArg List.length hp1
      simp only [List.length_map, List.length_append] at hl1
      by_cases h2 : m - lo ≠ L.length
      · have hne : (sel.len != locations.len) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro e
          have := congrArg UScalar.val e
          simp only [Slice.length] at hsellen hlenL
          scalar_tac
        simp only [hne, ite_true, h2, ite_true]
        have hp1' : pos1.length < Std.Usize.max := by simp only [alloc.vec.Vec.length] at *; omega
        step as ⟨ pos2, hp2 ⟩
        have hl2 : pos2.val.length = pos1.val.length + 1 := by rw [hp2]; simp
        step with ih pos2 rst ls1 m (by rw [hls1]; exact hv') hrstm bd.2 hin'
          (by simp only [alloc.vec.Vec.length] at *; omega) as ⟨ r, hr ⟩
        rw [hr, hp2, List.map_append, hp1]
        simp [h2]
      · have hne : (sel.len != locations.len) = false := by
          simp only [bne_eq_false_iff_eq]
          apply UScalar.eq_of_val_eq
          simp only [Slice.length] at hsellen hlenL
          scalar_tac
        simp only [hne, Bool.false_eq_true, ite_false, h2, ite_false]
        step with ih pos1 rst ls1 m (by rw [hls1]; exact hv') hrstm bd.2 hin'
          (by simp only [alloc.vec.Vec.length] at *; omega) as ⟨ r, hr ⟩
        rw [hr, hp1]
        simp
    · have hb' : b = true := by
        cases b
        · exact absurd (hb2.mpr (by omega)) (by simp)
        · rfl
      subst hb'
      simp only [ite_true, h1, ite_false]
      have hm' : m = lo := by omega
      have h2 : m - lo ≠ L.length := by omega
      have hne : (sel.len != locations.len) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro e
        have := congrArg UScalar.val e
        simp only [Slice.length] at hsellen hlenL
        scalar_tac
      simp only [hne, ite_true, h2, ite_true]
      have hp0 : positions.length < Std.Usize.max := by omega
      step as ⟨ pos2, hp2 ⟩
      have hl2 : pos2.val.length = positions.val.length + 1 := by rw [hp2]; simp
      step with ih pos2 rst ls1 m (by rw [hls1]; exact hv') hrstm bd.2 hin'
        (by simp only [alloc.vec.Vec.length] at *; omega) as ⟨ r, hr ⟩
      rw [hr, hp2]
      simp [h2]


/-- A leaf count at which `FamilyNodes::peaks` lists peaks is valid, and `Position::try_from`
gives its size. -/
theorem peaks_some_size (nodes : merkle.proof.FamilyNodes F H) (v : Std.U64)
    (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI nodes v =
      ok (some l)) :
    ∃ mx s, FI.MAX_LEAVES = ok mx ∧ v.val ≤ mx.1.val ∧ FI.location_to_position (v, ()) = ok s ∧
      merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from FI (v, ()) =
        ok (.Ok s) := by
  obtain ⟨mx, hm⟩ := ret.max_leaves
  obtain ⟨s, hs⟩ := ret.location_to_position (v, ())
  by_cases hv : v.val ≤ mx.1.val
  · refine ⟨mx, s, hm, hv, hs, ?_⟩
    unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
      merkle.location.Location.is_valid
    simp [hm, location_as_u64_eq, hs, hv]
  · exfalso
    have htf : merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from FI (v, ()) =
        ok (.Err (merkle.Error.LocationOverflow (v, ()))) := by
      unfold merkle.position.Position.Insts.CoreConvertTryFromLocationError.try_from
        merkle.location.Location.is_valid
      simp [hm, location_as_u64_eq, hv]
    unfold FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks at hp
    rw [location_new_eq, Std.bind_ok, htf] at hp
    simp at hp

omit ret in
theorem location_eq_eq (a b : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq FI a b = ok (decide (a.1 = b.1)) := by
  obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
  simp [merkle.location.Location.Insts.CoreCmpPartialEqLocation.eq]

omit ret in
/-- The bounds check of `multi_proof_positions_by` accepts a location below a valid leaf count. -/
theorem check_bounds_ok
    (c : merkle.proof.multi_proof_positions_by.closure F (merkle.location.Location F)
      (merkle.proof.multi_proof_positions.closure F PT NT PHT) PT NT PHT)
    (l : merkle.location.Location F) (mx : merkle.location.Location F)
    (hm : FI.MAX_LEAVES = ok mx) (h1 : l.1.val + 1 ≤ c.1.val) (h2 : c.1.val ≤ mx.1.val) :
    merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
      FI (locIdFn FI) c l = ok (.Ok ()) := by
  unfold merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
    merkle.location.Location.checked_add
  obtain ⟨i, u⟩ := l
  simp only [hm, location_as_u64_eq, Std.bind_ok, lift]
  have hs := U64.checked_add_bv_spec i 1#u64
  cases hc : i.checked_add 1#u64 with
  | none =>
    rw [hc] at hs
    simp only at hs h1
    have : c.1.val ≤ U64.max := by scalar_tac
    simp at hs
    omega
  | some v =>
    rw [hc] at hs
    obtain ⟨_, hv, _⟩ := hs
    simp only at h1
    have hv1 : v.val ≤ mx.1.val := by simp at hv; omega
    have hv2 : ¬ (c.1.val < v.val) := by simp at hv; omega
    simp [hc, hv1, hv2, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      merkle.location.Location.new, location_gt_eq]


/-- The end of `multi_proof_positions`: the walk over the peaks, then the sort. -/
theorem positions_tail.reads (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (el : Nat → Slice Std.U8) (locations : Slice (merkle.location.Location F)) (L : List Std.U64)
    (hL : locations.val.map (fun x => x.1) = L) (sL : Sorted L) (hLne : L.length ≠ 0)
    (leaves : Nat) (l : List element.Peak) (it : PT) (trl : TraceL FI it l)
    (hvalid : ValidFrom l 0 leaves) (hsmall : l.length ≤ 64)
    (hin : ∀ j (hj : j < L.length), (L[j]'hj).val < leaves)
    (hmax : 63 * L.length + 64 ≤ Std.Usize.max)
    (leaf_start : merkle.location.Location F) (hls : leaf_start.1 = 0#u64) :
    (do
      let positions ← merkle.proof.multi_proof_positions_by_loop0_loop0 FI (locIdFn FI) it locations ()
        (alloc.vec.Vec.new (merkle.position.Position F)) locations leaf_start
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut positions)
      let s1 ← core.slice.Slice.sort_unstable (merkle.position.Position.Insts.CoreCmpOrd FI) s
      ok (core.result.Result.Ok (E := merkle.Error F) (deref_mut_back s1))) ⦃ r =>
        ∃ ps, r = .Ok ps ∧
          (ps.val.map (fun x => x.1)).Perm ((peakReadsN law el L l 0).map Prod.fst) ∧
          (ps.val.map (fun x => x.1)).Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  have hlen : locations.val.length = L.length := by rw [← hL]; simp
  step with multi_proof_positions_loop.reads ret hasher law el L sL leaves locations hL hLne trl
    (alloc.vec.Vec.new _) locations leaf_start 0 (by rw [hls]; exact hvalid)
    (by rw [hL]; rfl) (by omega)
    (fun j hj _ => ⟨by rw [hls]; simp, hin j hj⟩) (by simp [alloc.vec.Vec.length]; omega)
    as ⟨ ps0, hps0 ⟩
  simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
  step with core.slice.Slice.sort_unstable.spec _ (fun x : merkle.position.Position F => x.1.val)
    _ (fun a _ b _ => position_lt_eq a b) as ⟨ s1, hperm, hsort ⟩
  refine ⟨_, rfl, ?_, ?_⟩
  · have := hperm.map (fun x => x.1)
    have e0 : (alloc.vec.Vec.new (merkle.position.Position F)).slice.val = [] := rfl
    simp only [alloc.vec.Vec.val, e0, List.map_nil, List.nil_append] at hps0 this ⊢
    rw [hps0] at this
    exact this
  · simpa [List.pairwise_map, alloc.vec.Vec.val] using hsort

/-- The check of the locations of `multi_proof_positions` accepts strictly ascending locations
inside a valid leaf count, and the walk over the peaks follows. -/
theorem multi_proof_positions_loop0.reads (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (el : Nat → Slice Std.U8) (leaves : merkle.location.Location F)
    (locations : Slice (merkle.location.Location F)) (size : merkle.position.Position F)
    (l : List element.Peak) (mx : merkle.location.Location F) (hm : FI.MAX_LEAVES = ok mx)
    (hlm : leaves.1.val ≤ mx.1.val) (tr : ∀ it, FI.peaks size = ok it → TraceL FI it l)
    (hvalid : ValidFrom l 0 leaves.1.val) (hsmall : l.length ≤ 64)
    (hmax : 63 * locations.length + 64 ≤ Std.Usize.max) (hne : locations.length ≠ 0)
    (hasc : AscFrom (locations.val.map (fun x => x.1)) 0)
    (hin : ∀ x ∈ locations.val, x.1.val < leaves.1.val) :
    ∀ (n : Nat) (iter : core.slice.iter.Iter (merkle.location.Location F))
      (previous : merkle.location.Location F), iter.slice.length - iter.i = n →
      AscFrom (iter.slice.val.map (fun x => x.1)) iter.i →
      (∀ (h : iter.i < iter.slice.val.length),
        previous.1.val < (iter.slice.val[iter.i]'h).1.val) →
      (∀ x ∈ iter.slice.val, x.1.val < leaves.1.val) →
      merkle.proof.multi_proof_positions_by_loop0 FI (locIdFn FI) iter leaves locations () size previous ⦃ r =>
        ∃ ps, r = .Ok ps ∧
          (ps.val.map (fun x => x.1)).Perm
            ((peakReadsN law el (locations.val.map (fun x => x.1)) l 0).map Prod.fst) ∧
          (ps.val.map (fun x => x.1)).Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  have sL := sorted_of_asc _ hasc
  have hLlen : (locations.val.map (fun x => x.1)).length = locations.length := by simp
  intro n
  induction n with
  | zero =>
    intro iter previous hn _ _ _
    have hnone : (iter.slice.val)[iter.i]? = none := by
      rw [List.getElem?_eq_none]; simp only [Slice.length] at hn; omega
    rw [merkle.proof.multi_proof_positions_by_loop0]
    step with core.slice.iter.IteratorSliceIter.next.spec iter as ⟨ o, iter1, ho, _, _ ⟩
    rw [ho, hnone]
    simp only
    step as ⟨ leaf_start, hls ⟩
    step as ⟨ iter2, hit ⟩
    exact positions_tail.reads ret hasher law el locations _ rfl sL
      (by rw [List.length_map]; exact hne)
      leaves.1.val l iter2 (tr _ hit) hvalid hsmall
      (fun j hj => by
        have := hin (locations.val[j]'(by simpa using hj)) (List.getElem_mem _)
        simpa using this)
      (by simp only [List.length_map]; exact hmax) leaf_start (by
        apply UScalar.eq_of_val_eq; simp [hls])
  | succ n ih =>
    intro iter previous hn hasc' hprev hin'
    have hlt : iter.i < iter.slice.val.length := by simp only [Slice.length] at hn; omega
    rw [merkle.proof.multi_proof_positions_by_loop0]
    step with core.slice.iter.IteratorSliceIter.next.spec iter as ⟨ o, iter1, ho, hs1, hi1 ⟩
    rw [ho, List.getElem?_eq_getElem hlt]
    simp only [locIdFn,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
      Std.bind_ok]
    have hp := hprev hlt
    have hmem := hin' _ (List.getElem_mem hlt)
    rw [location_eq_eq, location_lt_eq]
    simp only [Std.bind_ok, show ¬ ((iter.slice.val[iter.i]'hlt).1 = previous.1) from
      fun e => by rw [e] at hp; omega, decide_false, Bool.false_eq_true, ite_false,
      show ¬ ((iter.slice.val[iter.i]'hlt).1.val < previous.1.val) by omega]
    rw [check_bounds_ok _ _ mx hm (by omega) hlm]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hi1' : iter1.i = iter.i + 1 := by rw [hi1]; simp [Slice.length, hlt]
    apply ih iter1 _ (by rw [hs1, hi1']; simp only [Slice.length] at hn ⊢; omega)
    · rw [hs1, hi1']
      intro j hj hij
      exact hasc' j hj (by omega)
    · simp only [hs1, hi1']
      intro h
      have := hasc' iter.i (by simpa using h) (le_refl _)
      simpa using this
    · rw [hs1]; exact hin'

/-- `multi_proof_positions` of strictly ascending locations inside a leaf count at which
`FamilyNodes::peaks` lists peaks that tile the leaves: the positions of the nodes `peakReadsN`
lists, sorted. -/
theorem multi_proof_positions.reads (hasher : H) {A : core.convert.AsRef D (Slice Std.U8)}
    (law : Lawful (NI FI HI) A ({ hasher, family := () } : merkle.proof.FamilyNodes F H))
    (el : Nat → Slice Std.U8) (leaves : merkle.location.Location F)
    (locations : Slice (merkle.location.Location F)) (l : alloc.vec.Vec element.Peak)
    (hp : FamilyNodes.Insts.Commonware_storageMerkleProofElementNodes.peaks FI HI
      { hasher, family := () } leaves.1 = ok (some l))
    (hvalid : ValidFrom l.val 0 leaves.1.val) (hsmall : l.length ≤ 64)
    (hn : locations.length < Std.Usize.max / 64) (hne : locations.length ≠ 0)
    (hasc : AscFrom (locations.val.map (fun x => x.1)) 0)
    (hin : ∀ x ∈ locations.val, x.1.val < leaves.1.val) :
    merkle.proof.multi_proof_positions FI leaves locations ⦃ r =>
      ∃ ps, r = .Ok ps ∧
        (ps.val.map (fun x => x.1)).Perm
          ((peakReadsN law el (locations.val.map (fun x => x.1)) l.val 0).map Prod.fst) ∧
        (ps.val.map (fun x => x.1)).Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  have hmax : 63 * locations.length + 64 ≤ Std.Usize.max := by omega
  obtain ⟨mx, size, hm, hlm, hsz, htf⟩ := peaks_some_size ret _ leaves.1 l hp
  obtain ⟨v, u⟩ := leaves
  unfold merkle.proof.multi_proof_positions merkle.proof.multi_proof_positions_by
  step with core.slice.Slice.split_first.spec locations as ⟨ o, ho1, ho2 ⟩
  cases o with
  | none =>
    have := ho1.mp rfl
    simp [Slice.length, this] at hne
  | some p =>
    obtain ⟨first, rest⟩ := p
    obtain ⟨hl, hlen⟩ := ho2 first rest rfl
    have hf := hin first (by rw [hl]; simp)
    have hu : ((v, u) : merkle.location.Location F) = (v, ()) := rfl
    rw [hu] at hlm hf ⊢
    simp only [locIdFn,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation,
      merkle.proof.multi_proof_positions.closure.Insts.CoreOpsFunctionFnTupleShared0LocationLocation.call,
      Std.bind_ok]
    have hcb := check_bounds_ok (v, ()) first mx hm (by simpa using hf) hlm
    step with (show merkle.proof.multi_proof_positions_by.closure.Insts.CoreOpsFunctionFnTupleLocationResultTupleError.call
      FI (locIdFn FI) (v, ()) first ⦃ r => r = .Ok () ⦄ by rw [hcb]; simp) as ⟨ r, hr ⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, htf]
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      Std.bind_ok]
    have hlv : locations.val = first :: rest.val := hl
    have hascr : AscFrom (rest.val.map (fun x => x.1)) 0 := by
      intro j hj _
      have := hasc (j + 1) (by rw [hlv]; simpa using hj) (by omega)
      simpa [hlv] using this
    refine multi_proof_positions_loop0.reads ret hasher law el (v, ()) locations size l.val mx hm hlm
      (fun it hit => peaks_some_list ret _ v l hp size hsz it hit) hvalid hsmall hmax hne hasc hin
      rest.length ({ slice := rest, i := 0 } : core.slice.iter.Iter _) first (by simp)
      (by simpa using hascr) ?_ ?_
    · intro h
      have := hasc 0 (by rw [hlv]; simpa using h) (le_refl _)
      simpa [hlv] using this
    · intro x hx
      exact hin x (by rw [hlv]; exact List.mem_cons_of_mem _ hx)

end Walk

end commonware_storage.merkle.formal.surface

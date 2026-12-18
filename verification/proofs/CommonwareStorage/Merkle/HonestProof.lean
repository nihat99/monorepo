module

public import CommonwareStorage.Merkle.MultiComplete

/-! # The honest range proof

The digests of the honest proof of the locations `[s, e)`, laid out as `range.rs` reads them
(`proofDigests`): the accumulator of the peaks before the range that fold, the other peaks before
it, the peaks after it listed individually, the bag of the rest, and the sibling digests of the
overlapping peaks in left-first depth-first order (`sibsN`), all honest digests (`treeN`).
`RangeProver.lean` shows that production's prover lays out these digests, and `RangeHonest.lean`
that production's `range_root` rebuilds the honest root from them. Checked; nothing here is
trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.range_complete
open commonware_storage.merkle.proof
open commonware_storage.merkle.formal

variable {N D : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-- The peak's leaves all lie before location `s`. -/
def IsBefore (s : Nat) (pk : element.Peak) : Bool :=
  decide (pk.start.val + 2 ^ pk.height.val ≤ s)

/-- The peak overlaps the locations `[s, e)`. -/
def IsOver (s e : Nat) (pk : element.Peak) : Bool :=
  !IsBefore s pk && decide (pk.start.val < e)

/-- The peak's leaves all lie at or after location `e`, and not before `s`. -/
def IsAfter (s e : Nat) (pk : element.Peak) : Bool :=
  !IsBefore s pk && decide (e ≤ pk.start.val)

variable (law : Lawful H A nodes)

/-- The subtrees, within the subtree at `p` with `2 ^ n` leaves from location `f`, that a range
proof of the locations `[s, e)` holds one sibling digest for, in left-first depth-first order:
each as its position, height and first location. -/
noncomputable def sibsN (s e : Nat) : Std.U64 → Nat → Nat → List (Std.U64 × Nat × Nat)
  | p, 0, f => if e ≤ f ∨ f + 1 ≤ s then [(p, 0, f)] else []
  | p, n + 1, f =>
    if e ≤ f ∨ f + 2 ^ (n + 1) ≤ s then [(p, n + 1, f)]
    else if s ≤ f ∧ f + 2 ^ (n + 1) ≤ e then []
    else sibsN s e (childrenN law p (n + 1)).1 n f ++
      sibsN s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)

/-- A nonempty list folded oldest first, as `fold_from` folds it; `none` if it is empty. -/
noncomputable def foldList : List D → Option D
  | [] => none
  | x :: xs => some (xs.foldl (foldF law) x)

/-- A nonempty list bagged from the newest to the oldest, as `bag_back` bags it; `none` if it
is empty. -/
noncomputable def bagList : List D → Option D
  | [] => none
  | [x] => some x
  | x :: y :: zs => (bagList (y :: zs)).map (foldF law x)

/-- The digests of the honest proof of the locations `[s, e)` in the structure with the peaks
`peaks` whose leaf at each location `i` holds `el i`, for a proof that commits `I` peaks as
inactive. -/
noncomputable def proofDigests (el : Nat → Slice Std.U8) (s e I : Nat)
    (peaks : List element.Peak) : List D :=
  let B := peaks.filter (IsBefore s)
  let O := peaks.filter (IsOver s e)
  let A := peaks.filter (IsAfter s e)
  let fc := if backwardF law then min I B.length else B.length
  let ic := if backwardF law then min (I - (B.length + O.length)) A.length else A.length
  let pd := peakDigestN law el
  (foldList law ((B.take fc).map pd)).toList ++ (B.drop fc).map pd ++ (A.take ic).map pd ++
    (bagList law ((A.drop ic).map pd)).toList ++
    O.flatMap (fun pk => (sibsN law s e pk.position pk.height.val pk.start.val).map
      (fun t => treeN law el t.1 t.2.1 t.2.2))

end commonware_storage.merkle.formal.range_complete

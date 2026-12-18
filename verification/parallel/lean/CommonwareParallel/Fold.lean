import CommonwareVerification.Check
import CommonwareParallel.Gen.Funs

/-! # The sequential fold is a fold tree

Proves `sequential_fold_is_fold_tree` of `parallel/src/formal/claims.rs`, which runs production's
public `Strategy::fold` of `Sequential` (`parallel/src/lib.rs`). `fold_loop_eq` states what
production's loop returns over a slice: the left fold of the remaining items into the accumulator.
`segment_end_prefix` states that the left fold of the first `n` items from the identity is a
segment that ends at `n`. The claim follows from the two. Checked; nothing here is trusted. Like
`Check.lean`, which it imports, this file is not a module. -/

namespace parallel_fold
open Aeneas Aeneas.Std Result
open commonware_parallel formal.claims.terms

/-- A program that satisfies a postcondition returns a value that satisfies it. -/
theorem returns_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

/-- The term that folding `items` into `acc`, one after the other, builds. -/
def folded (acc : Term) (items : List Std.U64) : Term := items.foldl Term.Fold acc

/-- No fold of items into a term that `reduce_op` did not return is one that it returned. -/
theorem folded_ne_reduce (items : List Std.U64) : ∀ (acc : Term),
    (∀ a b, acc ≠ Term.Reduce a b) → ∀ a b, folded acc items ≠ Term.Reduce a b := by
  induction items with
  | nil => intro acc h; simpa [folded] using h
  | cons x xs ih =>
    intro acc _
    simp only [folded, List.foldl_cons]
    exact ih (Term.Fold acc x) (by intro a b; simp)

/-- Production's loop over a slice returns the left fold of the items that remain. -/
theorem fold_loop_eq (s : Slice Std.U64) : ∀ (n i : Nat) (acc : Term),
    s.val.length - i = n →
    Sequential.Insts.Commonware_parallelStrategy.fold_loop
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.traits.iterator.IteratorSliceIter Std.U64))
      P.Insts.CoreOpsFunctionFnPairTermShared0U64Term ⟨s, i⟩ formal.claims.terms.fold acc
    = .ok (folded acc (s.val.drop i)) := by
  intro n
  induction n with
  | zero =>
    intro i acc h
    rw [Sequential.Insts.Commonware_parallelStrategy.fold_loop]
    have hi : ¬ i < s.val.length := by omega
    have hd : s.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [core.slice.iter.IteratorSliceIter.next, hi, hd, folded]
  | succ n ih =>
    intro i acc h
    rw [Sequential.Insts.Commonware_parallelStrategy.fold_loop]
    have hi : i < s.val.length := by omega
    have hd : s.val.drop i = s.val[i] :: s.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    simp [core.slice.iter.IteratorSliceIter.next, hi,
      P.Insts.CoreOpsFunctionFnPairTermShared0U64Term.call, formal.claims.terms.fold]
    rw [ih (i + 1) _ (by omega)]
    simp only [folded]
    rw [hd]
    rfl

/-- The left fold of the first `n` items from the identity is a segment that ends at `n`. -/
theorem segment_end_prefix (s : Slice Std.U64) : ∀ (n : Nat), n ≤ s.val.length →
    ∃ e : Std.Usize, e.val = n ∧
      segment_end (folded Term.Identity (s.val.take n)) s 0#usize = .ok (some e) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨0#usize, by simp, ?_⟩
    unfold formal.claims.terms.segment_end
    simp [folded]
  | succ n ih =>
    intro hn
    obtain ⟨e, he, hs⟩ := ih (by omega)
    have ht : s.val.take (n + 1) = s.val.take n ++ [s.val[n]] := by
      simp [List.take_add_one]
    rw [ht]
    simp only [folded, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold formal.claims.terms.segment_end
    simp only [folded] at hs
    have hlt : e.val < s.val.length := by omega
    have hidx : s.index_usize e = .ok (s.val[n]) := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, he, List.getElem?_eq_getElem hn]
    obtain ⟨e1, he1, hv⟩ := returns_of_spec (UScalar.add_spec (x := e) (y := 1#usize) (by scalar_tac))
    refine ⟨e1, by scalar_tac, ?_⟩
    simp [hs, hlt, hidx, he1]

/-- A term that `reduce_op` did not return is a fold tree exactly where it is a segment. -/
theorem tree_end_eq_segment_end (t : Term) (s : Slice Std.U64) (k : Std.Usize)
    (h : ∀ a b, t ≠ Term.Reduce a b) : tree_end t s k = segment_end t s k := by
  unfold formal.claims.terms.tree_end
  cases t with
  | Identity => rfl
  | Fold acc item => rfl
  | Reduce a b => exact absurd rfl (h a b)

/-- `sequential_fold_is_fold_tree` returns `true`. -/
theorem sequential_fold_is_fold_tree_true
    (input : formal.claims.inputs.SequentialFoldIsFoldTree) :
    formal.claims.sequential_fold_is_fold_tree input = .ok true := by
  obtain ⟨e, he, hs⟩ := segment_end_prefix (alloc.vec.Vec.deref input.items)
    (alloc.vec.Vec.deref input.items).val.length (Nat.le_refl _)
  have hloop := fold_loop_eq (alloc.vec.Vec.deref input.items) _ 0 Term.Identity rfl
  have htree := tree_end_eq_segment_end
    (folded Term.Identity (alloc.vec.Vec.deref input.items).val)
    (alloc.vec.Vec.deref input.items) 0#usize
    (folded_ne_reduce _ Term.Identity (by intro a b; simp))
  simp only [List.take_length] at hs
  simp only [List.drop_zero] at hloop
  unfold formal.claims.sequential_fold_is_fold_tree
    Sequential.Insts.Commonware_parallelStrategy.fold formal.claims.terms.is_fold_tree
  simp [core.slice.Slice.iter, P.Insts.CoreOpsFunctionFnTupleTerm.call,
    formal.claims.terms.identity, hloop, htree, hs]
  scalar_tac

end parallel_fold

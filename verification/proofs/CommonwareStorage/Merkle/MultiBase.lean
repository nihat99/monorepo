module

public import CommonwareStorage.Merkle.RangeClaim

/-! # The helpers of multi-proof verification

Pure models of the binary searches, the ascending check and the witness lookup of
`storage/src/merkle/proof/multi.rs`, and the comparison of digests by bytes. Checked; nothing
here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

open environment.extract

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

/-! ## Binary searches -/

/-- The `?` on an `Option` that continued: the option was a `Some`. -/
theorem opt_cont {α : Type _} (o : Option α)
    (cf : core.ops.control_flow.ControlFlow (Option Never) α) (v : α)
    (post : match o with
      | some v => cf = core.ops.control_flow.ControlFlow.Continue v
      | none => cf = core.ops.control_flow.ControlFlow.Break none)
    (h : cf = core.ops.control_flow.ControlFlow.Continue v) : o = some v := by
  cases o <;> simp_all

/-- The `?` on an `Option` that broke out: the option was `None`. -/
theorem opt_break {α : Type _} (o : Option α)
    (cf : core.ops.control_flow.ControlFlow (Option Never) α)
    (res : Option Never)
    (post : match o with
      | some v => cf = core.ops.control_flow.ControlFlow.Continue v
      | none => cf = core.ops.control_flow.ControlFlow.Break none)
    (h : cf = core.ops.control_flow.ControlFlow.Break res) : o = none := by
  cases o <;> simp_all



/-- Two byte slices differ, as `<[u8] as PartialEq>::ne` decides. -/
@[step] theorem shared_ne_slice_spec (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b
      ⦃ r => r = decide (a ≠ b) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne, Slice.Insts.CoreCmpPartialEqSlice,
    core.cmp.PartialEq.ne.trait_default]
  have := core.cmp.PartialEq.ne.default.spec (core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8)
    a b (by rw [LawfulCheck.slice_eq_u8_ok]; simp)
  apply WP.spec_mono this
  intro r hr
  by_cases h : a = b <;> simp_all

/-- `slice::partition_point` of a bound on the locations `lo..hi`, as a pure function. -/
def splitN (l : List Std.U64) (lo hi bound : Nat) : Nat :=
  if h : lo < hi ∧ hi ≤ l.length then
    if (l[lo + (hi - lo) / 2]'(by omega)).val < bound then splitN l (lo + (hi - lo) / 2 + 1) hi bound
    else splitN l lo (lo + (hi - lo) / 2) bound
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- `slice::binary_search` of a value in the values `lo..hi`, as a pure function. -/
def findN (l : List Std.U64) (v lo hi : Nat) : Option Nat :=
  if h : lo < hi ∧ hi ≤ l.length then
    if (l[lo + (hi - lo) / 2]'(by omega)).val = v then some (lo + (hi - lo) / 2)
    else if (l[lo + (hi - lo) / 2]'(by omega)).val < v then findN l v (lo + (hi - lo) / 2 + 1) hi
    else findN l v lo (lo + (hi - lo) / 2)
  else none
termination_by hi - lo
decreasing_by all_goals omega

/-- The entries from `i` on are strictly ascending. -/
def AscFrom (l : List Std.U64) (i : Nat) : Prop :=
  ∀ j (h : j + 1 < l.length), i ≤ j → (l[j]'(by omega)).val < l[j + 1].val

@[step] theorem ascending.spec (l : Slice Std.U64) (i : Std.Usize) (room : i.val < Usize.max) :
    multi.ascending l i ⦃ b => (b = true ↔ AscFrom l.val i.val) ⦄ := by
  unfold multi.ascending
  step*
  · refine ⟨fun _ j hj hij => ?_, fun _ => trivial⟩
    scalar_tac
  · constructor
    · intro h; cases h
    intro H
    have := H i.val (by scalar_tac) le_rfl
    have e1 : ∀ h, l.val[i.val]'h = i3 := by intro h; rw [i3_post]
    have e2 : ∀ h, l.val[i.val + 1]'h = i4 := by intro h; simp only [i4_post, i1_post]
    rw [e1, e2] at this
    clear H e1 e2
    scalar_tac
  · rw [b_post]
    constructor
    · intro H j hj hij
      by_cases hji : j = i.val
      · have e1 : ∀ h, l.val[j]'h = i3 := by intro h; simp only [i3_post, hji]
        have e2 : ∀ h, l.val[j + 1]'h = i4 := by intro h; simp only [i4_post, i1_post, hji]
        rw [e1, e2]; scalar_tac
      · exact H j hj (by scalar_tac)
    · intro H j hj hij
      exact H j hj (by scalar_tac)
termination_by l.length - i.val
decreasing_by all_goals scalar_decr_tac

/-! ## Comparing digests and looking them up -/

variable (law : Lawful H A nodes)

omit law in
/-- The bytes that `as_ref` gives for a digest are its view. -/
@[step] theorem view_as_ref.spec (law : Lawful H A nodes) (d : D) :
    A.as_ref d ⦃ s => s = viewF law d ⦄ := by
  rw [view_eq law d]; simp

theorem elemF_view (law : Lawful H A nodes) (ae : ∀ e, ∃ s, A.as_ref e = ok s) (d : D) :
    elemF (leafBytes_blanket ae) d = viewF law d := by
  rw [elemF_blanket ae]
  have h := (Classical.choose_spec (ae d)).symm.trans (view_eq law d)
  simpa using h

/-- `witness` as a pure function. -/
def witnessN (inputs : multi.Multi E D) (p : Nat) : Option D :=
  match findN inputs.positions.val p 0 inputs.positions.length with
  | some i => if h : i < inputs.digests.length then some (inputs.digests.val[i]'h) else none
  | none => none

end commonware_storage.merkle.formal

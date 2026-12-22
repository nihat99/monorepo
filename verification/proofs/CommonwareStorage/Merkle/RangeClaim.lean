module

public import CommonwareStorage.Merkle.RangeExtract

/-! # A root of `range_root` commits a fold of the listed peaks

`range_root_listed`, which `Verify.lean` uses to read what production's range verifier
reconstructs. Checked; nothing here is trusted.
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

variable (law : Lawful H A nodes) {AE : merkle.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

include law ae in
/-- A root `range_root` returns, without collection, commits a fold of the peak list that
`range_list` returns for the same proof. -/
@[step] theorem range_root_listed (n : Std.U64) (i : Std.Usize) (s count : Std.U64)
    (els : Slice E) (digests : Slice D) :
    range.range_root H AE nodes n i s count els digests false (alloc.vec.Vec.new (Std.U64 × D))
      ⦃ r => r.2 = alloc.vec.Vec.new (Std.U64 × D) ∧ ∀ ra, r.1 = .Ok ra → ∃ L u f,
        range.range_list H AE nodes n i s count els digests false
          (alloc.vec.Vec.new (Std.U64 × D)) = ok (.Ok L, u) ∧
        foldPeaksN law L.list.val L.to_fold.val = some f ∧ ra = commitF law n i f ⦄ := by
  obtain ⟨x, hx, hxp⟩ := spec_exists (range_list.spec law ae n i s count els digests
    (alloc.vec.Vec.new (Std.U64 × D)))
  unfold range.range_root
  rw [hx]
  simp only [bind_tc_ok, Std.bind_tc_eq, Std.bind_ok]
  rcases x with ⟨r, c⟩
  simp only at hxp
  obtain ⟨rfl, -⟩ := hxp
  cases r with
  | Err e => step*
  | Ok L =>
    step*
    all_goals try simp
    have ho := (r1_post _).mp (try_cont r1 cf1 _ cf1_post ‹cf1 = _›)
    have hv : val = L := by
      have h2 := cf_post.symm.trans ‹cf = core.ops.control_flow.ControlFlow.Continue val›
      simpa using h2.symm
    subst hv
    exact ⟨_, by rw [← ho, o_post, deref_val], t_post⟩

end commonware_storage.merkle.formal

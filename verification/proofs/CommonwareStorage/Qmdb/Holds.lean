import LawfulCheck.Check
import CommonwareStorage.Qmdb.WalkReach
import CommonwareStorage.Qmdb.Index
import CommonwareStorage.Qmdb.Exclusion

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, `index_formal::claims` and
`ordered::formal::claims`, from the proofs in `WalkReach.lean`, `Index.lean` and
`Exclusion.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this
file is not a module.
-/

open Aeneas Aeneas.Std Result LawfulCheck

namespace commonware_storage.qmdb.floor.formal

namespace claims

theorem walk_keeps_floor.holds : claim% walk_keeps_floor := by
  intro F _ _ _ merkleFamilyInst input; intros
  exact ok_true (walk_keeps_floor_true merkleFamilyInst input)

end claims
end commonware_storage.qmdb.floor.formal

namespace commonware_storage.index.formal.claims

theorem chain_visits.holds : claim% chain_visits := by
  intro M tally copy env input; intros
  exact ok_true (chain_visits_true tally copy env input)

theorem update_replaces.holds : claim% update_replaces := by
  intro M tally copy env input; intros
  exact ok_true (update_replaces_true tally copy env input)

theorem insert_appends.holds : claim% insert_appends := by
  intro M tally copy env input added; intros
  exact ok_true (insert_appends_true tally copy env (fun m => (exists_ok_iff_spec _).mpr (added m)) input)

end commonware_storage.index.formal.claims

namespace commonware_storage.qmdb.current.ordered.formal.claims

theorem exclusion_sound.holds : claim% exclusion_sound := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_sound_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

theorem exclusion_complete.holds : claim% exclusion_complete := by
  intro F V D H CP PT NT PHT Val VCfg GI VI DI HI EI ext op_proof root value input
  intros
  simp only [← exists_ok_iff_spec] at *
  rename_i hver
  have hclone : ∀ x, ∃ y, VI.corecloneCloneInst1.clone x = ok y := by assumption
  exact ok_true (exclusion_complete_true GI VI DI HI EI ext hclone (fun p o r => hver GI DI _ HI EI p o r) op_proof root value input)

end commonware_storage.qmdb.current.ordered.formal.claims

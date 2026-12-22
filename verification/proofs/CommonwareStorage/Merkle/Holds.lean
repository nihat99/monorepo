import LawfulCheck.Check
import CommonwareStorage.Merkle.Frame
import CommonwareStorage.Merkle.Keyless
import CommonwareStorage.Merkle.MultiReject
import CommonwareStorage.Merkle.MultiComplete
import CommonwareStorage.Merkle.RangeComplete
import CommonwareStorage.Merkle.Verify

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the proofs in the files it imports:
the hypotheses of `claim%` give the fields of `Lawful`, or, for the claims that
call the public verifiers (`Verify.lean`, `Keyless.lean`, `RangeComplete.lean`), those of `surface.Returns`, and the returns of
`as_ref` on elements. `grant` introduces every hypothesis and picks the ones a proof needs by
their types, so the proofs do not depend on the order or the number of the hypotheses.
Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std Result LawfulCheck

/-- `grant t`: prove `claim% c` from `t : ... → c ... ⦃ r => r = true ⦄`, discharging each
hypothesis of `t` with a hypothesis of the claim, or each field of a structure hypothesis
(`Lawful`, `Returns`) with a hypothesis of the claim applied to its arguments. `claim%` states
that a function returns as the spec `f x ⦃ _ => True ⦄`, which `grant` first restates as
`∃ v, f x = ok v`, the form of the hypotheses of `t`. -/
local macro "grant " t:term : tactic =>
  `(tactic| (intros; (try simp only [← exists_ok_iff_spec] at *); apply ok_true; apply $t; all_goals (first | assumption | (constructor <;> intros <;> apply_assumption))))

namespace commonware_storage.merkle.formal.claims

theorem multi_completeness.holds : claim% multi_completeness := by
  grant multi_completeness_true

theorem range_completeness.holds : claim% range_completeness := by
  grant range_complete.range_completeness_true

theorem verify_range_binding.holds : claim% verify_range_binding := by
  grant verify_range_binding_true

theorem verify_multi_binding.holds : claim% verify_multi_binding := by
  grant verify_multi_binding_true

end commonware_storage.merkle.formal.claims

namespace commonware_storage.qmdb.formal.claims

theorem variable_injective.holds : claim% variable_injective := by grant variable_injective_true

theorem fixed_injective.holds : claim% fixed_injective := by grant fixed_injective_true

theorem value_binding.holds : claim% value_binding := by grant value_binding_true

theorem commit_binding.holds : claim% commit_binding := by grant commit_binding_true

end commonware_storage.qmdb.formal.claims

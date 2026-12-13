import CommonwareVerification.Check
import CommonwareMerkle.Claims
import CommonwareMerkle.Frame
import CommonwareMerkle.Keyless
import CommonwareMerkle.RangeClaim
import CommonwareMerkle.MultiClaim
import CommonwareMerkle.MultiReject
import CommonwareMerkle.MultiComplete
import CommonwareMerkle.Single
import CommonwareMerkle.Verify

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the proofs in `Claims.lean` and the
files it lists: the hypotheses of `claim%` give the fields of `Lawful`, or, for the claims that
call the public verifiers (`Verify.lean`), those of `surface.Returns`, and the returns of
`as_ref` on elements. `grant` introduces every hypothesis and picks the ones a proof needs by
their types, so the proofs do not depend on the order or the number of the hypotheses.
Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std Result CommonwareVerification

/-- `grant t`: prove `claim% c` from `t : ... → c ... ⦃ r => r = true ⦄`, discharging each
hypothesis of `t` with a hypothesis of the claim, or each field of a structure hypothesis
(`Lawful`, `Returns`) with a hypothesis of the claim applied to its arguments. -/
local macro "grant " t:term : tactic =>
  `(tactic| (intros; apply ok_true; apply $t; all_goals (first | assumption | (constructor <;> intros <;> apply_assumption))))

namespace commonware_storage.merkle.formal.claims

theorem completeness.holds : claim% completeness := by grant completeness_true

theorem binding.holds : claim% binding := by grant binding_true

theorem root_binding.holds : claim% root_binding := by grant root_binding_true

theorem range_binding.holds : claim% range_binding := by grant range_binding_true

theorem single_range.holds : claim% single_range := by grant single_range_true

theorem multi_binding.holds : claim% multi_binding := by grant multi_binding_true

theorem multi_completeness.holds : claim% multi_completeness := by
  grant multi_completeness_true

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

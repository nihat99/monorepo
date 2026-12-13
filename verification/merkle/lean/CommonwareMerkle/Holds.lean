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

`<claim>.holds` for each claim of `formal::claims`, from the proofs in `Claims.lean`: the
hypotheses of `claim%` are the fields of `Lawful`, or, for the claims that call the public
verifiers (`Verify.lean`), those of `pipeline.Returns` and the returns of the other traits.
Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std Result CommonwareVerification

namespace commonware_storage.merkle.formal.claims

theorem completeness.holds : claim% completeness := by
  intro N E D H AE A nodes input
    children leaf node fold commit backward peaks ae as_ref
  exact ok_true (completeness_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae input)

theorem binding.holds : claim% binding := by
  intro N D H A nodes input
    children leaf node fold commit backward peaks as_ref
  exact ok_true (binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ input)

theorem root_binding.holds : claim% root_binding := by
  intro N D H A nodes input
    children leaf node fold commit backward peaks as_ref
  exact ok_true (root_binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ input)


theorem range_binding.holds : claim% range_binding := by
  intro N E D H AE A nodes input
    children leaf node fold commit backward peaks ae as_ref
  exact ok_true (range_binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae input)

theorem single_range.holds : claim% single_range := by
  intro N E D H AE A nodes input
    children leaf node fold commit backward peaks ae as_ref
  exact ok_true (single_range_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae input)

theorem multi_binding.holds : claim% multi_binding := by
  intro N E D H AE A nodes input
    children leaf node fold commit backward peaks ae as_ref
  exact ok_true (multi_binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae input)

theorem multi_completeness.holds : claim% multi_completeness := by
  intro N E D H AE A nodes input
    children leaf node fold commit backward peaks ae as_ref
  exact ok_true (multi_completeness_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ ae input)

theorem verify_range_binding.holds : claim% verify_range_binding := by
  intro F H E D FI HI AE PE AD hasher input
    max_leaves location_to_position peaks children multi_proof_positions
    root_bagging node_digest leaf_digest fold root root_from_folded_peaks ae eq _ne as_ref
  exact ok_true (verify_range_binding_true
    ⟨max_leaves, location_to_position, peaks, children, multi_proof_positions,
      root_bagging, node_digest, leaf_digest, fold, root, root_from_folded_peaks⟩
    ae eq as_ref hasher input)

theorem verify_multi_binding.holds : claim% verify_multi_binding := by
  intro F H E D FI HI AE CE PE AD hasher input
    max_leaves location_to_position peaks children multi_proof_positions
    root_bagging node_digest leaf_digest fold root root_from_folded_peaks ae clone _clone_from
    eq _ne as_ref
  exact ok_true (verify_multi_binding_true
    ⟨max_leaves, location_to_position, peaks, children, multi_proof_positions,
      root_bagging, node_digest, leaf_digest, fold, root, root_from_folded_peaks⟩
    ae clone eq as_ref hasher input)

end commonware_storage.merkle.formal.claims

namespace commonware_storage.qmdb.formal.claims

theorem variable_injective.holds : claim% variable_injective := by
  intro input
  exact ok_true (variable_injective_true input)

theorem fixed_injective.holds : claim% fixed_injective := by
  intro input
  exact ok_true (fixed_injective_true input)

theorem value_binding.holds : claim% value_binding := by
  intro N D H A nodes input
    children leaf node fold commit backward peaks as_ref
  exact ok_true (value_binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ input)

theorem commit_binding.holds : claim% commit_binding := by
  intro N D H A nodes input
    children leaf node fold commit backward peaks as_ref
  exact ok_true (commit_binding_true
    ⟨children nodes, leaf nodes, node nodes, fold nodes, commit nodes,
      backward nodes, peaks nodes, as_ref⟩ input)

end commonware_storage.qmdb.formal.claims

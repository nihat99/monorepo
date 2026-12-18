import CommonwareVerification.Check
import CommonwareParallel.Fold

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim about `Strategy::fold`, from the theorem `<claim>_true` of
`Fold.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is
not a module. -/

namespace commonware_parallel.formal.claims

theorem sequential_fold_is_fold_tree.holds : claim% sequential_fold_is_fold_tree :=
  parallel_fold.sequential_fold_is_fold_tree_true

end commonware_parallel.formal.claims

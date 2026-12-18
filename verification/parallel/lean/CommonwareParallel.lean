import CommonwareVerification.Check
import CommonwareParallel.Holds

/-! # What is proved

Every function of the Rust module `formal::claims` (`parallel/src/formal/claims.rs`) that this
target extracts from `commonware-parallel` returns `true` on every input. `#check_claims`
(`CommonwareVerification/Check.lean`, shared by every verification target and independent of this
code) fails unless each claim has a proof of exactly that, using only Lean's standard axioms. The
proofs it checks need no review.
-/

/--
info: checked the claims [sequential_fold_is_fold_tree]
of commonware_parallel.formal.claims
-/
#guard_msgs in
#check_claims commonware_parallel.formal.claims

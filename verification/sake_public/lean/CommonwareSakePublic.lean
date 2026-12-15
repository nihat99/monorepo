import CommonwareVerification.Check
import CommonwareSakePublic.Holds

/-! # What is proved

Every function of the Rust module `handshake::sake::formal::claims`
(`cryptography/src/handshake/sake/formal/claims.rs`) that this target extracts from
`commonware-cryptography` returns `true` on every input, for every implementation of the
external functions it reaches (the fields of `Externals`) that returns. `#check_claims`
(`CommonwareVerification/Check.lean`, shared by every verification target and independent of this
code) fails unless each claim has a proof of exactly that, using only Lean's standard axioms. The
proofs it checks need no review.
-/

/--
info: checked the claims [dial_accepts_only, listen_accepts_only, listen_draws_after_verifying]
of commonware_cryptography.handshake.sake.formal.claims
-/
#guard_msgs in
#check_claims commonware_cryptography.handshake.sake.formal.claims

import LawfulCheck.Check
import CommonwareCryptography.SakePublic.Public

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim about production's public steps, from the theorems `<claim>_true`
of `Public.lean`. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file
is not a module. -/

namespace commonware_cryptography.handshake.sake.formal.claims

theorem listen_draws_after_verifying.holds : claim% listen_draws_after_verifying :=
  sake_public.listen_draws_after_verifying_true

theorem listen_accepts_only.holds : claim% listen_accepts_only :=
  sake_public.listen_accepts_only_true

theorem dial_accepts_only.holds : claim% dial_accepts_only :=
  sake_public.dial_accepts_only_true

theorem dial_start_matches_rules.holds : claim% dial_start_matches_rules :=
  sake_public.dial_start_matches_rules_true

theorem listen_start_matches_rules.holds : claim% listen_start_matches_rules :=
  sake_public.listen_start_matches_rules_true

theorem dial_end_matches_rules.holds : claim% dial_end_matches_rules :=
  sake_public.dial_end_matches_rules_true

theorem listen_end_matches_rules.holds : claim% listen_end_matches_rules :=
  sake_public.listen_end_matches_rules_true

end commonware_cryptography.handshake.sake.formal.claims

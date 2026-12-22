import LawfulCheck.Result
import LawfulCheck.Check
import CommonwareCryptography.Sake.Completion
import CommonwareCryptography.Sake.Sanity
import CommonwareCryptography.Sake.Binding
import CommonwareCryptography.Sake.Reach
import CommonwareCryptography.Sake.DialerAuth
import CommonwareCryptography.Sake.ListenerAuth
import CommonwareCryptography.Sake.SecretTranscript
import CommonwareCryptography.Sake.Confirmation
import CommonwareCryptography.Sake.Agreement
import CommonwareCryptography.Sake.Erasure
import CommonwareCryptography.Sake.Versions
import CommonwareCryptography.Sake.Encoding

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the theorems `<claim>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std Result

namespace commonware_cryptography.handshake.sake.formal.claims
open commonware_cryptography.handshake.sake.formal


theorem handshake_completes.holds : claim% handshake_completes := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply handshake_completes_true; exact Lawful.of ‹_› ‹_›

theorem dialer_signature_binds.holds : claim% dialer_signature_binds := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply dialer_signature_binds_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

theorem listener_signature_binds.holds : claim% listener_signature_binds := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply listener_signature_binds_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

theorem roles_sign_different_transcripts.holds : claim% roles_sign_different_transcripts := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply roles_sign_different_transcripts_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

theorem handshake_reachable.holds : claim% handshake_reachable := by
  intros; apply handshake_reachable_true

theorem dialer_authentication.holds : claim% dialer_authentication := by
  intros; apply dialer_authentication_true

theorem listener_authentication.holds : claim% listener_authentication := by
  intros; apply listener_authentication_true

theorem dialer_secrecy.holds : claim% dialer_secrecy := by
  intros; apply dialer_secrecy_true

theorem listener_secrecy.holds : claim% listener_secrecy := by
  intros; apply listener_secrecy_true

theorem listener_key_confirmation.holds : claim% listener_key_confirmation := by
  intros; apply listener_key_confirmation_true

theorem injective_agreement.holds : claim% injective_agreement := by
  intros; apply injective_agreement_true

theorem erasure.holds : claim% erasure := by
  intros; apply erasure_true

theorem listener_rejects_other_version.holds : claim% listener_rejects_other_version := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply listener_rejects_other_version_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

theorem dialer_rejects_other_version.holds : claim% dialer_rejects_other_version := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply dialer_rejects_other_version_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

theorem steps_reject_low_order.holds : claim% steps_reject_low_order := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply steps_reject_low_order_true; exact Lawful.of ‹_› ‹_›

theorem listener_rejects_reencoded_key.holds : claim% listener_rejects_reencoded_key := by
  intros; simp only [← LawfulCheck.exists_ok_iff_spec] at *; apply listener_rejects_reencoded_key_true; exacts [Lawful.of ‹_› ‹_›, KLawful.of ‹_› ‹_›]

end commonware_cryptography.handshake.sake.formal.claims

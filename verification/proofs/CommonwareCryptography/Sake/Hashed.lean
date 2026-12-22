module
public import CommonwareCryptography.Sake.Steps
public import LawfulCheck.Slice

/-! # What the steps compute on the hashed instance

What the four production steps of `cryptography/src/handshake/sake/formal.environment.rules.rs` compute on the
hashed instance of `cryptography/src/handshake/sake/formal/environment/model/instance.rs`, for every hash whose
functions return, and what the claims' collision checks compute. The steps commit the same terms
as on the symbolic instance; only their comparisons differ, which read the bytes of digests.
Checked; nothing here is trusted. -/

namespace commonware_cryptography.handshake.sake.formal
open Aeneas Aeneas.Std Result LawfulCheck
open formal.environment.model.symbolic formal.environment.model.instance formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : commonware_cryptography.formal.environment.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- A hash whose functions return: the hypotheses that `#check_claims` grants a claim. -/
structure Lawful (HI : commonware_cryptography.formal.environment.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8))
    (h : H) : Prop where
  /-- `hash` returns. -/
  hash_ok : ∀ t, ∃ d, HI.hash h t = ok d
  /-- `as_ref` returns. -/
  as_ref_ok : ∀ d, ∃ s, A.as_ref d = ok s

/-- The hypotheses that `#check_claims` grants a claim over a hash make it lawful. -/
theorem Lawful.of (hash_ok : ∀ (self : H) t, ∃ d, HI.hash self t = ok d)
    (as_ref_ok : ∀ d, ∃ s, A.as_ref d = ok s) : Lawful HI A h :=
  ⟨hash_ok h, as_ref_ok⟩

/-- The digest of a term. -/
noncomputable def digestF (law : Lawful HI A h) (t : Term) : D := Classical.choose (law.hash_ok t)

/-- The bytes of a digest. -/
noncomputable def bytesF (law : Lawful HI A h) (d : D) : Slice Std.U8 :=
  Classical.choose (law.as_ref_ok d)

/-- The bytes of the digest of a term. -/
noncomputable def viewF (law : Lawful HI A h) (t : Term) : Slice Std.U8 :=
  bytesF law (digestF law t)

@[simp] theorem hash_eq (law : Lawful HI A h) (t : Term) : HI.hash h t = ok (digestF law t) :=
  Classical.choose_spec (law.hash_ok t)

@[simp] theorem view_fold (law : Lawful HI A h) (t : Term) :
    bytesF law (digestF law t) = viewF law t := rfl

@[simp] theorem as_ref_eq (law : Lawful HI A h) (d : D) : A.as_ref d = ok (bytesF law d) :=
  Classical.choose_spec (law.as_ref_ok d)

/-! ## Comparing bytes -/

@[simp] theorem same_eq (law : Lawful HI A h) (a b : D) :
    commonware_cryptography.formal.environment.same A a b = ok (decide (bytesF law a = bytesF law b)) := by
  simp [commonware_cryptography.formal.environment.same, as_ref_eq law, slice_eq_u8_ok]

/-! ## The instance -/

/-- The hashed confirmations, and the identity of a peer under them. -/
abbrev HC (HI : commonware_cryptography.formal.environment.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8)) :=
  Hashed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTermClause0_Digest HI A

abbrev HP (HI : commonware_cryptography.formal.environment.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8)) :=
  Keyed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesPeerTermTerm HI A

/-- Whether `signature` signs, for the identity `peer`, a term whose digest has the bytes of the
digest of `transcript`. -/
noncomputable def hverifies (law : Lawful HI A h) (peer transcript signature : Term) : Bool :=
  match peer, signature with
  | .Identity key, .Signature key' message =>
    decide (key = key' ∧ viewF law message = viewF law transcript)
  | _, _ => false

section
open Hashed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTermClause0_Digest

@[simp] theorem hconfirmation_l2d (law : Lawful HI A h) (t : Term) :
    confirmation HI A { hash := h } t listenerLabel =
      RustM.ok (digestF law (.Code t listenerTag)) := by
  simp [confirmation, hash_eq law]

@[simp] theorem hconfirmation_d2l (law : Lawful HI A h) (t : Term) :
    confirmation HI A { hash := h } t dialerLabel =
      RustM.ok (digestF law (.Code t dialerTag)) := by
  simp [confirmation, hash_eq law]

@[simp] theorem hsame_ok (law : Lawful HI A h) (s : Hashed H) (a b : D) :
    Hashed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTermClause0_Digest.same HI A s a b =
      RustM.ok (decide (bytesF law a = bytesF law b)) := by
  simp [Hashed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesConfirmTermClause0_Digest.same,
    same_eq law]

end

section
open Keyed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesPeerTermTerm

@[simp] theorem keyed_commit_ok (s : Keyed H) (t : Term) :
    Keyed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesPeerTermTerm.commit HI A s t =
      RustM.ok (.Commit t s.identity) := by
  simp [Keyed.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesPeerTermTerm.commit]

@[simp] theorem keyed_verify_ok (law : Lawful HI A h) (peer t signature : Term) :
    verify HI A { hash := h, identity := peer } t signature =
      RustM.ok (hverifies law peer t signature) := by
  cases peer <;> cases signature <;>
    simp [verify, hverifies, hash_eq law, same_eq law]
  all_goals congr

end

/-! ## The steps -/

theorem hdial_start_eq (early : Bool) (transcript : Term) (now : Std.U64) (window : formal.environment.rules.Window)
    (dialer : formal.environment.model.instance.Signer) (listener : Term) (secret : Std.Usize) :
    formal.environment.rules.dial_start NT NE
      Signer.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesFreshUsize () ()
      { early, transcript, now, window, signer := dialer,
        peer := { hash := h, identity := listener } } secret =
    RustM.ok (secret, dialKept early transcript now dialer listener secret,
      { time_ms := now, epk := .Ephemeral secret 0#u64,
        sig := .Signature (.Key dialer) (dialSigned early transcript now dialer listener secret) })
    := by
  cases early <;> simp [formal.environment.rules.dial_start, dialKept, dialSigned]

/-- What a listener's first step returns on the hashed instance. -/
noncomputable def hListenStart (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : formal.environment.rules.Window) (listener : formal.environment.model.instance.Signer) (dialer : Term)
    (secret : Std.Usize) (msg : formal.environment.rules.Syn Term Term) :
    core.result.Result (Term × formal.environment.rules.SynAck Term Term D) formal.environment.rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law dialer (listenOpening early transcript listener dialer msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := listenSecret early transcript now listener dialer secret msg
        .Ok (agreed,
          { time_ms := now, epk := .Ephemeral secret 0#u64,
            sig := .Signature (.Key listener)
              (listenSigned early transcript now listener dialer secret msg),
            confirmation := digestF law (.Code agreed listenerTag) })
    else .Err .Signature
  else .Err .Timestamp

theorem hlisten_start_eq (law : Lawful HI A h) (early : Bool) (transcript : Term) (now : Std.U64)
    (window : formal.environment.rules.Window) (listener : formal.environment.model.instance.Signer) (dialer : Term) (secret : Std.Usize)
    (msg : formal.environment.rules.Syn Term Term) :
    formal.environment.rules.listen_start NT NE (HC HI A)
      Signer.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_cryptographyHandshakeSakeFormalEnvironmentRulesFreshUsize () () { hash := h }
      { early, transcript, now, window, signer := listener,
        peer := { hash := h, identity := dialer } } secret msg =
    RustM.ok (hListenStart law early transcript now window listener dialer secret msg) := by
  simp only [formal.environment.rules.listen_start, contains_ok, hListenStart]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;>
      cases early <;> simp [hw, hl, listenOpening, listenSigned, listenSecret, keyed_verify_ok law,
        hconfirmation_l2d law]
  · simp [hw]

/-- The transcript under which a dialer verifies the listener's signature. -/
def hDialSignedBack {C : Type _} (transcript : Term) (msg : formal.environment.rules.SynAck Term Term C) : Term :=
  Term.Commit (Term.Commit transcript (.Time msg.time_ms)) msg.epk

/-- The secret transcript of a dialer. -/
def hDialSecret {C : Type _} (secret : Std.Usize) (transcript : Term)
    (msg : formal.environment.rules.SynAck Term Term C) : Term :=
  Term.Commit (hDialSignedBack transcript msg) (dh secret msg.epk)

/-- What a dialer's last step returns on the hashed instance. -/
noncomputable def hDialEnd (law : Lawful HI A h) (secret : Std.Usize) (transcript listener : Term)
    (window : formal.environment.rules.Window) (msg : formal.environment.rules.SynAck Term Term D) :
    core.result.Result (D × Term) formal.environment.rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law listener (hDialSignedBack transcript msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := hDialSecret secret transcript msg
        if bytesF law msg.confirmation = viewF law (.Code agreed listenerTag) then
          .Ok (digestF law (.Code agreed dialerTag), agreed)
        else .Err .Confirmation
    else .Err .Signature
  else .Err .Timestamp

theorem hdial_end_eq (law : Lawful HI A h) (secret : Std.Usize) (transcript listener : Term)
    (window : formal.environment.rules.Window) (msg : formal.environment.rules.SynAck Term Term D) :
    formal.environment.rules.dial_end NT NE (HC HI A) (HP HI A) () () { hash := h } secret transcript
      { hash := h, identity := listener } window msg =
    RustM.ok (hDialEnd law secret transcript listener window msg) := by
  simp only [formal.environment.rules.dial_end, contains_ok, hDialEnd]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;> simp [hw, hl, hDialSecret, hDialSignedBack, keyed_verify_ok law, hconfirmation_l2d law,
      hconfirmation_d2l law, hsame_ok law]
    split_ifs <;> simp_all
  · simp [hw]

/-- What a listener's last step returns on the hashed instance. -/
noncomputable def hListenEnd (law : Lawful HI A h) (transcript : Term) (confirmation : D) :
    Option Term :=
  if bytesF law confirmation = viewF law (.Code transcript dialerTag) then .some transcript
  else .none

theorem hlisten_end_eq (law : Lawful HI A h) (transcript : Term) (confirmation : D) :
    formal.environment.rules.listen_end (HC HI A) { hash := h } transcript confirmation =
    RustM.ok (hListenEnd law transcript confirmation) := by
  simp only [formal.environment.rules.listen_end, hListenEnd, dialerLabel_eq, hconfirmation_d2l law, hsame_ok law, bind_ok]
  by_cases e : bytesF law confirmation = viewF law (.Code transcript dialerTag) <;> simp [e]

/-! ## The claims' terms -/

theorem is_collision_eq (law : Lawful HI A h) (a b : Term) :
    commonware_cryptography.formal.environment.is_collision Term.Insts.CoreCmpPartialEqTerm HI A h { a, b } =
      RustM.ok (decide (a ≠ b ∧ viewF law a = viewF law b)) := by
  by_cases e : a = b
  · subst e; simp [commonware_cryptography.formal.environment.is_collision]
  · simp [commonware_cryptography.formal.environment.is_collision, commonware_cryptography.formal.environment.collides, e, hash_eq law, same_eq law]
    congr

/-- Whether a verifier cannot tell two signatures apart. -/
noncomputable def alikeB (law : Lawful HI A h) (a b : Term) : Bool :=
  match a, b with
  | .Signature k x, .Signature l y => decide (k = l ∧ viewF law x = viewF law y)
  | _, _ => decide (a = b)

theorem alike_eq (law : Lawful HI A h) (a b : Term) :
    formal.claims.terms.alike HI A h a b = RustM.ok (alikeB law a b) := by
  cases a <;> cases b <;> simp [formal.claims.terms.alike, alikeB, hash_eq law, same_eq law,]
  all_goals congr

@[simp] theorem signed_against_sig (k m t : Term) :
    signed_against (.Signature k m) t = RustM.ok (some { a := m, b := t }) := by
  simp [signed_against]

@[simp] theorem signed_both_sig (k m l n : Term) :
    signed_both (.Signature k m) (.Signature l n) = RustM.ok (some { a := m, b := n }) := by
  simp [signed_both]

@[simp] theorem dial_checks_eq {C : Type _} (t : Term) (msg : formal.environment.rules.SynAck Term Term C) :
    dial_checks t msg.time_ms msg.epk = RustM.ok (hDialSignedBack t msg) := by
  simp [dial_checks, hDialSignedBack]

@[simp] theorem listen_checks_eq (early : Bool) (t : Term) (listener : formal.environment.model.instance.Signer) (dialer : Term)
    (msg : formal.environment.rules.Syn Term Term) :
    listen_checks early t listener dialer msg =
      RustM.ok (listenOpening early t listener dialer msg) := by
  cases early <;> simp [listen_checks, listenOpening, formal.environment.model.symbolic.identity]

end
end commonware_cryptography.handshake.sake.formal

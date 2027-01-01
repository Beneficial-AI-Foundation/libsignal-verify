/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness.CallerSteps

/-!
# Code-level session-promotion properties of `reuse_matching_session` and `bobStep`

The UAKE security experiment runs every responder step `Protocols.PQXDH.bobStep` on a fresh
`SessionRecord`, so existing-session promotion is outside the experiment. The extracted functions
`libsignal_protocol.session_core.reuse_matching_session` and `Protocols.PQXDH.bobStep` already
have full Lean bodies, however, and this file states four standalone code-level properties of
promotion on arbitrary `SessionRecord` values (with proofs deferred):

* `reuse_matching_session_identity_mismatch`: when `promote_matching_session` promotes a matching
  session whose stored remote identity key is missing or differs from `m.identity_key`,
  `reuse_matching_session` returns `InvalidMessage PreKey`.
* `bobStep_rejects_identity_substituted_promotion`: under the same mismatch condition,
  `Protocols.PQXDH.bobStep` rejects with the same `InvalidMessage PreKey` error before version
  checking, prekey store lookups, or `E.accept`.
* `reuse_matching_session_outer_fields_irrel`: `reuse_matching_session` depends only on
  `message_version`, `base_key`, and `identity_key`, ignoring tampered prekey IDs, Kyber payload,
  registration ID, embedded message, and serialized bytes.
* `bobStep_promoted_short_circuit`: whenever `reuse_matching_session` returns `Ok true`,
  `Protocols.PQXDH.bobStep` short-circuits with `.ok none` and `record'`, independent of Bob's
  prekey stores `S`, `E.accept`, and `reject_pre_kyber_version` (including for pre-Kyber version
  messages).
-/

open Aeneas Aeneas.Std
open libsignal_protocol

namespace Protocols.PQXDH

variable {Rand : Type}

/-- When `promote_matching_session` promotes an existing session whose stored `remote_identity_key`
is absent or unequal to `m.identity_key`, `session_core.reuse_matching_session` returns
`InvalidMessage PreKey` with the promoted record. -/
theorem reuse_matching_session_identity_mismatch
    (m : protocol.PreKeySignalMessage) (record record' : state.session.SessionRecord)
    (s : Slice U8) (ss : state.session.SessionState)
    (hser : libsignal_core.curve.PublicKey.serialize m.base_key = .ok s)
    (hprom : state.session.SessionRecord.promote_matching_session
      record (UScalar.cast .U32 m.message_version) s = .ok (.Ok true, record'))
    (hcur : record'.current_session = some ss)
    (hmis : state.session.SessionState.remote_identity_key ss = .ok (.Ok none) ∨
      ∃ ik, state.session.SessionState.remote_identity_key ss = .ok (.Ok (some ik)) ∧
        identity_key.IdentityKey.Insts.CoreCmpPartialEqIdentityKey.eq m.identity_key ik =
          .ok false) :
    session_core.reuse_matching_session m record =
      .ok (.Err (.InvalidMessage .PreKey
        "remote identity key not consistent with previously-established session"),
        record') := by
  sorry

/-- When promotion finds a matching session with a missing or mismatched remote identity key,
`Protocols.PQXDH.bobStep` rejects immediately with `InvalidMessage PreKey` before version checks,
prekey store lookups, or `E.accept`. -/
theorem bobStep_rejects_identity_substituted_promotion
    (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record record' : state.session.SessionRecord)
    (s : Slice U8) (ss : state.session.SessionState)
    (hser : libsignal_core.curve.PublicKey.serialize m.base_key = .ok s)
    (hprom : state.session.SessionRecord.promote_matching_session
      record (UScalar.cast .U32 m.message_version) s = .ok (.Ok true, record'))
    (hcur : record'.current_session = some ss)
    (hmis : state.session.SessionState.remote_identity_key ss = .ok (.Ok none) ∨
      ∃ ik, state.session.SessionState.remote_identity_key ss = .ok (.Ok (some ik)) ∧
        identity_key.IdentityKey.Insts.CoreCmpPartialEqIdentityKey.eq m.identity_key ik =
          .ok false) :
    Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m record =
      .ok (.error (.InvalidMessage .PreKey
        "remote identity key not consistent with previously-established session"),
        record') := by
  sorry

/-- `session_core.reuse_matching_session` depends only on `message_version`, `base_key`, and
`identity_key` of the incoming `PreKeySignalMessage`, ignoring all other outer fields. -/
theorem reuse_matching_session_outer_fields_irrel
    (m₁ m₂ : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (hver : m₁.message_version = m₂.message_version)
    (hbase : m₁.base_key = m₂.base_key)
    (hid : m₁.identity_key = m₂.identity_key) :
    session_core.reuse_matching_session m₁ record =
      session_core.reuse_matching_session m₂ record := by
  sorry

/-- Whenever `session_core.reuse_matching_session` succeeds with `Ok true`,
`Protocols.PQXDH.bobStep` short-circuits with `.ok none` and `record'`, independent of Bob's
prekey stores `S`, `E.accept`, and `reject_pre_kyber_version`. -/
theorem bobStep_promoted_short_circuit
    (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record record' : state.session.SessionRecord)
    (hreuse : session_core.reuse_matching_session m record = .ok (.Ok true, record')) :
    Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m record =
      .ok (.ok none, record') := by
  sorry

/-- Stored-session reuse dispatch of `Protocols.PQXDH.bobStep` on an arbitrary `SessionRecord`
under trusted identity (`trusted = .Ok true`), the two Rust `alloc` outside-crate leaf contracts
(`Vec::remove`, `Vec::pop`), and path-guarded per-input factual trace premises (`hDec`, `hEnc`)
on only the `prost` decode/encode calls actually executed along the taken branch (zero `prost`
premises when `current_session` matches; zero encode premise when `current_session = none` or no
archive entry matches; not contracts on `prost` or generated `SessionStructure` methods).
`session_core.reuse_matching_session m record` terminates with `(res, record')` preserving the
40-state archive cap conditionally, and:
* when `res = .Ok true`, `bobStep` short-circuits with `.ok (.ok none, record')`, skipping
  `reject_pre_kyber_version`, prekey store lookups, and `E.accept` (including for legacy v3
  messages);
* when `res = .Err e` (identity mismatch or session-structure error), `bobStep` rejects
  immediately with `.ok (.error e, record')`;
* when `res = .Ok false`, `record` is unchanged and `bobStep` executes the exact same fresh-PQXDH
  computation as on `SessionRecord.new_fresh` while returning `record`.

If an executed `prost` call returns `.fail e` or `.div` in Aeneas `Result`, this success
statement does not apply, and its outcome depends on opaque generated methods about which nothing
is proved or assumed. -/
theorem bobStep_stored_session_reuse
    (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord)
    (decodePrev : Slice U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hRem : state.session.SessionRecord.VecRemoveContract)
    (hPop : state.session.SessionRecord.VecPopContract)
    (hDec : ∀ s : Slice U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.FindPreviousDecodeTrace record
        (UScalar.cast .U32 m.message_version) s decodePrev)
    (hEnc : ∀ s : Slice U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.HasFirstArchiveMatch record
        (UScalar.cast .U32 m.message_version) s decodePrev →
      state.session.SessionRecord.PromoteOldEncodeTrace record) :
    ∃ (res : core.result.Result Bool error.SignalProtocolError)
      (record' : state.session.SessionRecord),
      session_core.reuse_matching_session m record = .ok (res, record') ∧
      (record.previous_sessions.length ≤ 40 → record'.previous_sessions.length ≤ 40) ∧
      match res with
      | .Ok true =>
          Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m record = .ok (.ok none, record')
      | .Err e =>
          Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m record = .ok (.error e, record')
      | .Ok false =>
          record' = record ∧
          ∀ fresh, state.session.SessionRecord.new_fresh = .ok fresh →
            Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m record =
              (do
                let (r, _) ← Protocols.PQXDH.bobStep E addrA addrB (.Ok true) S m fresh
                .ok (r, record)) := by
  sorry

end Protocols.PQXDH

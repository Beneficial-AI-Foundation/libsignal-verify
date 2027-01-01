/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Core.Curve.PublicKey
import Libsignal.Proofs.Protocol.State.Session.SessionRecord.PromoteMatchingSession

/-! # Spec theorem for `session_core::reuse_matching_session`: a fresh session record

`reuse_matching_session` is the responder's search for a session that the incoming message
continues. It reads the version and the base key of the prekey message and serializes the key. It
then calls `SessionRecord::promote_matching_session` on the session record, which looks for a
session with that version and base key, first in the current session and then among the previous
sessions. A match among the previous sessions becomes the current session. If the record has such a
session, the step also checks that its remote identity key is the identity key of the message. It
returns `Ok true` if the check passes. If the check returns `false`, the step builds the text of
the error with `str::to_owned` and, if that call returns, returns an `InvalidMessage` error holding
the string that the call returned. If the search or the reading of the remote identity key returns
an error `e`, the step returns the error `InvalidSessionStructure e`. If the record has no such
session, it returns `Ok false`. It returns the session record with each answer.

`reuse_matching_session_new_fresh` states the case of a fresh session record, the value of
`SessionRecord::new_fresh`. It has no current session and no previous session, so the search finds
nothing and the call returns `Ok false` together with the unchanged record. The callers of this
step, `process_prekey` and its helpers, are `async` and call the stores of the application, so the
extraction leaves them out. The order of the steps, and of the store calls between them, is read
from `rust/protocol/src/session.rs`. No statement here proves it.

The proof takes from `libsignal_core.curve.PublicKey.serialize_spec` that the serialization of the
base key returns some bytes. It then unfolds the loop that searches the previous sessions once, on
the empty list.

**Source**: rust/protocol/src/session_core.rs, lines 134:0-163:1 (`reuse_matching_session`) of the
work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Reads the version and the base key of the message and serializes the key. Looks in the session
  record for a session with that version and base key. If there is one, checks that its remote
  identity key is the identity key of the message, and returns `Ok true`, or an `InvalidMessage`
  error if the check fails. Otherwise returns `Ok false`. Returns the session record with the
  answer.

natural language specs:

• If the session record is the fresh record, the call returns `Ok false` and the fresh record.
-/

/-- **Spec theorem for `session_core.reuse_matching_session`**, fresh record: on the fresh session
record, the search finds no session, and the call returns `Ok false` with the same record. -/
theorem reuse_matching_session_new_fresh (m : protocol.PreKeySignalMessage)
    (fresh : state.session.SessionRecord)
    (hf : state.session.SessionRecord.new_fresh = .ok fresh) :
    reuse_matching_session m fresh = .ok (.Ok false, fresh) := by
  simp only [state.session.SessionRecord.new_fresh, Result.ok.injEq] at hf
  subst hf
  obtain ⟨s, hs⟩ : ∃ s, libsignal_core.curve.PublicKey.serialize m.base_key = .ok s := by
    have h := libsignal_core.curve.PublicKey.serialize_spec m.base_key
    cases hx : libsignal_core.curve.PublicKey.serialize m.base_key using Result.cases with
    | ret b => exact ⟨b, rfl⟩
    | vis i k => rw [hx] at h; exact ((WP.spec_vis i k).mp h).elim
    | div => rw [hx] at h; exact (WP.spec_div.mp h).elim
  unfold reuse_matching_session
  simp only [protocol.PreKeySignalMessage.impl.message_version,
    protocol.PreKeySignalMessage.impl.base_key,
    state.session.SessionRecord.promote_matching_session,
    state.session.SessionRecord.find_previous_session,
    state.session.SessionRecord.find_previous_session_loop,
    state.session.SessionRecord.find_previous_session_loop.body, alloc.vec.Vec.len,
    alloc.vec.Vec.from_val, List.length_nil, UScalar.lt_equiv, Usize.ofNatCore_val_eq,
    not_lt_zero, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_ok,
    hs]
  rw [loop]
  simp [lift]

/-- **Spec theorem for `session_core.reuse_matching_session`**, arbitrary session record:
under the two Rust `alloc` outside-crate contracts (`Vec::remove`, `Vec::pop`) and path-guarded
per-input factual trace premises (`hDec`, `hEnc`) on only the `prost` decode/encode calls actually
executed along the taken branch (zero `prost` premises when `current_session` matches; zero encode
premise when `current_session = none` or no archive entry matches; not contracts on `prost` or
generated `SessionStructure` methods), searching `record` for a session matching
`(m.message_version, m.base_key)` preserves the 40-state archive cap conditionally and falls into
one of five exact branches specifying both the returned result and the returned `SessionRecord`:
1. No matching session: returns `(Ok false, record)`.
2. Promoted matching session in `record'` with stored remote identity key equal to
   `m.identity_key`: returns `(Ok true, record')`.
3. Promoted matching session in `record'` with missing or mismatched remote identity key: returns
   `InvalidMessage PreKey` together with the promoted `record'`.
4. `promote_matching_session` error `e`: returns `(Err (InvalidSessionStructure e), record)`.
5. `remote_identity_key` error `e` on the promoted session: returns
   `(Err (InvalidSessionStructure e), record')`.

If an executed `prost` call returns `.fail e` or `.div` in Aeneas `Result`, this success
statement does not apply, and its outcome depends on opaque generated methods about which nothing
is proved or assumed. -/
theorem reuse_matching_session_spec (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hRem : state.session.SessionRecord.VecRemoveContract)
    (hPop : state.session.SessionRecord.VecPopContract)
    (hDec : ∀ s : Slice Std.U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.FindPreviousDecodeTrace record
        (UScalar.cast .U32 m.message_version) s decodePrev)
    (hEnc : ∀ s : Slice Std.U8,
      libsignal_core.curve.PublicKey.serialize m.base_key = .ok s →
      (∀ cur, record.current_session = some cur →
        ¬ state.session.SessionRecord.SessionMatches cur
            (UScalar.cast .U32 m.message_version) s) →
      state.session.SessionRecord.HasFirstArchiveMatch record
        (UScalar.cast .U32 m.message_version) s decodePrev →
      state.session.SessionRecord.PromoteOldEncodeTrace record) :
    reuse_matching_session m record ⦃ res record' =>
      (record.previous_sessions.length ≤ 40 → record'.previous_sessions.length ≤ 40) ∧
      ∃ s : Slice Std.U8,
        libsignal_core.curve.PublicKey.serialize m.base_key = .ok s ∧
        let ver := UScalar.cast .U32 m.message_version
        ( state.session.SessionRecord.promote_matching_session record ver s =
            .ok (.Ok false, record) ∧
          res = .Ok false ∧ record' = record ) ∨
        ( ∃ ss : state.session.SessionState,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            state.session.SessionState.remote_identity_key ss =
              .ok (.Ok (some m.identity_key)) ∧
            res = .Ok true ) ∨
        ( ∃ ss : state.session.SessionState,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            (state.session.SessionState.remote_identity_key ss = .ok (.Ok none) ∨
              ∃ ik, state.session.SessionState.remote_identity_key ss = .ok (.Ok (some ik)) ∧
                ik ≠ m.identity_key) ∧
            res = .Err (.InvalidMessage .PreKey
              "remote identity key not consistent with previously-established session") ) ∨
        ( ∃ e : state.session.InvalidSessionError,
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Err e, record) ∧
            res = .Err (.InvalidSessionStructure e) ∧ record' = record ) ∨
        ( ∃ (ss : state.session.SessionState) (e : state.session.InvalidSessionError),
            state.session.SessionRecord.promote_matching_session record ver s =
              .ok (.Ok true, record') ∧
            record'.current_session = some ss ∧
            state.session.SessionState.remote_identity_key ss = .ok (.Err e) ∧
            res = .Err (.InvalidSessionStructure e) ) ⦄ := by
  sorry

end libsignal_protocol.session_core

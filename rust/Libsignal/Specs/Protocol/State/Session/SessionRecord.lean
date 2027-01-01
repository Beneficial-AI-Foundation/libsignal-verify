/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.State.Session.SessionRecord.PromoteMatchingSession

/-!
# Spec summary: `rust/protocol/src/state/session.rs` (`SessionRecord`)

This file freezes the specifications of `SessionRecord::promote_matching_session` (both the
proved current-session hit case and the full four-branch specification),
`SessionRecord::find_previous_session`, and `SessionRecord::promote_old_session`, together with
their two Rust `alloc` outside-crate leaf contracts, path-guarded factual trace predicates, and
match predicates. Each theorem is restated with `recall` and has a `#guard_msgs` check on the
axioms it depends on.
-/

/-! ## Rust `alloc` leaf contracts, match predicates, and trace predicates -/

/--
info: 'libsignal_protocol.state.session.SessionRecord.VecRemoveContract' depends on axioms:
 [propext,
 Quot.sound,
 alloc.vec.Vec.remove]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.VecRemoveContract

/--
info: 'libsignal_protocol.state.session.SessionRecord.VecPopContract' depends on axioms:
 [propext,
 Quot.sound,
 alloc.vec.Vec.pop]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.VecPopContract

/--
info: 'libsignal_protocol.state.session.SessionRecord.clearedSession' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.clearedSession

/--
info: 'libsignal_protocol.state.session.SessionRecord.PromotedArchive' depends on axioms:
 [propext,
 Quot.sound,
 prost.message.Message.encode_to_vec.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.PromotedArchive

/--
info: 'libsignal_protocol.state.session.SessionRecord.effectiveVersion' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.effectiveVersion

/--
info: 'libsignal_protocol.state.session.SessionRecord.SessionMatches' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.SessionMatches

/--
info: 'libsignal_protocol.state.session.SessionRecord.ArchivePrefixUnmatched' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.error.DecodeError]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.ArchivePrefixUnmatched

/--
info: 'libsignal_protocol.state.session.SessionRecord.FindPreviousDecodeTrace' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.error.DecodeError,
 prost.message.Message.decode.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.FindPreviousDecodeTrace

/--
info: 'libsignal_protocol.state.session.SessionRecord.HasFirstArchiveMatch' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.error.DecodeError]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.HasFirstArchiveMatch

/--
info: 'libsignal_protocol.state.session.SessionRecord.PromoteOldEncodeTrace' depends on axioms:
 [propext,
 Quot.sound,
 prost.message.Message.encode_to_vec.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.PromoteOldEncodeTrace

/-! ## `SessionRecord::promote_matching_session` (current-session hit, zero `sorryAx`) -/

section
open libsignal_protocol.state.session.SessionRecord

open Aeneas Aeneas.Std Result libsignal_protocol in
recall promote_matching_session_current_hit_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (cur : state.session.SessionState) (hcur : self.current_session = some cur)
    (hm : SessionMatches cur version alice_base_key) :
    state.session.SessionRecord.promote_matching_session self version alice_base_key =
      .ok (.Ok true, self)

/--
info: 'libsignal_protocol.state.session.SessionRecord.promote_matching_session_current_hit_spec'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms promote_matching_session_current_hit_spec

end

/-! ## `SessionRecord::find_previous_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionRecord in
recall libsignal_protocol.state.session.SessionRecord.find_previous_session_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hDec : FindPreviousDecodeTrace self version alice_base_key decodePrev) :
    state.session.SessionRecord.find_previous_session self version alice_base_key ⦃ res =>
      (∃ (i : Std.Usize) (st : state.session.SessionState)
          (hi : i.val < self.previous_sessions.length),
        res = .Ok (some (i, st)) ∧
        decodePrev (self.previous_sessions.val[i.val]'hi).slice = .Ok st.session ∧
        SessionMatches st version alice_base_key ∧
        ∀ (j : ℕ) (hj : j < i.val),
          ∃ s, decodePrev (self.previous_sessions.val[j]'(Nat.lt_trans hj hi)).slice = .Ok s ∧
            ¬ SessionMatches ⟨s⟩ version alice_base_key) ∨
      (res = .Ok none ∧
        ∀ (j : ℕ) (hj : j < self.previous_sessions.length),
          ∃ s, decodePrev (self.previous_sessions.val[j]'hj).slice = .Ok s ∧
            ¬ SessionMatches ⟨s⟩ version alice_base_key) ∨
      (∃ (k : ℕ) (hk : k < self.previous_sessions.length) (de : prost.error.DecodeError),
        res = .Err (toStr "failed to decode previous session protobuf") ∧
        decodePrev (self.previous_sessions.val[k]'hk).slice = .Err de ∧
        ∀ (j : ℕ) (hj : j < k),
          ∃ s, decodePrev (self.previous_sessions.val[j]'(Nat.lt_trans hj hk)).slice = .Ok s ∧
            ¬ SessionMatches ⟨s⟩ version alice_base_key) ⦄

/--
info: 'libsignal_protocol.state.session.SessionRecord.find_previous_session_spec'
 depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.find_previous_session_spec

/-! ## `SessionRecord::promote_old_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionRecord in
recall libsignal_protocol.state.session.SessionRecord.promote_old_session_spec
    (self : state.session.SessionRecord) (old_session : Std.Usize)
    (updated_session : state.session.SessionState)
    (hlt : old_session.val < self.previous_sessions.length)
    (hRem : VecRemoveContract) (hPop : VecPopContract)
    (hEnc : PromoteOldEncodeTrace self) :
    state.session.SessionRecord.promote_old_session self old_session updated_session ⦃ self' =>
      self'.current_session = some updated_session ∧
      PromotedArchive self old_session.val self' ∧
      self'.previous_sessions.length ≤ self.previous_sessions.length ∧
      (self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40) ⦄

/--
info: 'libsignal_protocol.state.session.SessionRecord.promote_old_session_spec'
 depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.promote_old_session_spec

/-! ## `SessionRecord::promote_matching_session` -/

open Aeneas Aeneas.Std Result libsignal_protocol libsignal_protocol.state.session.SessionRecord in
recall libsignal_protocol.state.session.SessionRecord.promote_matching_session_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hRem : VecRemoveContract) (hPop : VecPopContract)
    (hDec : (∀ cur, self.current_session = some cur →
        ¬ SessionMatches cur version alice_base_key) →
      FindPreviousDecodeTrace self version alice_base_key decodePrev)
    (hEnc : (∀ cur, self.current_session = some cur →
        ¬ SessionMatches cur version alice_base_key) →
      HasFirstArchiveMatch self version alice_base_key decodePrev →
      PromoteOldEncodeTrace self) :
    state.session.SessionRecord.promote_matching_session self version alice_base_key
      ⦃ res self' =>
        (self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40) ∧
        ( (∃ cur, self.current_session = some cur ∧
            SessionMatches cur version alice_base_key ∧
            res = .Ok true ∧ self' = self) ∨
          ((∀ cur, self.current_session = some cur →
              ¬ SessionMatches cur version alice_base_key) ∧
            ∃ (i : Std.Usize) (st : state.session.SessionState)
              (hi : i.val < self.previous_sessions.length),
              res = .Ok true ∧
              decodePrev (self.previous_sessions.val[i.val]'hi).slice = .Ok st.session ∧
              SessionMatches st version alice_base_key ∧
              (∀ (j : ℕ) (hj : j < i.val),
                ∃ s, decodePrev (self.previous_sessions.val[j]'(Nat.lt_trans hj hi)).slice =
                    .Ok s ∧
                  ¬ SessionMatches ⟨s⟩ version alice_base_key) ∧
              state.session.SessionRecord.promote_old_session self i st = .ok self' ∧
              self'.current_session = some st ∧
              PromotedArchive self i.val self') ∨
          ((∀ cur, self.current_session = some cur →
              ¬ SessionMatches cur version alice_base_key) ∧
            res = .Ok false ∧ self' = self ∧
            ∀ (j : ℕ) (hj : j < self.previous_sessions.length),
              ∃ s, decodePrev (self.previous_sessions.val[j]'hj).slice = .Ok s ∧
                ¬ SessionMatches ⟨s⟩ version alice_base_key) ∨
          ((∀ cur, self.current_session = some cur →
              ¬ SessionMatches cur version alice_base_key) ∧
            ∃ (k : ℕ) (hk : k < self.previous_sessions.length) (de : prost.error.DecodeError),
              res = .Err (toStr "failed to decode previous session protobuf") ∧
              self' = self ∧
              decodePrev (self.previous_sessions.val[k]'hk).slice = .Err de ∧
              ∀ (j : ℕ) (hj : j < k),
                ∃ s, decodePrev (self.previous_sessions.val[j]'(Nat.lt_trans hj hk)).slice =
                    .Ok s ∧
                  ¬ SessionMatches ⟨s⟩ version alice_base_key) ) ⦄

/--
info: 'libsignal_protocol.state.session.SessionRecord.promote_matching_session_spec'
 depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms libsignal_protocol.state.session.SessionRecord.promote_matching_session_spec

/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorems for `SessionRecord` session-promotion functions

`SessionRecord::promote_matching_session` searches a session record for an existing session
matching `(version, alice_base_key)`. It checks `current_session` first (normalizing stored
version `0` to `2` via `SessionState::session_version`). If `current_session` matches, it returns
`Ok true` with the unchanged record. Otherwise it calls `find_previous_session`, which scans
`previous_sessions` from index `0`, protobuf-decoding each archived entry via
`prost::Message::decode`. On the first matching archived entry `(i, promoted)`, it calls
`promote_old_session`, which removes index `i` (`Vec::remove`), archives any existing
`current_session` (`Vec::pop` when the remaining archive length is at least `40`,
`prost::Message::encode_to_vec`, and push/insert at index `0`), and installs `promoted` as
`current_session`. If no entry matches, it returns `Ok false` with `self` unchanged; if protobuf
decoding fails before any match, it returns `Err` with `self` unchanged.

The extracted bodies invoke four opaque outside-crate leaves from Rust `alloc` and `prost`
(`alloc.vec.Vec.remove`, `alloc.vec.Vec.pop`, `prost.message.Message.encode_to_vec.external`,
and `prost.message.Message.decode.external`), plus `encoded_len` for capacity bounds. This file
defines outside-crate contracts for those leaves inside the `Libsignal` layer — including Rust
`Vec` capacity bounds (`≤ Isize.max`) matching `prost` 0.14.4 allocation behavior — and states
the total weakest-precondition specifications for `find_previous_session`, `promote_old_session`,
and `promote_matching_session`, including exact surviving-archive preservation (`PromotedArchive`).

Archive cap preservation is stated conditionally
(`self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40`), because
`archive_current_state_inner` calls `Vec::pop` at most once: an already over-cap archive shrinks
by one rather than dropping immediately to `40`.

**Source**: rust/protocol/src/state/session.rs, lines 770:4-873:5 (`promote_matching_session`,
`find_previous_session`, `promote_old_session`, `promote_state`, `archive_current_state_inner`)
of the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.state.session.SessionRecord

/-- Outside-crate contract on `alloc::vec::Vec::remove` (Rust `alloc`): on an in-bounds index
`i < v.length`, removing element `i` terminates without panicking, returns the element at index
`i`, and returns the vector with element `i` erased. -/
def VecRemoveContract : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize),
    i.val < v.length →
    ∃ (x : T) (v' : alloc.vec.Vec T),
      _root_.alloc.vec.Vec.remove alloc.alloc.Global v i = .ok (x, v') ∧
      v.val[i.val]? = some x ∧
      v'.val = v.val.eraseIdx i.val

/-- Outside-crate contract on `alloc::vec::Vec::pop` (Rust `alloc`): on a non-empty vector,
popping terminates without panicking, returns `some last`, and returns the vector prefix
`v.val.dropLast` with `v.val = v'.val ++ [last]`. -/
def VecPopContract : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    0 < v.length →
    ∃ (x : T) (v' : alloc.vec.Vec T),
      _root_.alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some x, v') ∧
      v'.val = v.val.dropLast ∧
      v.val = v'.val ++ [x]

/-- Outside-crate contract on `prost::Message::encode_to_vec` (`prost` 0.14.4) for
`SessionStructure`: whenever `encoded_len s = .ok n` fits within Rust's `Vec<u8>` allocation
capacity (`(n.val : ℤ) ≤ Isize.max`), encoding terminates without capacity-overflow panic and
returns a serialized byte vector of length `n.val`. -/
def ProstSessionEncodeToVecContract : Prop :=
  ∀ (s : proto.storage.SessionStructure) (n : Std.Usize),
    proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len s = .ok n →
    (n.val : ℤ) ≤ Isize.max →
    ∃ bs : alloc.vec.Vec Std.U8,
      _root_.prost.message.Message.encode_to_vec.external s = .ok bs ∧
      bs.length = n.val

/-- Outside-crate contract on `prost::Message::decode` (`prost` 0.14.4) for `SessionStructure`:
on any byte slice `s` satisfying `1024 * (s.length : ℤ) ≤ Isize.max` (keeping every `Vec<u8>`,
`Vec<Chain>`, and `Vec<MessageKey>` allocation during decoding within `isize::MAX` bytes on both
32-bit and 64-bit targets, since each repeated `Chain` or `MessageKey` wire entry consumes at
least 2 bytes and occupies at most 128 bytes in memory), decoding terminates without
capacity-overflow panic and agrees with the total decoder view `decodePrev`. -/
def ProstSessionDecodeContract
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError) : Prop :=
  ∀ (s : Slice Std.U8),
    1024 * (s.length : ℤ) ≤ Isize.max →
    _root_.prost.message.Message.decode.external (Self := proto.storage.SessionStructure) s =
      .ok (decodePrev s)

/-- Cleared `SessionStructure` produced by `SessionState::clear_unacknowledged_pre_key_message`:
drops both `pending_pre_key` and `pending_kyber_pre_key` while keeping every other field. -/
def clearedSession (st : state.session.SessionState) : proto.storage.SessionStructure :=
  { st.session with pending_pre_key := none, pending_kyber_pre_key := none }

/-- Exact surviving-archive relation for `SessionRecord::promote_old_session` removing archive
index `i`:
* removes entry `i` in order (`L := self.previous_sessions.val.eraseIdx i`);
* when `self.current_session = none`, leaves `L` intact;
* when `self.current_session = some cur`, evicts the tail once if `40 ≤ L.length`, serializes
  `clearedSession cur` with `prost::Message::encode_to_vec`, and prepends the encoded bytes at
  index `0`. -/
def PromotedArchive (self : state.session.SessionRecord) (i : ℕ)
    (self' : state.session.SessionRecord) : Prop :=
  let L := self.previous_sessions.val.eraseIdx i
  match self.current_session with
  | none => self'.previous_sessions.val = L
  | some cur =>
    ∃ bs : alloc.vec.Vec Std.U8,
      _root_.prost.message.Message.encode_to_vec.external (clearedSession cur) = .ok bs ∧
      self'.previous_sessions.val = bs :: (if 40 ≤ L.length then L.dropLast else L)

/-- Effective session version computed by `SessionState::session_version`: stored version `0` is
normalized to `2`, and every other version is kept unchanged. -/
def effectiveVersion (st : state.session.SessionState) : Std.U32 :=
  if st.session.session_version = 0#u32 then 2#u32 else st.session.session_version

/-- Match predicate of `SessionRecord::promote_matching_session`: `st` has effective version
`version` (with `0` normalized to `2`) and stored `alice_base_key` bytes equal to
`alice_base_key`. -/
def SessionMatches (st : state.session.SessionState) (version : Std.U32)
    (alice_base_key : Slice Std.U8) : Prop :=
  effectiveVersion st = version ∧ st.session.alice_base_key.val = alice_base_key.val

/-- **Spec theorem for `SessionRecord::find_previous_session`**: scans `self.previous_sessions`
from index `0` using `decodePrev` and terminates with one of three outcomes:
1. First match: `Ok (some (i, st))` for the least index `i < self.previous_sessions.length` whose
   decoded entry matches `(version, alice_base_key)`, with all earlier entries decoding cleanly to
   non-matching sessions.
2. Exhausted without match: `Ok none`, with every archived entry decoding cleanly to a non-matching
   session.
3. Decode error before any match: `Err "failed to decode previous session protobuf"`, at the least
   index `k` failing to decode while all earlier entries decode cleanly to non-matching sessions. -/
theorem find_previous_session_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hDecBound : ∀ b ∈ self.previous_sessions.val, 1024 * (b.length : ℤ) ≤ Isize.max)
    (hDec : ProstSessionDecodeContract decodePrev) :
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
            ¬ SessionMatches ⟨s⟩ version alice_base_key) ⦄ := by
  sorry

/-- **Spec theorem for `SessionRecord::promote_old_session`**: given an in-bounds archive index
`old_session.val < self.previous_sessions.length`, a capacity bound on encoding any displaced
current session (`hCurEnc`), and the outside-crate contracts for `Vec::remove`, `Vec::pop`, and
`prost::Message::encode_to_vec`, promoting `updated_session` terminates without panicking,
installs `updated_session` as `current_session`, updates `previous_sessions` according to
`PromotedArchive self old_session.val self'` (ordered removal at `old_session`, single conditional
tail eviction at length `≥ 40`, and prepended encoding of `clearedSession cur`), does not increase
archive length, and preserves the 40-state archive cap conditionally
(`self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40`). -/
theorem promote_old_session_spec
    (self : state.session.SessionRecord) (old_session : Std.Usize)
    (updated_session : state.session.SessionState)
    (hlt : old_session.val < self.previous_sessions.length)
    (hCurEnc : ∀ cur, self.current_session = some cur →
      ∃ n : Std.Usize,
        proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len
          (clearedSession cur) = .ok n ∧
        (n.val : ℤ) ≤ Isize.max)
    (hRem : VecRemoveContract) (hPop : VecPopContract)
    (hEnc : ProstSessionEncodeToVecContract) :
    state.session.SessionRecord.promote_old_session self old_session updated_session ⦃ self' =>
      self'.current_session = some updated_session ∧
      PromotedArchive self old_session.val self' ∧
      self'.previous_sessions.length ≤ self.previous_sessions.length ∧
      (self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40) ⦄ := by
  sorry

/-- **Spec theorem for `SessionRecord::promote_matching_session`**: under the decode/encode
capacity bounds (`hCurEnc`, `hDecBound`) and all four outside-crate leaf contracts (`Vec::remove`,
`Vec::pop`, `prost::Message::encode_to_vec`, and `prost::Message::decode`), terminates without
panicking, preserves the 40-state archive cap conditionally, and falls into one of four branches:
1. Current session matches: returns `(Ok true, self)` without scanning `previous_sessions`.
2. Current absent or non-matching and an archived entry matches: promotes the first matching
   archived session `(i, st)` via `promote_old_session`, returning `(Ok true, self')` with
   `self'.current_session = some st` and exact surviving archive `PromotedArchive self i.val self'`.
3. Current absent or non-matching and all archived entries decode without matching: returns
   `(Ok false, self)`.
4. Current absent or non-matching and an archived entry fails to decode before any match: returns
   `(Err "failed to decode previous session protobuf", self)`. -/
theorem promote_matching_session_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (hCurEnc : ∀ cur, self.current_session = some cur →
      ∃ n : Std.Usize,
        proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len
          (clearedSession cur) = .ok n ∧
        (n.val : ℤ) ≤ Isize.max)
    (hDecBound : ∀ b ∈ self.previous_sessions.val, 1024 * (b.length : ℤ) ≤ Isize.max)
    (hRem : VecRemoveContract) (hPop : VecPopContract)
    (hEnc : ProstSessionEncodeToVecContract)
    (hDec : ProstSessionDecodeContract decodePrev) :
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
                  ¬ SessionMatches ⟨s⟩ version alice_base_key) ) ⦄ := by
  sorry

end libsignal_protocol.state.session.SessionRecord

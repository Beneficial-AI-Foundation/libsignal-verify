/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs
import Libsignal.Proofs.Subtle.ConstantTimeEq

/-! # Spec theorems for `SessionRecord` session-promotion functions

`SessionRecord::promote_matching_session` searches a session record for an existing session
matching `(version, alice_base_key)`. It checks `current_session` first (normalizing stored
version `0` to `2` via `SessionState::session_version`). If `current_session` matches, it returns
`Ok true` with the unchanged record without scanning `previous_sessions` or calling any `prost`
or `alloc` leaf (`promote_matching_session_current_hit_spec`, proved without `sorry`). Otherwise
it calls `find_previous_session`, which scans `previous_sessions` from index `0`, protobuf-decoding
each archived entry via `prost::Message::decode`. On the first matching archived entry
`(i, promoted)`, it calls `promote_old_session`, which removes index `i` (`Vec::remove`), archives
any existing `current_session` (`Vec::pop` when the remaining archive length is at least `40`,
`prost::Message::encode_to_vec`, and push/insert at index `0`), and installs `promoted` as
`current_session`. If no entry matches, it returns `Ok false` with `self` unchanged; if protobuf
decoding fails before any match, it returns `Err` with `self` unchanged.

The extracted bodies invoke two outside-crate `alloc` leaves (`alloc.vec.Vec.remove` and
`alloc.vec.Vec.pop`) and two opaque `prost::Message` trait-default leaves
(`prost.message.Message.encode_to_vec.external` and `prost.message.Message.decode.external`),
which dispatch to opaque generated `SessionStructure` methods. This file defines outside-crate
contracts only for the two Rust `alloc` leaves (`VecRemoveContract` and `VecPopContract`). For
the two `prost` leaves, it states no contract and no outside-crate assumption; instead, the
deferred weakest-precondition specifications take path-guarded per-input factual trace premises
(`FindPreviousDecodeTrace`, `PromoteOldEncodeTrace`) restricted strictly to the `decode.external`
calls on prefix-reached archive entries and the `encode_to_vec.external (clearedSession cur)` call
when a non-matching `current_session = some cur` is displaced by a matching archived entry. These
trace premises never enter any security headline or premise record. If an executed `prost` call
fails (`.fail e`) or diverges (`.div`) in Aeneas `Result`, no success statement here applies, and
its outcome depends on opaque generated methods about which nothing is proved or assumed.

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

/-- Prefix-reach predicate for `SessionRecord::find_previous_session` at archive index `j`:
every strictly earlier archived entry `j' < j` decodes under `decodePrev` to `.Ok s` with
`¬ SessionMatches ⟨s⟩ version alice_base_key`. -/
def ArchivePrefixUnmatched (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError)
    (j : ℕ) (hj : j ≤ self.previous_sessions.length) : Prop :=
  ∀ (j' : ℕ) (hj' : j' < j),
    ∃ s, decodePrev (self.previous_sessions.val[j']'(Nat.lt_of_lt_of_le hj' hj)).slice = .Ok s ∧
      ¬ SessionMatches ⟨s⟩ version alice_base_key

/-- Per-input factual trace premise on executed `prost::Message::decode` calls during
`find_previous_session`: for every archived index `j` actually reached by the scan (satisfying
`ArchivePrefixUnmatched`), `decode.external` on entry `j` returns `.ok (decodePrev ...)`.
Entries after the first match or first decode error are unconstrained. This is a path-guarded
factual observation on executed calls, not a contract on `prost` or generated `SessionStructure`
methods. -/
def FindPreviousDecodeTrace (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError) : Prop :=
  ∀ (j : ℕ) (hj : j < self.previous_sessions.length),
    ArchivePrefixUnmatched self version alice_base_key decodePrev j (Nat.le_of_lt hj) →
    _root_.prost.message.Message.decode.external (Self := proto.storage.SessionStructure)
      (self.previous_sessions.val[j]'hj).slice =
      .ok (decodePrev (self.previous_sessions.val[j]'hj).slice)

/-- Existence of a first matching archived entry under `decodePrev`: some index
`i < self.previous_sessions.length` whose prefix is unmatched (`ArchivePrefixUnmatched`) and
whose decoded entry matches `(version, alice_base_key)`. -/
def HasFirstArchiveMatch (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (decodePrev : Slice Std.U8 →
      core.result.Result proto.storage.SessionStructure prost.error.DecodeError) : Prop :=
  ∃ (i : ℕ) (hi : i < self.previous_sessions.length) (s : proto.storage.SessionStructure),
    ArchivePrefixUnmatched self version alice_base_key decodePrev i (Nat.le_of_lt hi) ∧
    decodePrev (self.previous_sessions.val[i]'hi).slice = .Ok s ∧
    SessionMatches ⟨s⟩ version alice_base_key

/-- Per-input factual trace premise on the executed `prost::Message::encode_to_vec` call when
`promote_old_session` archives a displaced `current_session`: whenever
`self.current_session = some cur`, `encode_to_vec.external (clearedSession cur)` returns `.ok bs`
for some byte vector `bs`. Holds vacuously when `self.current_session = none`. This is a
path-guarded factual observation on the executed call, not a contract on `prost` or generated
`SessionStructure` methods. -/
def PromoteOldEncodeTrace (self : state.session.SessionRecord) : Prop :=
  ∀ cur, self.current_session = some cur →
    ∃ bs : alloc.vec.Vec Std.U8,
      _root_.prost.message.Message.encode_to_vec.external (clearedSession cur) = .ok bs

/-- **Spec theorem for `SessionRecord::promote_matching_session`**, current-session hit
(zero `prost` and zero `alloc` premises, proved without `sorry`): when
`self.current_session = some cur` matches `(version, alice_base_key)`,
`promote_matching_session` returns `.ok (.Ok true, self)` directly without scanning
`previous_sessions` or calling `promote_old_session`. -/
theorem promote_matching_session_current_hit_spec
    (self : state.session.SessionRecord) (version : Std.U32)
    (alice_base_key : Slice Std.U8)
    (cur : state.session.SessionState) (hcur : self.current_session = some cur)
    (hm : SessionMatches cur version alice_base_key) :
    state.session.SessionRecord.promote_matching_session self version alice_base_key =
      .ok (.Ok true, self) := by
  obtain ⟨hv, hk⟩ := hm
  have hs : alice_base_key = alloc.vec.Vec.deref cur.session.alice_base_key := by
    rw [Slice.eq_iff]
    rw [alloc.vec.Vec.deref, Slice.from_val]
    exact hk.symm
  have hct := _root_.Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice
    alice_base_key alice_base_key rfl
  simp only [ite_true] at hct
  have hfrom := Bool.Insts.CoreConvertFromChoice.from_spec 1#u8 (Or.inr rfl)
  have hb : Bool.Insts.CoreConvertFromChoice.from 1#u8 = ok true := by
    cases hres : Bool.Insts.CoreConvertFromChoice.from 1#u8 with
    | ret b =>
      rw [hres] at hfrom
      change Aeneas.Std.WP.spec (ok b) _ at hfrom
      rw [Aeneas.Std.WP.spec_ok] at hfrom
      rw [hfrom]; rfl
    | vis e k => rw [hres] at hfrom; simp at hfrom
    | div => rw [hres] at hfrom; simp at hfrom
  unfold state.session.SessionRecord.promote_matching_session
  rw [hcur]
  simp only [state.session.SessionState.session_version, state.session.SessionState.alice_base_key,
    ← hs]
  unfold effectiveVersion at hv
  by_cases h0 : cur.session.session_version = 0#u32
  · simp only [h0, ↓reduceIte] at hv
    subst hv
    rw [h0]
    split
    · simp [core.result.Result.Insts.CoreOpsTry.branch, hct, core.convert.IntoFrom.into, hb]
    · rename_i hne; exact absurd rfl hne
  · simp only [h0, ↓reduceIte] at hv
    subst hv
    split
    · rename_i heq; exact absurd heq h0
    · simp [core.result.Result.Insts.CoreOpsTry.branch, hct, core.convert.IntoFrom.into, hb]

/-- **Spec theorem for `SessionRecord::find_previous_session`**: under the path-guarded factual
trace premise `FindPreviousDecodeTrace` on prefix-reached `decode.external` calls (not a contract
on `prost` or generated `SessionStructure` methods), scans `self.previous_sessions` from index
`0` using `decodePrev` and terminates with one of three outcomes:
1. First match: `Ok (some (i, st))` for the least index `i < self.previous_sessions.length` whose
   decoded entry matches `(version, alice_base_key)`, with all earlier entries decoding cleanly to
   non-matching sessions.
2. Exhausted without match: `Ok none`, with every archived entry decoding cleanly to a non-matching
   session.
3. Decode error before any match: `Err "failed to decode previous session protobuf"`, at the least
   index `k` failing to decode while all earlier entries decode cleanly to non-matching sessions.

If a prefix-reached `decode.external` call returns `.fail e` or `.div` in Aeneas `Result`, this
success statement does not apply, and its outcome depends on opaque generated methods about which
nothing is proved or assumed. -/
theorem find_previous_session_spec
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
            ¬ SessionMatches ⟨s⟩ version alice_base_key) ⦄ := by
  sorry

/-- **Spec theorem for `SessionRecord::promote_old_session`**: given an in-bounds archive index
`old_session.val < self.previous_sessions.length`, the two Rust `alloc` outside-crate contracts
(`Vec::remove`, `Vec::pop`), and the path-guarded factual trace premise `PromoteOldEncodeTrace`
(vacuous when `self.current_session = none`; not a contract on `prost` or generated
`SessionStructure` methods), promoting `updated_session` installs `updated_session` as
`current_session`, updates `previous_sessions` according to
`PromotedArchive self old_session.val self'` (ordered removal at `old_session`, single conditional
tail eviction at length `≥ 40`, and prepended encoding of `clearedSession cur`), does not increase
archive length, and preserves the 40-state archive cap conditionally
(`self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40`).

If `self.current_session = some cur` and `encode_to_vec.external (clearedSession cur)` returns
`.fail e` or `.div` in Aeneas `Result`, this success statement does not apply, and its outcome
depends on opaque generated methods about which nothing is proved or assumed. -/
theorem promote_old_session_spec
    (self : state.session.SessionRecord) (old_session : Std.Usize)
    (updated_session : state.session.SessionState)
    (hlt : old_session.val < self.previous_sessions.length)
    (hRem : VecRemoveContract) (hPop : VecPopContract)
    (hEnc : PromoteOldEncodeTrace self) :
    state.session.SessionRecord.promote_old_session self old_session updated_session ⦃ self' =>
      self'.current_session = some updated_session ∧
      PromotedArchive self old_session.val self' ∧
      self'.previous_sessions.length ≤ self.previous_sessions.length ∧
      (self.previous_sessions.length ≤ 40 → self'.previous_sessions.length ≤ 40) ⦄ := by
  sorry

/-- **Spec theorem for `SessionRecord::promote_matching_session`**: under the two Rust `alloc`
outside-crate contracts (`Vec::remove`, `Vec::pop`) and path-guarded per-input factual trace
premises (`hDec`, `hEnc`) on only the `prost` calls actually executed along the taken branch
(both vacuous on Branch 1, where `promote_matching_session_current_hit_spec` also holds without
`hRem` or `hPop`; `hEnc` also vacuous on `current_session = none` and Branches 3–4; not contracts
on `prost` or generated `SessionStructure` methods), preserves the 40-state archive cap
conditionally and falls into one of four branches:
1. Current session matches: returns `(Ok true, self)` without scanning `previous_sessions`.
2. Current absent or non-matching and an archived entry matches: promotes the first matching
   archived session `(i, st)` via `promote_old_session`, returning `(Ok true, self')` with
   `self'.current_session = some st` and exact surviving archive `PromotedArchive self i.val self'`.
3. Current absent or non-matching and all archived entries decode without matching: returns
   `(Ok false, self)`.
4. Current absent or non-matching and an archived entry fails to decode before any match: returns
   `(Err "failed to decode previous session protobuf", self)`.

If an executed `prost` call returns `.fail e` or `.div` in Aeneas `Result`, this success
statement does not apply, and its outcome depends on opaque generated methods about which nothing
is proved or assumed. -/
theorem promote_matching_session_spec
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
                  ¬ SessionMatches ⟨s⟩ version alice_base_key) ) ⦄ := by
  sorry

end libsignal_protocol.state.session.SessionRecord

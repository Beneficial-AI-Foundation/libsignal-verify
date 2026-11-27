/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRefinement
import Protocols.PQXDH.CallerSteps
import Protocols.PQXDH.SessionSetup
import ProtocolsTest.PQXDH.FaultFixtures

/-!
# Fault fixtures for the steps of the callers

The statements of `Protocols/PQXDH/CallerRefinement.lean` say that the completion event of the
callers' honest run has probability `1` and that the joint key-record event has probability at
least `1 - δ`, and the statement of `Protocols/PQXDH/SessionSetup.lean` says that the session
set-up completes with probability `1`. These fixtures check that none of the events holds for
broken entry points. They run the callers' steps on the three broken entry points of
`ProtocolsTest/PQXDH/FaultFixtures.lean`, which always panic, always return an error or never
terminate, and prove that the completion and joint key-record events, and the set-up event, then
have probability `0`, so that the statements fail for every `δ < 1`.

The argument needs only that the initiator's entry point never returns an agreement
(`EntryPoints.NeverAgrees`): then Alice's run never returns keys, and the honest run never reaches
Bob. The fixtures assume no contract and hold for all inputs and all answers of the stores.

The step functions `aliceStep` and `bobStep` return the exact error of a step. The fixtures
`alice_trust_error_observed` and `bob_trust_error_observed` show that the error of the trust
answer is the returned error, with the state that the step had when it stopped. The fixtures
`alice_wrong_error_fails` and `bob_wrong_error_fails` show that this value is not related to
another error by the relation of the refinement statements, `FaultsOr` along equality. So a
model that returns another error does not satisfy those statements.
`rngTotal_witness` gives a generator and a domain that satisfy the three premises on the
generator that the statements take.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- A step of `CallerM` that returns a value with the state `s₁` and is followed by a
continuation: the run of the whole is the run of the continuation on that value and state. -/
private theorem callerM_run_bind_ok {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (a : α) (hx : (ExceptT.run x) s = .ok (.ok a, s₁)) :
    (ExceptT.run (x >>= f)) s = (ExceptT.run (f a)) s₁ := by
  rw [ExceptT.run_bind]
  change StateT.run (ExceptT.run x >>= _) s = _
  rw [StateT.run_bind]
  have hx' : StateT.run (ExceptT.run x) s = .ok (.ok a, s₁) := hx
  rw [hx']
  simp [bind_tc_eq]
  rfl

/-- A step of `CallerM` that returns an error stops the run with that error and its state, whatever
follows. -/
private theorem callerM_run_bind_error {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (e : error.SignalProtocolError) (hx : (ExceptT.run x) s = .ok (.error e, s₁)) :
    (ExceptT.run (x >>= f)) s = .ok (.error e, s₁) := by
  rw [ExceptT.run_bind]
  change StateT.run (ExceptT.run x >>= _) s = _
  rw [StateT.run_bind]
  have hx' : StateT.run (ExceptT.run x) s = .ok (.error e, s₁) := hx
  rw [hx']
  simp [bind_tc_eq]
  rfl

/-- A computation of `Result` that returns `a` and is lifted into `CallerM` returns `a` and leaves
the state. -/
private theorem callerM_run_liftM {σ α : Type} (x : Result α) (a : α) (hx : x = .ok a) (s : σ) :
    (ExceptT.run (liftM x : CallerM σ α)) s = .ok (.ok a, s) := by
  subst hx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk]
  change (StateT.map Except.ok (StateT.lift (Result.ok a))) s = _
  simp [StateT.map, StateT.lift, bind_tc_eq, pure_tc_eq]

/-- A value lifted from `Except` into `CallerM` is returned and leaves the state. -/
private theorem callerM_run_liftExcept_ok {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run
        (liftExcept (Except.ok a : Except error.SignalProtocolError α) : CallerM σ α)) s =
      .ok (.ok a, s) := by
  rfl

/-- An error lifted from `Except` into `CallerM` is returned and leaves the state. -/
private theorem callerM_run_liftExcept_error {σ α : Type} (e : error.SignalProtocolError) (s : σ) :
    (ExceptT.run
        (liftExcept (Except.error e : Except error.SignalProtocolError α) : CallerM σ α)) s =
      .ok (.error e, s) := by
  rfl

/-- A step of `CallerM` that returns a value and is followed by a continuation: if the whole
returns a value with the state `s'`, the first step returned some value with a state `s₁`, and the
continuation returned that value with `s'` from `s₁`. -/
private theorem callerM_bind_ok {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β) (s : σ)
    (b : β) (s' : σ) (h : (ExceptT.run (x >>= f)) s = .ok (.ok b, s')) :
    ∃ a s₁, (ExceptT.run x) s = .ok (.ok a, s₁) ∧ (ExceptT.run (f a)) s₁ = .ok (.ok b, s') := by
  rw [ExceptT.run_bind] at h
  change StateT.run (ExceptT.run x >>= _) s = _ at h
  rw [StateT.run_bind] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h
  cases r with
  | error e => simp [pure_tc_eq] at h2
  | ok a => exact ⟨a, s₁, h1, h2⟩

/-- If the initiator's entry point never returns an agreement, Alice's run never returns one, for
any answers of her stores. -/
theorem aliceSteps_ne_some {E : EntryPoints Rand} (hE : E.NeverAgrees) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (t : Answer Bool) (ikp : Answer IdKeyPair)
    (stored : Answer (Option state.session.SessionRecord)) (B : state.bundle.PreKeyBundle)
    (R : Rand) (a : AliceView Rand) :
    aliceSteps E rng crng addrA addrB t ikp stored B R ≠ .ok (some a) := by
  intro h
  unfold aliceSteps at h
  simp only [bind_eq_ok_iff, pure_tc_eq] at h
  obtain ⟨⟨v, s⟩, h1, h2⟩ := h
  cases v with
  | error e => simp [Except.toOption] at h2
  | ok a' =>
    unfold aliceStep at h1
    dsimp only at h1
    iterate 19 (obtain ⟨_, _, -, h1⟩ := callerM_bind_ok _ _ _ _ _ h1)
    obtain ⟨ag, s₁, h20, -⟩ := callerM_bind_ok _ _ _ _ _ h1
    unfold updateFromCall at h20
    simp only [ExceptT.run_mk, bind_eq_ok_iff, pure_tc_eq] at h20
    obtain ⟨⟨v, s'⟩, hv, hv2⟩ := h20
    cases v with
    | Ok ag' => exact hE _ _ _ _ ag' s' hv
    | Err e => simp [answerExcept] at hv2

/-- If the initiator's entry point never returns an agreement, the honest run of the callers
followed by any continuation returns nothing. -/
theorem callerRunWith_none {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) {α : Type}
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) :
    ∀ x ∈ support (callerRunWith P E c finish), x = none := by
  intro x hx
  unfold callerRunWith at hx
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨_, -, sig₁, -, hx⟩ := hx
  cases sig₁ with
  | Err e => simpa using hx
  | Ok σ₁ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨⟨pq, sig₂⟩, -, hx⟩ := hx
  cases sig₂ with
  | Err e => simpa using hx
  | Ok σ₂ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨R, -, al, hal, hx⟩ := hx
  rw [mem_support_liftResult] at hal
  cases al with
  | none => simpa using hx
  | some a => exact absurd hal (aliceSteps_ne_some hE _ _ _ _ _ _ _ _ _ a)

/-- If the initiator's entry point never returns an agreement, the honest run of the callers
returns nothing. -/
theorem callerRun_none {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    ∀ x ∈ support (callerRun P E c), x = none :=
  callerRunWith_none hE P c _

/-- The completion event has probability `0` when the initiator never returns an agreement. -/
theorem callerCompletionExp_eq_zero {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    rustRuntime.evalDist (callerCompletionExp P E c) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerCompletionExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨x, hx, h⟩ := h
  rw [callerRun_none hE P c x hx] at h
  simp at h

/-- The joint key-record event has probability `0` when the initiator never returns an
agreement. -/
theorem callerJointKeyExp_eq_zero {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    rustRuntime.evalDist (callerJointKeyExp P E c) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerJointKeyExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨x, hx, h⟩ := h
  rw [callerRun_none hE P c x hx] at h
  simp at h

/-- The set-up event has probability `0` when the initiator never returns an agreement. -/
theorem setup_neverAgrees_zero (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    {E : EntryPoints Rand} (hE : E.NeverAgrees) :
    rustRuntime.evalDist (sessionSetupExp P E c) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [sessionSetupExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨x, hx, h⟩ := h
  rw [callerRunWith_none hE P c _ x hx] at h
  simp at h

/-- Entry points that never return an agreement fail both statements at the level of the
callers: completion does not hold with probability `1`, and for every `δ < 1` joint key-record
agreement does not hold with probability at least `1 - δ`. -/
theorem caller_fails_of_neverAgrees {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerCompletionExp P E c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P E c) {true} := by
  refine ⟨?_, ?_⟩
  · rw [callerCompletionExp_eq_zero hE P c]
    exact zero_ne_one
  · rw [callerJointKeyExp_eq_zero hE P c]
    exact not_one_sub_le_zero hδ

/-- The always-panic fixture at the level of the callers. -/
theorem caller_alwaysPanic_fails (P : Params Rand Msg C IdC IdK) (c : CallerInputs) {δ : ℝ≥0∞}
    (hδ : δ < 1) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.alwaysPanic c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.alwaysPanic c) {true} :=
  caller_fails_of_neverAgrees EntryPoints.alwaysPanic_neverAgrees P c hδ

/-- The always-error fixture at the level of the callers: entry points that always return the
protocol error `e`. -/
theorem caller_alwaysError_fails (e : error.SignalProtocolError) (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerCompletionExp P (EntryPoints.alwaysError e) c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P (EntryPoints.alwaysError e) c) {true} :=
  caller_fails_of_neverAgrees (EntryPoints.alwaysError_neverAgrees e) P c hδ

/-- The always-diverge fixture at the level of the callers. -/
theorem caller_alwaysDiverge_fails (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.alwaysDiverge c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.alwaysDiverge c) {true} :=
  caller_fails_of_neverAgrees EntryPoints.alwaysDiverge_neverAgrees P c hδ

/-- When Alice's trust answer is the error `e`, her step returns that error as an ordinary value,
with the generator state `R` that she started with, whatever the other answers and the entry
points. -/
theorem alice_trust_error_observed (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) (e : error.SignalProtocolError) :
    aliceStep E rng crng addrA addrB (.Err e) ikpA stored B R = .ok (.error e, R) := by
  unfold aliceStep
  dsimp only
  rw [callerM_run_bind_ok _ _ _ _ (core.result.Result.Ok B.identity_key)
    (callerM_run_liftM (state.bundle.PreKeyBundle.impl.identity_key B)
      (core.result.Result.Ok B.identity_key) rfl R)]
  simp only [answerExcept]
  rw [callerM_run_bind_ok _ _ _ _ B.identity_key (callerM_run_liftExcept_ok B.identity_key R)]
  exact callerM_run_bind_error _ _ _ _ e (callerM_run_liftExcept_error e R)

/-- When Bob's trust answer is the error `e`, his step returns that error as an ordinary value,
with the session record that he started with, whatever the stores, the message and the entry
points. -/
theorem bob_trust_error_observed (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (e : error.SignalProtocolError) :
    bobStep E addrA addrB (.Err e) S m record = .ok (.error e, record) := by
  unfold bobStep
  dsimp only
  simp only [answerExcept]
  exact callerM_run_bind_error _ _ _ _ e (callerM_run_liftExcept_error e record)

/-- The error that Alice's step returns for a trust answer `InvalidPreKeyId` is not related, by
equality, to the error `InvalidSignedPreKeyId`: the relation of `aliceStep_refines` rejects a model
that returns the wrong error. -/
theorem alice_wrong_error_fails (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) :
    ¬ FaultsOr
      (aliceStep E rng crng addrA addrB (.Err .InvalidPreKeyId) ikpA stored B R) Eq
      ((.error .InvalidSignedPreKeyId, R) :
        Except error.SignalProtocolError (AliceView Rand) × Rand) := by
  intro h
  have h1 := h _ (alice_trust_error_observed E rng crng addrA addrB ikpA stored B R
    .InvalidPreKeyId)
  simp at h1

/-- The error that Bob's step returns for a trust answer `InvalidPreKeyId` is not related, by
equality, to the error `InvalidSignedPreKeyId`: the relation of `bobStep_refines` rejects a model
that returns the wrong error. -/
theorem bob_wrong_error_fails (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord) :
    ¬ FaultsOr (bobStep E addrA addrB (.Err .InvalidPreKeyId) S m record) Eq
      ((.error .InvalidSignedPreKeyId, record) :
        Except error.SignalProtocolError (Option BobView) × state.session.SessionRecord) := by
  intro h
  have h1 := h _ (bob_trust_error_observed E addrA addrB S m record .InvalidPreKeyId)
  simp at h1

/-- A generator whose methods return zero and leave the state and the buffer. -/
def unitCore : rand_core_1.RngCore Unit where
  next_u32 r := .ok (0#u32, r)
  next_u64 r := .ok (0#u64, r)
  fill_bytes r buf := .ok (r, buf)

/-- The generator `unitCore`, as the two instances that the statements take, with the domain of all
states and a law of coins on it, satisfies the totality premise on each instance and the premise
on the coins. -/
theorem rngTotal_witness :
    let crng : rand_core_1.CryptoRng Unit := ⟨unitCore⟩
    let rng : rand.rng.Rng Unit := ⟨unitCore⟩
    let coins : ProbComp Unit := pure ()
    let Dom : Unit → Prop := fun _ => True
    RngTotal crng.RngCoreInst Dom ∧ RngTotal rng.rand_core_1RngCoreInst Dom ∧
      ∀ r ∈ support coins, Dom r := by
  intro crng rng coins Dom
  refine ⟨?_, ?_, fun _ _ => trivial⟩ <;>
    · intro r _
      simp [unitCore, WP.spec_ok, crng, rng, Dom]

end Protocols.PQXDH

/-! ## Dependencies of the fixtures

No fixture depends on a stub or on a theorem whose proof is deferred. The other constants are
leaves of the extraction without a body that the definitions of the callers' steps, of the honest
run and of the set-up mention. The fixtures assume nothing about them. -/

/--
info: 'Protocols.PQXDH.aliceSteps_ne_some' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceSteps_ne_some

/--
info: 'Protocols.PQXDH.callerRunWith_none' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerRunWith_none

/--
info: 'Protocols.PQXDH.callerRun_none' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerRun_none

/--
info: 'Protocols.PQXDH.callerCompletionExp_eq_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerCompletionExp_eq_zero

/--
info: 'Protocols.PQXDH.callerJointKeyExp_eq_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerJointKeyExp_eq_zero

/--
info: 'Protocols.PQXDH.setup_neverAgrees_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.setup_neverAgrees_zero

/--
info: 'Protocols.PQXDH.caller_fails_of_neverAgrees' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.caller_fails_of_neverAgrees

/--
info: 'Protocols.PQXDH.caller_alwaysPanic_fails' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.caller_alwaysPanic_fails

/--
info: 'Protocols.PQXDH.caller_alwaysError_fails' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.caller_alwaysError_fails

/--
info: 'Protocols.PQXDH.caller_alwaysDiverge_fails' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.caller_alwaysDiverge_fails

/--
info: 'Protocols.PQXDH.alice_trust_error_observed' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.alice_trust_error_observed

/--
info: 'Protocols.PQXDH.bob_trust_error_observed' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bob_trust_error_observed

/--
info: 'Protocols.PQXDH.alice_wrong_error_fails' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.alice_wrong_error_fails

/--
info: 'Protocols.PQXDH.bob_wrong_error_fails' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bob_wrong_error_fails

/--
info: 'Protocols.PQXDH.unitCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.unitCore

/--
info: 'Protocols.PQXDH.rngTotal_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.rngTotal_witness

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
`alice_wrong_error_fails` and `bob_wrong_error_fails` show that `FaultsOr` along equality does not
relate this value to a value with another error.
`rngTotal_witness` gives a generator and a domain that satisfy the three premises on the
generator that the statements take.

On the branch where the trust answer is an error, the conclusions of `aliceStep_refines`,
`bobStep_refines` and `aliceStep_refines_dist` hold, with their own relations, the extracted entry
points and the model's steps at `codeOps P` (`aliceStep_refines_trustError`,
`bobStep_refines_trustError`, `aliceStep_dist_trustError`). On that branch the code returns a value,
so the statements do not hold only because the code faults, and their relations reject a model
with another error (`aliceStep_dist_wrongError`, and the last conjuncts of the two step fixtures)
or, for Alice, another generator state (`aliceStep_refines_trustError`). No fixture reaches a
branch on which an extracted step returns a view. `callerRun_refines_content` shows what the
conclusion of `callerRun_refines` forces on a pair of views that the code's run returns; it takes
that conclusion as a premise.

`code_derive_distinguishes_macs` shows that the conclusion of `code_derive_spec` fails for at least
one of the two constant MAC interfaces `constantMac 0` and `constantMac 1`, so that its HKDF
premise does work. `drawFaultParams` is a parameter record whose generator never terminates when
Alice's key generation reads it. On it the draw requirement of `code_requirements` fails, and both
Kyber bounds with `δ = 0` of `code_same_delta` fail (`draw_fault_breaks_validity`,
`draw_fault_breaks_both_delta_bounds`).

`sessionSetupExp_sound` shows that the experiment of `sessionSetup_completion` can return `true`
only if both start steps returned a session on some bundle, Kyber key pair and view of Alice, and
`initialState_domain_inhabited` gives a parameter record that meets the premises that
`InitialStateContract` puts on its input. No fixture shows that a contract on a function without a
body holds.
-/

open OracleSpec OracleComp ENNReal
open OracleComp.ProgramLogic.Relational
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
equality, to the error `InvalidSignedPreKeyId`: `FaultsOr` along equality rejects a value written
by hand with the wrong error and the same state. The relation of `aliceStep_refines` and the
model's step are tested by `aliceStep_refines_trustError`. -/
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
equality, to the error `InvalidSignedPreKeyId`: `FaultsOr` along equality rejects a value written
by hand with the wrong error and the same record. The relation of `bobStep_refines` and the
model's step are tested by `bobStep_refines_trustError`. -/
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
states and a distribution of coins on it, satisfies the totality premise on each instance and the
premise on the coins. -/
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

/-! ## The step statements on the branch of a trust error -/

/-- The model's step for Alice on a trust answer that is an error returns that error with the tag
`start`, for every operations. -/
private theorem model_aliceStep_error {t : Protocols.Models.PQXDHGen.Types}
    (o : Protocols.Models.PQXDHGen.Ops t) (a b : t.Addr) (e : t.Err)
    (identity : Protocols.Models.PQXDHGen.Ans t (Protocols.Models.PQXDHGen.EC t))
    (stored : Protocols.Models.PQXDHGen.Ans t (Option t.Record))
    (bundle : Protocols.Models.PQXDHGen.Bundle t)
    (key : Protocols.Models.PQXDHGen.Ans t (Protocols.Models.PQXDHGen.EC t))
    (enc : Protocols.Models.PQXDHGen.Ans t (t.Bytes × t.CT)) :
    Protocols.Models.PQXDHGen.aliceStep o a b (.error e) identity stored bundle key enc =
      (.error e, .start) := rfl

/-- The model's step for Bob on a trust answer that is an error returns that error with the
record he started with, for every operations. -/
private theorem model_bobStep_error {t : Protocols.Models.PQXDHGen.Types}
    (o : Protocols.Models.PQXDHGen.Ops t) (a b : t.Addr) (e : t.Err)
    (s : Protocols.Models.PQXDHGen.Stores t) (m : Protocols.Models.PQXDHGen.Wire t)
    (record : t.Record) :
    Protocols.Models.PQXDHGen.bobStep o a b (.error e) s m record = (.error e, record) := rfl

/-- A value that the code can return is related, by the relation of the refinement, to a value
that the model can return. -/
private theorem refines_support {α β : Type} {x : RustOracleComp unifSpec α} {R : α → β → Prop}
    {y : ProbComp β} (h : Refines x R y) {a : α} (ha : Except.ok a ∈ support x.run) :
    ∃ b ∈ support y, R a b := by
  have hle := prEvent_le_of_relTriple h (p := fun v => v = .ok a) (q := fun b => R a b)
    (by rintro v b hvb rfl; exact hvb)
  have hpos : 0 < Pr{let v ← x.run}[v = .ok a] := (prEvent_pos_iff _ _).2 ⟨_, ha, rfl⟩
  exact (prEvent_pos_iff _ _).1 (lt_of_lt_of_le hpos hle)

/-- On a trust answer that is the error `e`, the conclusion of `aliceStep_refines` holds, at the
extracted entry points, with its relation and the model's step at `codeOps P`. The code's step
returns a value here, so the statement does not hold because the code faults. The relation
accepts only the error `e` and the state `R` against the model's tag `start`. This says nothing
about a step that reaches an outside function or returns a view. -/
theorem aliceStep_refines_trustError (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (ikpA : Answer IdKeyPair)
    (stored : Answer (Option state.session.SessionRecord)) (B : state.bundle.PreKeyBundle)
    (R : Rand) (e : error.SignalProtocolError) :
    let x := aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
      addrA addrB (.Err e) ikpA stored B R
    let pk := B.kyber_pre_key.public_key
    let z := codeAliceDraw P pk R
    let w := Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (answerExcept (.Err e))
      ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B) z.1 z.2
    (FaultsOr x (ExitRel aliceRep (stateAt P pk R)) w ∧
      ∀ a s, x = .ok (.ok a, s) →
        a.ekA = a.params.our_ephemeral_key_pair ∧
        a.r₁ = stateAt P pk R .generated ∧ a.r' = s) ∧
    ∀ (e' : error.SignalProtocolError) (st : Protocols.Models.PQXDHGen.AliceExit → Rand),
      FaultsOr x (ExitRel aliceRep st) (.error e', w.2) → e' = e ∧ st .start = R := by
  intro x pk z w
  have hx : x = .ok (.error e, R) := alice_trust_error_observed _ _ _ _ _ _ _ _ _ e
  have hw : w = (.error e, .start) := model_aliceStep_error _ _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv
    rw [hx] at hv
    obtain rfl : (Except.error e, R) = v := by simpa using hv
    rw [hw]
    exact ⟨rfl, rfl⟩
  · intro a s h
    rw [hx] at h
    simp at h
  · intro e' st h
    have h1 := h _ hx
    rw [hw] at h1
    obtain ⟨h2, h3⟩ := h1
    simp [Except.map] at h2
    exact ⟨h2.symm, h3.symm⟩

/-- On a trust answer that is the error `e`, the conclusion of `bobStep_refines` holds, at the
extracted entry points, with its relation and the model's step at `codeOps P`. The code's step
returns a value here, and the relation accepts no other value of the model than the error `e` with
the record that Bob started with. This says nothing about a step that reaches an outside function
or returns a view. -/
theorem bobStep_refines_trustError (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (e : error.SignalProtocolError) :
    let x := bobStep (EntryPoints.extracted : EntryPoints Rand) addrA addrB (.Err e) S m record
    let rel := fun (v : Except error.SignalProtocolError (Option BobView) ×
        state.session.SessionRecord) w => (v.1.map (Option.map bobRep), v.2) = w
    FaultsOr x rel (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB
        (answerExcept (.Err e)) (storesRep S) (wireRep m) record) ∧
      ∀ w', FaultsOr x rel w' → w' = (.error e, record) := by
  intro x rel
  have hx : x = .ok (.error e, record) := bob_trust_error_observed _ _ _ _ _ _ e
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [hx] at hv
    obtain rfl : (Except.error e, record) = v := by simpa using hv
    exact (model_bobStep_error (codeOps P) addrA addrB e _ _ record).symm
  · intro w' h
    exact (h _ hx).symm

/-- On a trust answer that is the error `e`, the conclusion of `aliceStep_refines_dist` holds, at
the extracted entry points, with its relation and the model's `aliceStepDraw` at `codeOps P`. The
code returns the error `e` on every generator state from `P.coins`, so the statement does not hold
because the code faults. This says nothing about a step that reaches an outside function. -/
theorem aliceStep_dist_trustError (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (ikpA : Answer IdKeyPair)
    (stored : Answer (Option state.session.SessionRecord)) (B : state.bundle.PreKeyBundle)
    (e : error.SignalProtocolError) :
    Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB (.Err e) ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept (.Err e))
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  unfold Refines
  simp only [alice_trust_error_observed, liftResult_ok, ExceptT.run_bind, ExceptT.run_liftM]
  unfold Protocols.Models.PQXDHGen.aliceStepDraw
  rw [bind_map_left]
  refine relTriple_bind (relTriple_true _ _) fun r z _ => ?_
  obtain ⟨k, en⟩ := z
  simp only [ExceptT.run_pure]
  exact relTriple_pure_pure rfl

/-- The code's probabilistic step on the trust error `InvalidPreKeyId` does not refine, along the
relation of `aliceStep_refines_dist`, the model's `aliceStepDraw` at `codeOps P` on the trust error
`InvalidSignedPreKeyId`. So the distribution statement rejects a model step with the wrong error. -/
theorem aliceStep_dist_wrongError (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (ikpA : Answer IdKeyPair)
    (stored : Answer (Option state.session.SessionRecord)) (B : state.bundle.PreKeyBundle) :
    ¬ Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB (.Err .InvalidPreKeyId) ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB
        (answerExcept (.Err .InvalidSignedPreKeyId))
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  intro h
  obtain ⟨r, hr⟩ := support_nonempty P.coins
  have ha : Except.ok ((Except.error .InvalidPreKeyId, r) :
      Except error.SignalProtocolError (AliceView Rand) × Rand) ∈ support (ExceptT.run (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB (.Err .InvalidPreKeyId) ikpA stored B r))) := by
    simp only [alice_trust_error_observed, liftResult_ok, ExceptT.run_bind, ExceptT.run_liftM,
      bind_map_left, ExceptT.run_pure]
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨r, hr, rfl⟩
  obtain ⟨b, hb, hab⟩ := refines_support h ha
  simp only [Protocols.Models.PQXDHGen.aliceStepDraw, bind_pure_comp] at hb
  obtain ⟨z, -, rfl⟩ := mem_support_map_peel _ _ hb
  have hab' : (Except.error error.SignalProtocolError.InvalidPreKeyId :
      Except error.SignalProtocolError (Models.PQXDHGen.AView codeTypes)) =
      .error .InvalidSignedPreKeyId := hab
  simp at hab'

/-- What the conclusion of `callerRun_refines` forces: if the code's honest run refines the model's
honest run along the relation of that statement, then every pair of views that the code's run
returns is, mapped by `aliceRep` and `bobRep`, a pair that the model's run can return. The
conclusion is a premise here; the fixture does not show that the code's run returns a pair, and it
gives no wrong model that fails at this run. -/
theorem callerRun_refines_content (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (h : Refines (callerRun P EntryPoints.extracted c)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)))
    (a : AliceView Rand) (b : BobView)
    (hab : Except.ok (some (a, b)) ∈ support (callerRun P EntryPoints.extracted c).run) :
    some (aliceRep a, bobRep b) ∈
      support (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
  obtain ⟨w, hw, rfl⟩ := refines_support h hab
  exact hw

/-! ## The code's instance -/

/-- A MAC interface whose tag is 32 copies of the byte `b`, whatever the key and the message. -/
def constantMac (b : U8) : crypto.HmacSha256 where
  mac _ _ := List.replicate 32 b
  mac_length _ _ := by simp

/-- The conclusion of `code_derive_spec`, at the code's instance `codeOps P`, does not hold for
both MAC interfaces `constantMac 0` and `constantMac 1`: the derivation of the code does not depend
on the interface, and the two specifications give root keys with different first bytes on the
same input. So the conclusion is not met by every specification, and the HKDF premise of the
statement does work. This gives no interface that satisfies that premise. -/
theorem code_derive_distinguishes_macs (P : Params Rand Msg C IdC IdK) :
    let fits := fun H : crypto.HmacSha256 =>
      Protocols.Models.PQXDHGen.DeriveSpec (codeOps P) (κ := Key)
        (fun k => Aeneas.Std.Array.to_slice k) (kdfSpec H)
    ¬ (fits (constantMac 0#u8) ∧ fits (constantMac 1#u8)) := by
  intro fits ⟨h0, h1⟩
  let k : Key := Aeneas.Std.Array.repeat 32#usize 0#u8
  have e0 := h0 k k k none k
  have e1 := h1 k k k none k
  rw [e0] at e1
  simp only [Except.ok.injEq, Protocols.Models.PQXDHGen.Keys.mk.injEq] at e1
  have e2 := congrArg (fun a : Key => a.val) e1.1
  simp [kdfSpec, kdfOfBytes, crypto.hkdfSha256Okm96, crypto.hkdfExpand96,
    crypto.hkdfExpandBlock, crypto.hkdfExtract, constantMac] at e2

/-- A Kyber1024-shaped key pair with all bytes zero. -/
def fixturePQ : PQKeyPair :=
  ⟨⟨.Kyber1024, ⟨(Aeneas.Std.Array.repeat 1568#usize 0#u8).to_slice, ⟨⟩⟩⟩,
   ⟨.Kyber1024, ⟨(Aeneas.Std.Array.repeat 3168#usize 0#u8).to_slice, ⟨⟩⟩⟩⟩

/-- A parameter record whose generator, in its `CryptoRng` view, never terminates when it fills a
buffer. Its coin is the unit state, and its key generators return fixed key pairs. -/
noncomputable def drawFaultParams : Params Unit Unit Unit Unit Unit :=
  let bytes := Aeneas.Std.Array.repeat 32#usize 0#u8
  let ec : ECKeyPair := ⟨⟨.DjbPublicKey bytes⟩, ⟨.DjbPrivateKey bytes⟩⟩
  let bad : rand_core_1.RngCore Unit :=
    { unitCore with fill_bytes := fun _ _ => .div }
  { rngInst := ⟨unitCore⟩
    cryptoRngInst := ⟨bad⟩
    coins := pure ()
    ecKeygen := pure ec
    pqKeygen := pure fixturePQ
    aead := { encrypt := fun _ _ m => pure m, decrypt := fun _ _ t => some t }
    idEC := fun _ => ()
    idKEM := fun _ => () }

/-- Core's key generation on the generator of `drawFaultParams` does not terminate. -/
private theorem fixture_generate_div :
    libsignal_core.curve.KeyPair.generate drawFaultParams.rngInst drawFaultParams.cryptoRngInst () =
      .div := by
  rw [libsignal_core.curve.KeyPair.generate_eq_readClampDerive]
  simp [libsignal_core.curve.KeyPair.readClampDerive, drawFaultParams]

/-- Alice's draw on `drawFaultParams` returns the fallback error for the key pair and for the
encapsulation. -/
private theorem fixture_codeAliceDraw (pk : PQPub) :
    codeAliceDraw drawFaultParams pk () =
      (.error .InvalidKeyAgreement, .error .InvalidKeyAgreement) := by
  simp [codeAliceDraw, codeGenerate, fixture_generate_div, returnedOr]

/-- The draw requirement of `code_requirements` fails for `drawFaultParams`: on the Kyber1024-shaped
key pair `fixturePQ`, Alice's draw returns errors and not a key pair with an encapsulation. So the
second conjunct of the conclusion of `code_requirements` is not met by every parameter record; its
generator premises exclude this one. This does not test the other seven conjuncts. -/
theorem draw_fault_breaks_validity :
    PQKeyPairShape fixturePQ ∧
      ¬ Protocols.Models.PQXDHGen.AliceDrawValid (codeOps drawFaultParams)
        (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
        (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
        (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) := by
  have hshape : PQKeyPairShape fixturePQ := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    all_goals
      simp only [fixturePQ]
      rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
      rfl
  refine ⟨hshape, fun h => ?_⟩
  obtain ⟨ek, ss, ct, hz, -⟩ := h (pqRep fixturePQ) hshape
    (codeAliceDraw drawFaultParams (pqRep fixturePQ).1 ()) (by
      change _ ∈ support (codeAliceDraw drawFaultParams _ <$> (pure () : ProbComp Unit))
      simp)
  rw [fixture_codeAliceDraw] at hz
  cases congrArg Prod.fst hz

/-- On `drawFaultParams`, the premise and the conclusion of `code_same_delta` both fail with
`δ = 0`. In the Kyber experiment of the code, the Kyber key draw `pqKeygen` returns the fixed key
pair `fixturePQ`, and then, before the encapsulation, Alice's EC key generation, Core's extracted
`curve.KeyPair.generate`, does not terminate on the generator of the record, so the experiment
returns `true` with probability `0`. In the model's Kyber experiment at `codeOps drawFaultParams`,
Alice's draw returns the fallback error, because the same key generation does not terminate, and
the experiment never returns `true`. The statement, an implication, holds at this record; the
fixture shows that neither of its two bounds is met by every record. -/
theorem draw_fault_breaks_both_delta_bounds :
    ¬ KyberDeltaCorrectAfterGenerate drawFaultParams 0 ∧
      ¬ Protocols.Models.PQXDHGen.KemDeltaCorrect (codeOps drawFaultParams) 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hk : drawFaultParams.pqKeygen = pure fixturePQ := rfl
    have hc : drawFaultParams.coins = pure () := rfl
    have h0 : rustRuntime.evalDist
        (kyberKemAfterGenerate drawFaultParams).correctnessExperiment {true} = 0 := by
      rw [probOutput_rustRuntime_eq_zero_iff]
      intro hm
      simp [KEMScheme.correctnessExperiment, kyberKemAfterGenerate, kyberKem, hk, hc,
        fixture_generate_div, RustOracleComp.div] at hm
    unfold KyberDeltaCorrectAfterGenerate KEMScheme.deltaCorrect KEMScheme.correctnessError at h
    rw [h0] at h
    simp at h
  · intro h
    have h0 : Pr{let b ← Protocols.Models.PQXDHGen.kemOK (codeOps drawFaultParams)}[b = true] =
        0 := by
      rw [prEvent_eq_zero_iff]
      intro b hb
      unfold Protocols.Models.PQXDHGen.kemOK at hb
      obtain ⟨pq, hpq, hb⟩ := mem_support_bind_peel _ _ hb
      obtain ⟨k, -, rfl⟩ := mem_support_map_peel _ _ hpq
      obtain ⟨z, hz, hb⟩ := mem_support_bind_peel _ _ hb
      obtain ⟨u, -, rfl⟩ := mem_support_map_peel _ _ hz
      cases u
      rw [fixture_codeAliceDraw] at hb
      rw [eq_of_mem_support_pure _ hb]
      simp
    rw [Protocols.Models.PQXDHGen.KemDeltaCorrect, h0] at h
    simp at h

/-! ## The set-up -/

/-- A parameter record of version `V1` with a 32-byte authentication key, the length that the
session initializer passes, meets the two premises that `InitialStateContract` puts on its input.
So the assumption is not a statement about an empty set of records. This does not show that the
assumption holds. -/
theorem initialState_domain_inhabited :
    ∃ p : spqr.Params, p.version = .V1 ∧ p.auth_key.length = 32 ∧
      p.auth_key.length + 32 ≤ Usize.max := by
  refine ⟨⟨.A2B, .V1, .V1, (Aeneas.Std.Array.repeat 32#usize 0#u8).to_slice, ⟨0#u32, 0#u32⟩⟩,
    rfl, ?_, ?_⟩
  · rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
    rfl
  · have h64 : 64 ≤ Usize.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac
    rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
    exact h64

/-- If the honest run of the callers followed by `finish` can return `some v`, then `finish` can
return it on some bundle, Kyber key pair and pair of views. -/
private theorem callerRunWith_some (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) {α : Type}
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) (v : α)
    (h : some v ∈ support (callerRunWith P E c finish)) :
    ∃ B pq a b, some v ∈ support (finish B pq a b) := by
  unfold callerRunWith at h
  simp only [support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨_, -, sig₁, -, h⟩ := h
  cases sig₁ with
  | Err e => simp at h
  | Ok σ₁ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨⟨pq, sig₂⟩, -, h⟩ := h
  cases sig₂ with
  | Err e => simp at h
  | Ok σ₂ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨R, -, al, -, h⟩ := h
  cases al with
  | none => simp at h
  | some a =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨_, -, bl, -, h⟩ := h
  cases bl with
  | none => simp at h
  | some b => exact ⟨_, _, a, b, h⟩

/-- If the set-up experiment can return `true`, then there are a bundle, a Kyber key pair and a
view of Alice on which the start of the initiator returned a session and the start of the
responder, on the honest message built from these values, returned a session. This does not show
that the experiment can return `true`. -/
theorem sessionSetupExp_sound (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (h : true ∈ support (sessionSetupExp P E c)) :
    ∃ (B : state.bundle.PreKeyBundle) (pq : PQKeyPair) (a : AliceView Rand) (sa : _) (s : Rand)
      (sb : _),
      session_core.start_initiator_session P.rngInst P.cryptoRngInst c.addrA c.addrB
          (identityKeyOf c.ikB) (identityKeyPairOf c.ikA) a.ekA c.spkB.public_key pq.public_key
          B a.r₁ = .ok (.Ok sa, s) ∧
      session_core.start_responder_session
          (honestMessage c B a.ekA a.agreement.kyber_ciphertext) c.addrA c.addrB
          (identityKeyPairOf c.ikB) c.spkB c.opkB pq a.agreement.kyber_ciphertext =
        .ok (.Ok sb) := by
  simp only [sessionSetupExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨x, hx, h⟩ := h
  cases x with
  | none => simp at h
  | some u =>
  obtain ⟨B, pq, a, -, hf⟩ := callerRunWith_some P E c _ u hx
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hf
  obtain ⟨⟨va, s⟩, hva, hf⟩ := hf
  rw [mem_support_liftResult] at hva
  cases va with
  | Err e => simp at hf
  | Ok sa =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hf
  obtain ⟨vb, hvb, hf⟩ := hf
  rw [mem_support_liftResult] at hvb
  cases vb with
  | Err e => simp at hf
  | Ok sb => exact ⟨B, pq, a, sa, s, sb, hva, hvb⟩

end Protocols.PQXDH

/-! ## Dependencies of the fixtures

No fixture depends on a stub or on a theorem whose proof is deferred. Every dependency list below
holds the standard axioms `propext`, `Classical.choice` and `Quot.sound`, except that of
`constantMac`, which holds only `propext`; some lists, such as that of
`initialState_domain_inhabited`, hold nothing else. The other constants are leaves of the
extraction without a body that the definitions of the callers' steps, of the honest run, of the
set-up and of the code's instance mention. The fixtures assume nothing about these leaves. -/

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

/--
info: 'Protocols.PQXDH.aliceStep_refines_trustError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_refines_trustError

/--
info: 'Protocols.PQXDH.bobStep_refines_trustError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bobStep_refines_trustError

/--
info: 'Protocols.PQXDH.aliceStep_dist_trustError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_dist_trustError

/--
info: 'Protocols.PQXDH.aliceStep_dist_wrongError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_dist_wrongError

/--
info: 'Protocols.PQXDH.callerRun_refines_content' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerRun_refines_content

/--
info: 'Protocols.PQXDH.constantMac' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.constantMac

/--
info: 'Protocols.PQXDH.code_derive_distinguishes_macs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.code_derive_distinguishes_macs

/--
info: 'Protocols.PQXDH.fixturePQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.fixturePQ

/--
info: 'Protocols.PQXDH.drawFaultParams' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.drawFaultParams

/--
info: 'Protocols.PQXDH.draw_fault_breaks_validity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.draw_fault_breaks_validity

/--
info: 'Protocols.PQXDH.draw_fault_breaks_both_delta_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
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
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.draw_fault_breaks_both_delta_bounds

/--
info: 'Protocols.PQXDH.initialState_domain_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initialState_domain_inhabited

/--
info: 'Protocols.PQXDH.sessionSetupExp_sound' depends on axioms: [propext,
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
#print axioms Protocols.PQXDH.sessionSetupExp_sound

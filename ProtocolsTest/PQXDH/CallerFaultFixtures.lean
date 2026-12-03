/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerSteps
import Protocols.Specs.AxiomSets
import ProtocolsTest.PQXDH.FaultFixtures

/-!
# Fault fixtures for the steps of the callers

The callers' honest run of `Protocols/PQXDH/CallerSteps.lean` has an event that both return keys and
a joint key-record event. These fixtures check that neither event holds for broken entry points.
They run the callers' steps on the three broken entry points of
`ProtocolsTest/PQXDH/FaultFixtures.lean`, which always panic, always return an error or never
terminate, and prove that the event that both return keys and the joint key-record event then have
probability `0`.

The argument needs only that the initiator's entry point never returns an agreement
(`EntryPoints.NeverAgrees`): then Alice's run never returns keys, and the honest run never reaches
Bob. The fixtures assume no contract and hold for all inputs and all answers of the stores.

The step functions `aliceStep` and `bobStep` return the exact error of a step. The fixtures
`alice_trust_error_observed` and `bob_trust_error_observed` show that the error of the trust
answer is the returned error, with the state that the step had when it stopped.
`rngTotal_witness` gives a generator and a domain that satisfy the three premises on the
generator that the statements take.

No fixture shows that a contract on a function without a body holds.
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

/-- The event that both return keys has probability `0` when the initiator never returns an
agreement. -/
theorem callerReturnsKeysExp_eq_zero {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    rustRuntime.evalDist (callerReturnsKeysExp P E c) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerReturnsKeysExp, support_bind, Set.mem_iUnion, exists_prop] at h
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

/-- Entry points that never return an agreement fail both statements at the level of the
callers: that both return keys does not hold with probability `1`, and for every `δ < 1` joint
key-record agreement does not hold with probability at least `1 - δ`. -/
theorem caller_fails_of_neverAgrees {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerReturnsKeysExp P E c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P E c) {true} := by
  refine ⟨?_, ?_⟩
  · rw [callerReturnsKeysExp_eq_zero hE P c]
    exact zero_ne_one
  · rw [callerJointKeyExp_eq_zero hE P c]
    exact not_one_sub_le_zero hδ

/-- The always-panic fixture at the level of the callers. -/
theorem caller_alwaysPanic_fails (P : Params Rand Msg C IdC IdK) (c : CallerInputs) {δ : ℝ≥0∞}
    (hδ : δ < 1) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.alwaysPanic c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.alwaysPanic c) {true} :=
  caller_fails_of_neverAgrees EntryPoints.alwaysPanic_neverAgrees P c hδ

/-- The always-error fixture at the level of the callers: entry points that always return the
protocol error `e`. -/
theorem caller_alwaysError_fails (e : error.SignalProtocolError) (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerReturnsKeysExp P (EntryPoints.alwaysError e) c) {true} ≠ 1 ∧
      ¬ 1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P (EntryPoints.alwaysError e) c) {true} :=
  caller_fails_of_neverAgrees (EntryPoints.alwaysError_neverAgrees e) P c hδ

/-- The always-diverge fixture at the level of the callers. -/
theorem caller_alwaysDiverge_fails (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    {δ : ℝ≥0∞} (hδ : δ < 1) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.alwaysDiverge c) {true} ≠ 1 ∧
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

end Protocols.PQXDH

/-! ## Dependencies of the fixtures

No fixture depends on a stub or on a theorem whose proof is deferred. Every axiom set named below
holds the standard axioms `propext`, `Classical.choice` and `Quot.sound`; some lists, such as that
of `rngTotal_witness`, hold nothing else. The other constants are leaves of the extraction without a
body that the definitions of the callers' steps and of the honest run mention. The fixtures assume
nothing about these leaves. -/

open Protocols.AxiomSets

guard_axioms Protocols.PQXDH.aliceSteps_ne_some = aliceStepAxioms
guard_axioms Protocols.PQXDH.callerRunWith_none = callerRunAxioms
guard_axioms Protocols.PQXDH.callerRun_none = callerRunAxioms
guard_axioms Protocols.PQXDH.callerReturnsKeysExp_eq_zero = callerRunAxioms
guard_axioms Protocols.PQXDH.callerJointKeyExp_eq_zero = callerRunAxioms
guard_axioms Protocols.PQXDH.caller_fails_of_neverAgrees = callerRunAxioms
guard_axioms Protocols.PQXDH.caller_alwaysPanic_fails = callerRunAxioms
guard_axioms Protocols.PQXDH.caller_alwaysError_fails = callerRunAxioms
guard_axioms Protocols.PQXDH.caller_alwaysDiverge_fails = callerRunAxioms
guard_axioms Protocols.PQXDH.alice_trust_error_observed = aliceStepAxioms
guard_axioms Protocols.PQXDH.bob_trust_error_observed = bobStepAxioms
guard_axioms Protocols.PQXDH.unitCore = standardAxioms
guard_axioms Protocols.PQXDH.rngTotal_witness = standardAxioms

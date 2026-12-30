/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Partnering
import Protocols.Models.PQXDHGen.Security.Premises
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelay

/-!
# Honest-relay instantiation for `uakeInitiator`

This module instantiates the generic benign-relay results of
`Protocols/ToVCVio/CryptoFoundations/AKE/UAKE/HonestRelay.lean` on the three-message UAKE scheme
`uakeInitiator o ae prm msg hasOPK kind` of the PQXDH model with fallible primitives.

1. **Unconditional party properties.** For every `o`, `ae`, `prm`, `msg`, `hasOPK`, and `kind`,
   both parties satisfy `OutputsOnlyAtCompletion` and `PureOutput`, at most one party emits an
   opening message (`AtMostOneOpens`), and `uakeInitiator` satisfies the structural T-speaks-last
   predicate `TSpeaksLastHonest` (since `rounds = 3` is odd, `U` waits at `init`, and `U` only
   completes via `.complete`, never `.acceptAndSend _ _ true`).
2. **Exact honest-run correspondence.** `uakeInitiator_honestRelay_eq_runHonest` instantiates
   `challengeSession_honestRelay_eq_runHonest` at `fuel = 4 = rounds + 1`.
3. **Zero partnered advantage under `ModelReqs` and exact KEM correctness.**
   `uakeInitiator_honestRelay_partneredAdvantage_eq_zero` states that under `ModelReqs` and
   `KemDeltaCorrect o 0`, `honestRelay (uakeInitiator ...) 4` has partnered advantage `0` over
   original-key partnering `genPartnering`. The zero-error premise `KemDeltaCorrect o 0` is
   necessary: root-key agreement alone does not force equality of the Kyber shared-secret
   component inside `genPartnering`.

Scope note: `uakeInitiator` uses a synthetic three-message confirmation wrapper (Bob sends a
confirmation message so that `T` speaks last); production has no confirmation message and Alice
accepts on sending her initial message.
-/

open OracleSpec OracleComp AKE.UAKE

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq Msg]
  (o : Ops t)
  (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- Alice's party in `uakeInitiator` outputs a key if and only if she completed. -/
theorem initiator_outputsOnlyAtCompletion :
    (uakeInitiator o ae prm msg hasOPK kind).U.OutputsOnlyAtCompletion := by
  refine ⟨?_, ?_, ?_⟩
  · intro u r hr out hout
    simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hr
    subst hr
    simp only [uakeInitiator, uakeSim, initiator] at hout
    exact hout
  · intro st w st' hstep out hout
    cases st with
    | start uk =>
      cases w with
      | bundle B =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some v =>
          rcases v with ⟨av, enc, g⟩
          obtain ⟨c, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
          rw [MonadAttach.support_pure] at hstep
          cases hstep
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
    | sent uk av enc g =>
      cases w with
      | bundle _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation c =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some m =>
          by_cases hm : m = uk.msg
          · simp only [hm, ↓reduceIte, MonadAttach.support_pure] at hstep
            cases hstep
            simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hout
            subst hout
            simp
          · simp only [hm, ↓reduceIte, MonadAttach.support_pure] at hstep
            cases hstep
    | done uk av enc g =>
      simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
      cases hstep
  · intro st w st' w' done hstep out hout
    cases st with
    | start uk =>
      cases w with
      | bundle B =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some v =>
          rcases v with ⟨av, enc, g⟩
          obtain ⟨c, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
          rw [MonadAttach.support_pure] at hstep
          cases hstep
          simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hout
          subst hout
          simp
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
    | sent uk av enc g =>
      cases w with
      | bundle _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation c =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some m =>
          by_cases hm : m = uk.msg <;>
            simp only [hm, ↓reduceIte, MonadAttach.support_pure] at hstep <;>
            cases hstep
    | done uk av enc g =>
      simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
      cases hstep

/-- Bob's party in `uakeInitiator` outputs a key if and only if he completed. -/
theorem recipient_outputsOnlyAtCompletion :
    (uakeInitiator o ae prm msg hasOPK kind).T.OutputsOnlyAtCompletion := by
  refine ⟨?_, ?_, ?_⟩
  · intro tk r hr out hout
    simp only [uakeInitiator, uakeSim, recipient] at hr
    cases hsig : tk.spkSig with
    | error e =>
      simp only [hsig, MonadAttach.support_pure] at hr
      subst hr
      simp only [uakeInitiator, uakeSim, recipient] at hout
      exact hout
    | ok σ =>
      simp only [hsig] at hr
      obtain ⟨x, -, hr⟩ := (mem_support_bind_iff _ _ _).1 hr
      cases x with
      | none =>
        rw [MonadAttach.support_pure] at hr
        subst hr
        simp only [uakeInitiator, uakeSim, recipient] at hout
        exact hout
      | some sh =>
        rcases sh with ⟨s, h⟩
        rw [MonadAttach.support_pure] at hr
        subst hr
        simp only [uakeInitiator, uakeSim, recipient] at hout
        exact hout
  · intro st w st' hstep
    cases st with
    | dead =>
      simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
      cases hstep
    | awaiting tk s h =>
      cases w with
      | bundle _ =>
        simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation _ =>
        simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
        cases hstep
      | initial wire c =>
        simp only [uakeInitiator, uakeSim, recipient] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some bvg =>
          rcases bvg with ⟨bv, g⟩
          obtain ⟨y, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
          cases y with
          | none =>
            rw [MonadAttach.support_pure] at hstep
            cases hstep
          | some m =>
            obtain ⟨c', -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
            rw [MonadAttach.support_pure] at hstep
            cases hstep
    | done _ _ _ _ _ =>
      simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
      cases hstep
  · intro st w st' w' done hstep out hout
    cases st with
    | dead =>
      simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
      cases hstep
    | awaiting tk s h =>
      cases w with
      | bundle _ =>
        simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation _ =>
        simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
        cases hstep
      | initial wire c =>
        simp only [uakeInitiator, uakeSim, recipient] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some bvg =>
          rcases bvg with ⟨bv, g⟩
          obtain ⟨y, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
          cases y with
          | none =>
            rw [MonadAttach.support_pure] at hstep
            cases hstep
          | some m =>
            obtain ⟨c', -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
            rw [MonadAttach.support_pure] at hstep
            cases hstep
            simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hout
            subst hout
            simp
    | done _ _ _ _ _ =>
      simp only [uakeInitiator, uakeSim, recipient, MonadAttach.support_pure] at hstep
      cases hstep

/-- Alice's output function in `uakeInitiator` is pure. -/
theorem initiator_pureOutput :
    (uakeInitiator o ae prm msg hasOPK kind).U.PureOutput := by
  intro st
  cases st <;> exact ⟨_, rfl⟩

/-- Bob's output function in `uakeInitiator` is pure. -/
theorem recipient_pureOutput :
    (uakeInitiator o ae prm msg hasOPK kind).T.PureOutput := by
  intro st
  cases st <;> exact ⟨_, rfl⟩

/-- At most one party opens in `uakeInitiator` (Alice always waits for Bob's bundle). -/
theorem uakeInitiator_atMostOneOpens :
    (uakeInitiator o ae prm msg hasOPK kind).AtMostOneOpens := by
  intro u _ _ a ha _ _ h
  simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at ha
  subst ha
  simp at h

/-- `uakeInitiator` satisfies the structural T-speaks-last predicate `TSpeaksLastHonest`. -/
theorem uakeInitiator_tSpeaksLastHonest :
    (uakeInitiator o ae prm msg hasOPK kind).TSpeaksLastHonest := by
  refine ⟨?_, ?_⟩
  · intro u _ _ a ha _ _
    simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at ha
    subst ha
    simp [uakeInitiator, uakeSim]
  · intro st w st' w' hstep
    cases st with
    | start uk =>
      cases w with
      | bundle B =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some v =>
          rcases v with ⟨av, enc, g⟩
          obtain ⟨c, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
          rw [MonadAttach.support_pure] at hstep
          cases hstep
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
    | sent uk av enc g =>
      cases w with
      | bundle _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | initial _ _ =>
        simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
        cases hstep
      | confirmation c =>
        simp only [uakeInitiator, uakeSim, initiator] at hstep
        obtain ⟨x, -, hstep⟩ := (mem_support_bind_iff _ _ _).1 hstep
        cases x with
        | none =>
          rw [MonadAttach.support_pure] at hstep
          cases hstep
        | some m =>
          by_cases hm : m = uk.msg <;>
            simp only [hm, ↓reduceIte, MonadAttach.support_pure] at hstep <;>
            cases hstep
    | done _ _ _ _ =>
      simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at hstep
      cases hstep

/-- Exact honest-run correspondence for `uakeInitiator` at `fuel = 4`. -/
theorem uakeInitiator_honestRelay_eq_runHonest
    (u : AliceLT t Msg) (k : BobLT t) :
    let p := uakeInitiator o ae prm msg hasOPK kind
    relayRun ProbCompLift.id p u k 4 = (do
      let (a, b, ms) ← p.U.runHonest p.T u k 4
      pure (a.join, b.join, ms)) := by
  refine challengeSession_honestRelay_eq_runHonest ProbCompLift.id
    (uakeInitiator o ae prm msg hasOPK kind)
    (initiator_outputsOnlyAtCompletion o ae prm msg hasOPK kind)
    (recipient_outputsOnlyAtCompletion o ae prm msg hasOPK kind)
    (initiator_pureOutput o ae prm msg hasOPK kind)
    (recipient_pureOutput o ae prm msg hasOPK kind)
    u k ?_ 4
  intro a ha _ _ h
  simp only [uakeInitiator, uakeSim, initiator, MonadAttach.support_pure] at ha
  subst ha
  simp at h

/-- Under `ModelReqs` and exact KEM correctness (`KemDeltaCorrect o 0`), the benign honest-relay
adversary has partnered advantage `0` against `uakeInitiator` over original-key partnering
`genPartnering`. -/
theorem uakeInitiator_honestRelay_partneredAdvantage_eq_zero
    [SampleableType t.Key]
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher)
    (hK : KemDeltaCorrect o 0) :
    partneredAdvantage ProbCompRuntime.probComp
      (genPartnering o ae prm msg hasOPK kind)
      (honestRelay (uakeInitiator o ae prm msg hasOPK kind) 4) = 0 := by
  sorry

end

end Protocols.Models.PQXDHGen.UAKE

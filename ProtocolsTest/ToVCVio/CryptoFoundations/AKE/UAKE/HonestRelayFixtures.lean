/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Fixtures
import Protocols.Models.PQXDHGen.Security.HonestRelay
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelay

/-!
# Honest-relay fixtures and edge-case regressions

Zero-`sorry`, zero-`sorryAx` fixtures checking `honestRelay`, `relayView`, `relayRun`,
`TSpeaksLastHonest`, and `honestRelayBudget` directly without invoking deferred theorems:

1. **Three-round ping-pong witness (`threeRoundToy`):** satisfies `WellFormed`,
   `AtMostOneOpens`, and `TSpeaksLastHonest`; completes with probability `1`
   (`HonestCompletionExp`, `agreementExp`, `CorrectExp`); `relayRun` matches `runHonest` with
   message list `[1, 2, 3]`; `isPingPong = true` with strictly interleaved timestamps; and
   `advantage = 0 < 1/2`.
2. **Edge-case regressions:**
   - `fuel = 0` on `PQXDHGen.UAKE.toyScheme`: `relayView` preserves `[UMsg.bundle toyBundle]`
     even though `challengeTr.entries = []`.
   - Rejected delivery (`rejectingToy`): `relayView` preserves `[1]` matching `runHonest`.
   - Sender-already-done (`finishingToy`): `relayRun` stops without re-stepping `T` and matches
     `runHonest` with `(none, some 1, [1, 2, 3])`.
3. **`PQXDHGen.UAKE.toyScheme` witness (independent of `honestA`):**
   - `honestRelay toyScheme 4` satisfies `honestRelayBudget 4`,
   - completes with probability `1` with matching keys (`toyScheme_honestRelay_completes`),
   - achieves `partneredAdvantage = 0 < 1/2` over `genPartnering` proved directly.
-/

open MeasureTheory OracleSpec OracleComp AKE AKE.UAKE
open Protocols.Models.PQXDHGen Protocols.Models.PQXDHGen.UAKE
open scoped ENNReal

namespace ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures

private theorem evalDist_uniformBool_singleton (b : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool)] {b} = 2⁻¹ := by
  change 𝒟[SampleableType.selectElem (β := Bool)] {b} = 2⁻¹
  rw [SampleableType.evalDist_selectElem_eq_uniform,
    ProbabilityTheory.uniformOn_univ_apply_singleton]
  simp [Fintype.card_bool]

private theorem prEvent_bind_uniformBool {α : Type} (f : Bool → ProbComp α) (p : α → Prop) :
    Pr{let y ← (($ᵗ Bool : ProbComp Bool) >>= f)}[p y] =
      (Pr{let y ← f true}[p y] + Pr{let y ← f false}[p y]) / 2 := by
  rw [prEvent_bind_eq_lintegral_of_discrete, lintegral_fintype, Fintype.sum_bool]
  simp only [evalDist_uniformBool_singleton, div_eq_mul_inv]
  ring

private theorem prEvent_bind_uniformBool_const {α : Type} (mx : ProbComp α) (p : α → Prop) :
    Pr{let y ← (($ᵗ Bool : ProbComp Bool) >>= fun _ => mx)}[p y] = Pr{let y ← mx}[p y] := by
  rw [prEvent_bind_uniformBool, ← two_mul, ENNReal.mul_div_right_comm,
    ENNReal.div_self (by norm_num) (by norm_num), one_mul]

private theorem prEvent_bind_uniformFin3_const {α : Type} (mx : ProbComp α) (p : α → Prop) :
    Pr{let y ← (($[0..2] : ProbComp (Fin 3)) >>= fun _ => mx)}[p y] = Pr{let y ← mx}[p y] := by
  rw [prEvent_bind_eq_lintegral_of_discrete, lintegral_fintype, Fin.sum_univ_three]
  have h0 : ∀ i : Fin 3, 𝒟[($[0..2] : ProbComp (Fin 3))] {i} = 3⁻¹ := fun i => by
    rw [← prEvent_eq_evalDist_singleton, ProbComp.prEvent_uniformFin]
    have hc : (Finset.univ.filter fun x : Fin 3 => x = i).card = 1 := by
      simp [Finset.filter_eq']
    rw [hc]
    norm_num
  simp only [h0]
  rw [show Pr{let x ← mx}[p x] * 3⁻¹ + Pr{let x ← mx}[p x] * 3⁻¹ + Pr{let x ← mx}[p x] * 3⁻¹ =
      Pr{let x ← mx}[p x] * (3 * 3⁻¹) by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-! ## Three-round ping-pong toy scheme -/

private def toy3U : Party ProbComp Unit ℕ (Option Bool) where
  State := Fin 3
  init _ := pure (.waitForMsg 0)
  step st w :=
    match st.val, w with
    | 0, 1 => pure (.acceptAndSend 1 2 false)
    | 1, 3 => pure (.complete 2)
    | _, _ => pure .reject
  output st := pure (if st = 2 then some (some true) else none)

private def toy3T : Party ProbComp Unit ℕ (Option Bool) where
  State := Bool
  init _ := pure (.speakFirst false 1)
  step st w :=
    match st, w with
    | false, 2 => pure (.acceptAndSend true 3 true)
    | _, _ => pure .reject
  output st := pure (if st then some (some true) else none)

private def threeRoundToy : Scheme ProbComp Bool Unit Unit ℕ where
  rounds := 3
  setup := pure ((), ())
  U := toy3U
  T := toy3T

/-- `threeRoundToy` is well-formed. -/
theorem threeRoundToy_wellFormed : threeRoundToy.WellFormed := by
  refine ⟨?_, ?_, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro _ r hr out hout
      simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hr
      subst hr
      simp only [threeRoundToy, toy3U] at hout
      exact hout
    · intro st w st' hstep out hout
      change Fin 3 at st
      fin_cases st
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n <;>
            (simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep; cases hstep)
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n with
          | zero =>
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
            cases hstep
          | succ m =>
            cases m with
            | zero =>
              simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
              cases hstep
            | succ k =>
              cases k with
              | zero =>
                simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
                cases hstep
                simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hout
                subst hout
                simp
              | succ _ =>
                simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
                cases hstep
      · simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
        cases hstep
    · intro st w st' w' done hstep out hout
      change Fin 3 at st
      fin_cases st
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n with
          | zero =>
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
            cases hstep
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hout
            subst hout
            simp
          | succ _ =>
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
            cases hstep
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n with
          | zero =>
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
            cases hstep
          | succ m =>
            cases m with
            | zero =>
              simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
              cases hstep
            | succ k =>
              cases k <;>
                (simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep; cases hstep)
      · simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
        cases hstep
  · refine ⟨?_, ?_, ?_⟩
    · intro _ r hr out hout
      simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hr
      subst hr
      simp only [threeRoundToy, toy3T] at hout
      exact hout
    · intro st w st' hstep
      cases st
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n with
          | zero =>
            simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
            cases hstep
          | succ m =>
            cases m <;>
              (simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep; cases hstep)
      · simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
        cases hstep
    · intro st w st' w' done hstep out hout
      cases st
      · cases w with
        | zero =>
          simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
          cases hstep
        | succ n =>
          cases n with
          | zero =>
            simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
            cases hstep
          | succ m =>
            cases m with
            | zero =>
              simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
              cases hstep
              simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hout
              subst hout
              simp
            | succ _ =>
              simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
              cases hstep
      · simp only [threeRoundToy, toy3T, MonadAttach.support_pure] at hstep
        cases hstep
  · intro uk tk _ uOut tOut ms hrun
    cases uk; cases tk
    have heq : threeRoundToy.U.runHonest threeRoundToy.T () () (threeRoundToy.rounds + 1) =
        pure (some (some true), some (some true), [1, 2, 3]) := rfl
    rw [heq, MonadAttach.support_pure] at hrun
    cases hrun
    rfl

/-- At most one party opens in `threeRoundToy`. -/
theorem threeRoundToy_atMostOneOpens : threeRoundToy.AtMostOneOpens := by
  intro _ _ _ a ha _ _ h
  simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at ha
  subst ha
  simp at h

/-- `threeRoundToy` satisfies the structural T-speaks-last predicate `TSpeaksLastHonest`. -/
theorem threeRoundToy_tSpeaksLastHonest : threeRoundToy.TSpeaksLastHonest := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ a ha _ _
    simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at ha
    subst ha
    simp [threeRoundToy]
  · intro st w st' w' hstep
    change Fin 3 at st
    fin_cases st
    · cases w with
      | zero =>
        simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
        cases hstep
      | succ n =>
        cases n <;>
          (simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep; cases hstep)
    · cases w with
      | zero =>
        simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
        cases hstep
      | succ n =>
        cases n with
        | zero =>
          simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
          cases hstep
        | succ m =>
          cases m with
          | zero =>
            simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
            cases hstep
          | succ k =>
            cases k <;>
              (simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep; cases hstep)
    · simp only [threeRoundToy, toy3U, MonadAttach.support_pure] at hstep
      cases hstep

/-- `threeRoundToy` completes, agrees, and satisfies `CorrectExp` with probability `1`. -/
theorem threeRoundToy_honest_exps_eq_one :
    ProbCompRuntime.probComp.evalDist (HonestCompletionExp threeRoundToy) {true} = 1 ∧
    ProbCompRuntime.probComp.evalDist (agreementExp threeRoundToy) {true} = 1 ∧
    ProbCompRuntime.probComp.evalDist (CorrectExp threeRoundToy) {true} = 1 := by
  have h1 : HonestCompletionExp threeRoundToy = pure true := rfl
  have h2 : agreementExp threeRoundToy = pure true := by
    simp [agreementExp, threeRoundToy, toy3U, toy3T, Party.runHonest, Party.runHonestStart,
      Party.runHonestLoop]
  have h3 : CorrectExp threeRoundToy = pure true := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, ProbCompRuntime.probComp_evalDist, evalDist_pure]; simp
  · rw [h2, ProbCompRuntime.probComp_evalDist, evalDist_pure]; simp
  · rw [h3, ProbCompRuntime.probComp_evalDist, evalDist_pure]; simp

/-- Direct zero-`sorryAx` witness that `relayRun` matches `runHonest` on `threeRoundToy`. -/
theorem threeRoundToy_relayRun_eq_runHonest :
    relayRun ProbCompLift.id threeRoundToy () () 4 =
      pure (some true, some true, [1, 2, 3]) ∧
    relayRun ProbCompLift.id threeRoundToy () () 4 =
      (do let (a, b, ms) ← threeRoundToy.U.runHonest threeRoundToy.T () () 4
          pure (a.join, b.join, ms)) :=
  ⟨rfl, rfl⟩

/-- Direct zero-`sorryAx` witness that `honestRelay threeRoundToy 4` yields a ping-pong
challenge transcript (`isPingPong = true`) and `advantage = 0 < 1/2`. -/
theorem threeRoundToy_honestRelay_pingPong_and_zero_advantage :
    (∀ x ∈ support (challengeSession ProbCompLift.id (honestRelay threeRoundToy 4) () ()),
      x.1.K0 = some true ∧ isPingPong x.1 = true) ∧
    advantage ProbCompRuntime.probComp (honestRelay threeRoundToy 4) = 0 ∧
    advantage ProbCompRuntime.probComp (honestRelay threeRoundToy 4) < 1 / 2 := by
  have hcs : challengeSession ProbCompLift.id (honestRelay threeRoundToy 4) () () =
      pure (⟨some true, ⟨[(1, 1), (2, 2), (3, 5)]⟩, [⟨[(1, 0), (2, 3), (3, 4)]⟩]⟩,
        ((), (⟨6, ⟨((2 : Fin 3) : threeRoundToy.U.State), ⟨[(1, 1), (2, 2), (3, 5)]⟩⟩, true,
          [⟨(true : threeRoundToy.T.State), ⟨[(1, 0), (2, 3), (3, 4)]⟩,
            some (some true), false⟩]⟩ : Env threeRoundToy), ())) := rfl
  have hexp : Exp ProbCompRuntime.probComp.toProbCompLift (honestRelay threeRoundToy 4) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ Bool : ProbComp Bool) >>= fun _ => pure (false == b)) := by
    unfold Exp
    rw [show threeRoundToy.setup = pure ((), ()) from rfl, pure_bind]
    dsimp only
    refine bind_congr (m := ProbComp) fun b => ?_
    change (challengeSession ProbCompLift.id (honestRelay threeRoundToy 4) () () >>= fun x =>
      if x.1.K0.isNone then finalize ProbCompLift.id (honestRelay threeRoundToy 4) x.2 x.1 b none
      else if !isPingPong x.1 then pure true
      else (some <$> ($ᵗ Bool : ProbComp Bool)) >>= fun K1 =>
        finalize ProbCompLift.id (honestRelay threeRoundToy 4) x.2 x.1 b K1) = _
    rw [hcs]
    simp only [bind_map_left]
    cases b <;> rfl
  have hW : Pr{let y ← (Exp ProbCompRuntime.probComp.toProbCompLift
      (honestRelay threeRoundToy 4))}[y = true] = 1 / 2 := by
    rw [hexp, prEvent_bind_uniformBool, prEvent_bind_uniformBool_const,
      prEvent_bind_uniformBool_const]
    simp
  have hA : advantage ProbCompRuntime.probComp (honestRelay threeRoundToy 4) = 0 := by
    rw [advantage, ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hW]
    norm_num
  refine ⟨?_, hA, by rw [hA]; norm_num⟩
  intro x hx
  have hx' := LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) (hcs ▸ hx)
  subst hx'
  exact ⟨rfl, by decide⟩

/-! ## Edge-case regressions (`fuel = 0`, rejected delivery, sender-already-done) -/

/-- `fuel = 0` regression on `PQXDHGen.UAKE.toyScheme`: `challengeTr` is empty while `relayView`
recovers `[UMsg.bundle toyBundle]`, matching `runHonest` verbatim. -/
theorem toyScheme_fuel_zero_regression :
    relayRun ProbCompLift.id toyScheme toyUK toyTK 0 =
      pure (none, none, [UMsg.bundle toyBundle]) ∧
    relayRun ProbCompLift.id toyScheme toyUK toyTK 0 =
      (do let (a, b, ms) ← toyScheme.U.runHonest toyScheme.T toyUK toyTK 0
          pure (a.join, b.join, ms)) ∧
    (∀ x ∈ support (challengeSession ProbCompLift.id (honestRelay toyScheme 0) toyUK toyTK),
      x.1.challengeTr.entries = []) := by
  have hcs : challengeSession ProbCompLift.id (honestRelay toyScheme 0) toyUK toyTK =
      pure (⟨none, ⟨[]⟩, [⟨[(UMsg.bundle toyBundle, 0)]⟩]⟩,
        ((), (⟨1, ⟨(AliceState.start toyUK : toyScheme.U.State), ⟨[]⟩⟩, false,
          [⟨(BobState.awaiting toyTK toySession () : toyScheme.T.State),
            ⟨[(UMsg.bundle toyBundle, 0)]⟩, none, false⟩]⟩ : Env toyScheme), toyTK)) := rfl
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  have hx' := LawfulMonadAttach.eq_of_canReturn_pure (m := ProbComp) (hcs ▸ hx)
  subst hx'
  rfl

/-- Scheme where `T` opens with `1` and `U` rejects every message. -/
private def rejectingToy : Scheme ProbComp Bool Unit Unit ℕ where
  rounds := 2
  setup := pure ((), ())
  U := {
    State := Unit
    init := fun _ => pure (.waitForMsg ())
    step := fun _ _ => pure .reject
    output := fun _ => pure none
  }
  T := {
    State := Unit
    init := fun _ => pure (.speakFirst () 1)
    step := fun _ _ => pure .reject
    output := fun _ => pure none
  }

/-- Rejected-delivery regression: `relayRun` retains the sent opening message `[1]`, matching
`runHonest` at both `fuel = 1` and `fuel = 4`. -/
theorem rejectingToy_relayRun_eq_runHonest :
    relayRun ProbCompLift.id rejectingToy () () 1 =
      (do let (a, b, ms) ← rejectingToy.U.runHonest rejectingToy.T () () 1
          pure (a.join, b.join, ms)) ∧
    relayRun ProbCompLift.id rejectingToy () () 4 =
      (do let (a, b, ms) ← rejectingToy.U.runHonest rejectingToy.T () () 4
          pure (a.join, b.join, ms)) ∧
    relayRun ProbCompLift.id rejectingToy () () 1 = pure (none, none, [1]) :=
  ⟨rfl, rfl, rfl⟩

/-- Sender-already-done scheme (`T` finishes on its first reply with `done = true`, then `U` sends
one more message `3`). -/
private def finishingToy : Scheme Id ℕ Unit Unit ℕ where
  rounds := 3
  setup := pure ((), ())
  U := {
    State := ℕ
    init := fun _ => pure (.speakFirst 0 1)
    step := fun st w => pure (.acceptAndSend (st + 1) (w + 1) false)
    output := fun _ => pure none
  }
  T := {
    State := ℕ
    init := fun _ => pure (.waitForMsg 0)
    step := fun st w => pure (.acceptAndSend (st + 1) (w + 1) true)
    output := fun st => pure (if st = 0 then none else some (some st))
  }

private def idLift : ProbCompLift Id where
  liftProbComp := simulateQ' (fun _ => (pure 0 : Id _))

/-- Sender-already-done regression: `relayRun` matches `runHonest` at `fuel = 10` without
re-stepping the finished party `T`. -/
theorem finishingToy_relayRun_eq_runHonest :
    relayRun idLift finishingToy () () 10 = (none, some 1, [1, 2, 3]) ∧
    relayRun idLift finishingToy () () 10 =
      (do let (a, b, ms) ← finishingToy.U.runHonest finishingToy.T () () 10
          pure (a.join, b.join, ms)) :=
  ⟨rfl, rfl⟩

/-! ## `PQXDHGen.UAKE.toyScheme` witness (independent of `honestA`, zero `sorryAx`) -/

/-- `honestRelay toyScheme 4` satisfies `honestRelayBudget 4 = ⟨⟨1, 2, 2, 0, 0⟩, 0⟩`. -/
theorem toyScheme_honestRelay_within :
    (honestRelay toyScheme 4).Within (honestRelayBudget 4) :=
  honestRelay_within toyScheme 4

/-- Explicit distribution of `challengeSession` for `honestRelay toyScheme 4`. -/
private theorem toyScheme_honestRelay_challengeSession :
    challengeSession ProbCompLift.id (honestRelay toyScheme 4) toyUK toyTK =
      (($[0..2] : ProbComp (Fin 3)) >>= fun x =>
        let trU : Transcript (UMsg toyTypes Unit) :=
          ⟨[(UMsg.bundle toyBundle, 1),
            (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 2),
            (UMsg.confirmation (), 5)]⟩
        let trT : Transcript (UMsg toyTypes Unit) :=
          ⟨[(UMsg.bundle toyBundle, 0),
            (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 3),
            (UMsg.confirmation (), 4)]⟩
        pure (⟨some ⟨⟩, trU, [trT]⟩,
         ((), (⟨6, ⟨(AliceState.done toyUK (toyAV x) (.ok (0, ())) () : toyScheme.U.State), trU⟩,
           true, [⟨(BobState.done toyTK toySession () (toyBV x) () : toyScheme.T.State), trT,
             some (some ⟨⟩), false⟩]⟩ : Env toyScheme), toyTK))) := by
  have hcs_bind :
      challengeSession ProbCompLift.id (honestRelay toyScheme 4) toyUK toyTK =
        (($[0..2] : ProbComp (Fin 3)) >>= fun x =>
          let trU : Transcript (UMsg toyTypes Unit) :=
            ⟨[(UMsg.bundle toyBundle, 1),
              (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 2),
              (UMsg.confirmation (), 5)]⟩
          let trT : Transcript (UMsg toyTypes Unit) :=
            ⟨[(UMsg.bundle toyBundle, 0),
              (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 3),
              (UMsg.confirmation (), 4)]⟩
          pure (⟨some ⟨⟩, trU, [trT]⟩,
           ((), (⟨6, ⟨(AliceState.done toyUK (toyAV x) (.ok (0, ())) () : toyScheme.U.State), trU⟩,
             true, [⟨(BobState.done toyTK toySession () (toyBV x) () : toyScheme.T.State), trT,
               some (some ⟨⟩), false⟩]⟩ : Env toyScheme), toyTK))) := by
    have hstep :
        (simulateQ (oracleImpl ProbCompLift.id toyScheme toyTK)
          ((honestRelay toyScheme 4).challenge toyUK none)).run
          ⟨0, ⟨AliceState.start toyUK, ⟨[]⟩⟩, false, []⟩ =
        (($[0..2] : ProbComp (Fin 3)) >>= fun x =>
          let trU : Transcript (UMsg toyTypes Unit) :=
            ⟨[(UMsg.bundle toyBundle, 1),
              (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 2),
              (UMsg.confirmation (), 5)]⟩
          let trT : Transcript (UMsg toyTypes Unit) :=
            ⟨[(UMsg.bundle toyBundle, 0),
              (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 3),
              (UMsg.confirmation (), 4)]⟩
          pure ((), (⟨6, ⟨(AliceState.done toyUK (toyAV x) (.ok (0, ())) () : toyScheme.U.State),
            trU⟩, true, [⟨(BobState.done toyTK toySession () (toyBV x) () : toyScheme.T.State),
              trT, some (some ⟨⟩), false⟩]⟩ : Env toyScheme))) := by
      refine (show _ = (($[0..2] : ProbComp (Fin 3)) >>= fun x =>
        (simulateQ (oracleImpl ProbCompLift.id toyScheme toyTK)
          (honestRelayLoop (K := ToyKey) 0 3 (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) ())
            true)).run
          (⟨3, ⟨AliceState.sent toyUK (toyAV x) (.ok (0, ())) (),
              ⟨[(UMsg.bundle toyBundle, 1),
                (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 2)]⟩⟩,
            false,
            [⟨BobState.awaiting toyTK toySession (),
              ⟨[(UMsg.bundle toyBundle, 0)]⟩, none, false⟩]⟩ : Env toyScheme)) from rfl).trans ?_
      refine bind_congr (m := ProbComp) fun x => ?_
      dsimp only [honestRelayLoop]
      rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      simp only [oracleImpl, QueryImpl.add_apply_inr, opImpl, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, List.getElem?_cons_zero, toy_T_initial, pure_bind]
      rfl
    unfold challengeSession
    change ((simulateQ (oracleImpl ProbCompLift.id toyScheme toyTK)
        ((honestRelay toyScheme 4).challenge toyUK none)).run
        ⟨0, ⟨AliceState.start toyUK, ⟨[]⟩⟩, false, []⟩ >>= fun p =>
      toyScheme.U.output p.2.challenge.state >>= fun k0 =>
      pure ((⟨k0.join, p.2.challenge.transcript,
          p.2.tSessions.map (·.transcript)⟩ : ChallengeResult toyScheme),
        (p.1, p.2, toyTK))) = _
    rw [hstep]
    exact (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun x => by fin_cases x <;> rfl)
  exact hcs_bind

/-- Direct zero-`sorryAx` witness that `honestRelay toyScheme 4` completes with matching keys with
probability `1`, established independently of `honestA`. -/
theorem toyScheme_honestRelay_completes :
    Pr{let z ← (do
        let (u, t) ← toyScheme.setup
        relayRun ProbCompLift.id toyScheme u t 4)}[z.1.isSome ∧ z.1 = z.2.1] = 1 := by
  have hrun : (do
      let (u, t) ← toyScheme.setup
      relayRun ProbCompLift.id toyScheme u t 4) =
      (($[0..2] : ProbComp (Fin 3)) >>= fun x =>
        pure (some ⟨⟩, some ⟨⟩,
          [UMsg.bundle toyBundle, UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (),
            UMsg.confirmation ()])) := by
    rw [toy_setup, pure_bind]
    dsimp only
    unfold relayRun
    rw [toyScheme_honestRelay_challengeSession]
    exact (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun x => by fin_cases x <;> rfl)
  rw [hrun, prEvent_eq_one_iff]
  intro z hz
  obtain ⟨x, -, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  rw [MonadAttach.support_pure] at hz
  subst hz
  exact ⟨rfl, rfl⟩

/-- Direct zero-`sorryAx` witness that `honestRelay toyScheme 4` has `partneredAdvantage = 0 < 1/2`
against `toyScheme` over `genPartnering`. -/
theorem toyScheme_honestRelay_partneredAdvantage_zero :
    partneredAdvantage ProbCompRuntime.probComp
      (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
      (honestRelay toyScheme 4) = 0 ∧
    partneredAdvantage ProbCompRuntime.probComp
      (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
      (honestRelay toyScheme 4) < 1 / 2 := by
  have hpart : ∀ x : Fin 3,
      (genPartnering (toyOps true) toyAE toyPrm () false .oneTime).partner
        (AliceState.done toyUK (toyAV x) (.ok (0, ())) ())
        (BobState.done toyTK toySession () (toyBV x) ()) := fun x => by
    fin_cases x <;> exact ⟨((0, 0, ()), (_, _, _, none, 0)), rfl, rfl⟩
  have hauth : ∀ x : Fin 3,
      authPartnered (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
        (AliceState.done toyUK (toyAV x) (.ok (0, ())) ())
        ⟨[(UMsg.bundle toyBundle, 1),
          (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 2),
          (UMsg.confirmation (), 5)]⟩
        [⟨BobState.done toyTK toySession () (toyBV x) (),
          ⟨[(UMsg.bundle toyBundle, 0),
            (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 3),
            (UMsg.confirmation (), 4)]⟩,
          some (some ⟨⟩), false⟩] := fun x =>
    ⟨_, List.mem_singleton.mpr rfl, ⟨⟨⟩, rfl⟩, hpart x, 5, 4, rfl, rfl, by omega⟩
  have hrev : ∀ x : Fin 3,
      ¬ revealedPartnered (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
        (AliceState.done toyUK (toyAV x) (.ok (0, ())) ())
        [⟨BobState.done toyTK toySession () (toyBV x) (),
          ⟨[(UMsg.bundle toyBundle, 0),
            (UMsg.initial (wireOf toyPrm toyBundle (toyAV x)) (), 3),
            (UMsg.confirmation (), 4)]⟩,
          some (some ⟨⟩), false⟩] := fun x ⟨t, ht, htr, _⟩ => by
    rw [List.mem_singleton] at ht
    subst ht
    cases htr
  have hexp :
      PartneredExp ProbCompRuntime.probComp.toProbCompLift
        (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
        (honestRelay toyScheme 4) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($[0..2] : ProbComp (Fin 3)) >>= fun _ => pure (false == b)) := by
    classical
    unfold PartneredExp
    rw [toy_setup, pure_bind]
    dsimp only
    refine bind_congr (m := ProbComp) fun b => ?_
    change (challengeSession ProbCompLift.id (honestRelay toyScheme 4) toyUK toyTK >>= fun p =>
      let (cr, st) := p
      let (_, env, _) := st
      if cr.K0.isNone then
        finalizePartnered ProbCompLift.id
          (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
          (honestRelay toyScheme 4) st cr b none
      else if !decide (authPartnered
          (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
          env.challenge.state cr.challengeTr env.tSessions) then
        pure true
      else (some <$> ($ᵗ ToyKey : ProbComp ToyKey)) >>= fun K1 =>
        finalizePartnered ProbCompLift.id
          (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
          (honestRelay toyScheme 4) st cr b K1) = _
    rw [toyScheme_honestRelay_challengeSession]
    refine (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun x => ?_)
    refine (pure_bind _ _).trans ?_
    dsimp only
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, decide_eq_true (hauth x),
      Bool.not_true, finalizePartnered, honestRelay, simulateQ_pure, StateT.run_pure,
      decide_eq_false (hrev x), bind_map_left, pure_bind,
      show ($ᵗ ToyKey : ProbComp ToyKey) = pure ⟨⟩ from rfl]
  have hW : Pr{let y ← (PartneredExp ProbCompRuntime.probComp.toProbCompLift
      (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
      (honestRelay toyScheme 4))}[y = true] = 1 / 2 := by
    rw [hexp, prEvent_bind_uniformBool, prEvent_bind_uniformFin3_const,
      prEvent_bind_uniformFin3_const]
    simp
  have hA : partneredAdvantage ProbCompRuntime.probComp
      (genPartnering (toyOps true) toyAE toyPrm () false .oneTime)
      (honestRelay toyScheme 4) = 0 := by
    rw [partneredAdvantage, ProbCompRuntime.probComp_evalDist,
      ← prEvent_eq_evalDist_singleton, hW]
    norm_num
  exact ⟨hA, by rw [hA]; norm_num⟩

end ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures

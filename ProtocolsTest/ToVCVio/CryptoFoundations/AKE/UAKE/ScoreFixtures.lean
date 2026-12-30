/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.RustOracleComp
import Protocols.ToVCVio.CryptoFoundations.AEAD.Scores
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Scores

/-!
# Score, fault-control, and bit-flipping fixtures for UAKE and AEAD

Zero-`sorry`, zero-`sorryAx` fixtures checking the raw outcome scores
`(prWin, prLoss, runtime.prFail)`, `ZeroLostMass`, the defect bound
`abs_boolBias_sub_two_mul_absDiff_half_le_prFail`, and the UAKE versus AEAD bit-flipping
asymmetry:

1. **UAKE fault controls (`rustRuntime`):**
   - `allFaultUAKE`: `(0, 0, 1)`, `signed = -1/2`, `advantage = 1/2`, `boolBias = 0`;
   - `halfFaultForgeUAKE`: `(1/2, 0, 1/2)`, `signed = 0`, `advantage = 0`, `boolBias = 1/2`
     (a 100% conditional forgery on surviving runs appears as `advantage = 0`);
   - `halfFaultCoinUAKE`: `(1/4, 1/4, 1/2)`, `signed = -1/4`, `advantage = 1/4`, `boolBias = 0`;
   - `totalCoinUAKE`: `(1/2, 1/2, 0)`, `ZeroLostMass`, `advantage = 0 < 1/2`.
2. **AEAD fault controls (`rustRuntime`) with active encrypt queries:**
   - `allFaultAEAD` on `IND_CPA_GameM`, `INT_CTXT_GameM`, and `INT_CTXT_D_GameM`;
   - `halfFaultLeakAEAD` on `IND_CPA_GameM` (`(1/2, 0, 1/2)`, `IND_CPA_AdvantageM = 0`),
     `INT_CTXT_GameM`, and `INT_CTXT_D_GameM`;
   - `otpAEAD`: total 1-query one-time pad on `ProbComp` with `IND_CPA_Advantage = 0 < 1/2`.
3. **UAKE forgery bit-flipping asymmetry (`forgeryFlipUAKE_strict`):**
   A two-message `Bool`-key toy with `Pr[forgery] = 1/4`, giving `prWin(A) = 7/16`,
   `prWin(A.flip) = 13/16`, `signed(A) = -1/16`, `signed(A.flip) = 5/16`, and strict inequality
   `advantage(A) = 1/16 < 5/16 = max (signed A) (signed A.flip)`.
-/

open MeasureTheory OracleSpec OracleComp AKE AKE.UAKE AEAD Protocols.Realization
open scoped ENNReal

namespace ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures

/-! ## Measure evaluation helpers on `ProbComp` and `rustRuntime` -/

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

private theorem prEvent_bind_uniformFin4 {α : Type} (f : Fin 4 → ProbComp α) (p : α → Prop) :
    Pr{let y ← (($[0..3] : ProbComp (Fin 4)) >>= f)}[p y] =
      (Pr{let y ← f 0}[p y] + Pr{let y ← f 1}[p y] +
        Pr{let y ← f 2}[p y] + Pr{let y ← f 3}[p y]) / 4 := by
  rw [prEvent_bind_eq_lintegral_of_discrete, lintegral_fintype, Fin.sum_univ_four]
  have h0 : ∀ i : Fin 4, 𝒟[($[0..3] : ProbComp (Fin 4))] {i} = 4⁻¹ := fun i => by
    rw [← prEvent_eq_evalDist_singleton, ProbComp.prEvent_uniformFin]
    have hc : (Finset.univ.filter fun x : Fin 4 => x = i).card = 1 := by
      simp [Finset.filter_eq']
    rw [hc]
    norm_num
  simp only [h0, div_eq_mul_inv]
  ring

private theorem ennreal_half_div_two : (2⁻¹ : ℝ≥0∞) / 2 = 1 / 4 := by
  rw [div_eq_mul_inv, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private theorem ennreal_half_ne_zero : (1 / 2 : ℝ≥0∞) ≠ 0 := by
  intro h
  have := congrArg ENNReal.toReal h
  norm_num at this

private def panicComp {α : Type} : RustOracleComp unifSpec α :=
  liftResult (Aeneas.Std.Result.fail .panic)

private def halfPanic : RustOracleComp unifSpec Unit := do
  let c ← liftM ($ᵗ Bool : ProbComp Bool)
  if c then pure () else panicComp

private theorem run_panicComp {α : Type} :
    (panicComp : RustOracleComp unifSpec α).run = pure (.error (.panic .panic)) := rfl

private theorem run_bind_panicComp {α β : Type} (f : α → RustOracleComp unifSpec β) :
    ((panicComp : RustOracleComp unifSpec α) >>= f).run = pure (.error (.panic .panic)) := by
  rw [ExceptT.run_bind, run_panicComp, pure_bind]

/-! ## UAKE fault controls -/

/-- A one-step UAKE `U` party that accepts any message with key `false` and `T` never speaks. -/
private def acceptU {m : Type → Type} [Monad m] : Party m Unit Unit (Option Bool) where
  State := Bool
  init _ := pure (.waitForMsg false)
  step _ _ := pure (.complete true)
  output st := pure (if st then some (some false) else none)

private def silentT {m : Type → Type} [Monad m] : Party m Unit Unit (Option Bool) where
  State := Unit
  init _ := pure (.waitForMsg ())
  step _ _ := pure .reject
  output _ := pure none

/-- Scheme whose `setup` always panics. -/
private def allFaultScheme : UAKE.Scheme (RustOracleComp unifSpec) Bool Unit Unit Unit where
  rounds := 2
  setup := panicComp
  U := acceptU
  T := silentT

/-- Scheme whose `setup` succeeds w.p. `1/2` and panics w.p. `1/2`. -/
private def halfFaultScheme : UAKE.Scheme (RustOracleComp unifSpec) Bool Unit Unit Unit where
  rounds := 2
  setup := do let _ ← halfPanic; pure ((), ())
  U := acceptU
  T := silentT

/-- Total `ProbComp` scheme with the same parties. -/
private def totalScheme : UAKE.Scheme ProbComp Bool Unit Unit Unit where
  rounds := 2
  setup := pure ((), ())
  U := acceptU
  T := silentT

/-- Adversary that forces `U` to accept without opening any `T` session (outright forgery). -/
private def forgeUakeA {m : Type → Type} {p : UAKE.Scheme m Bool Unit Unit Unit} :
    Adversary p where
  State := Unit
  challenge _ _ := do
    let _ ← liftM (OracleSpec.query (spec := unifSpec + oracleSpec Bool Unit)
      (.inr (.stepChallenge ())))
    pure ()
  post _ _ := pure false

/-- Adversary that makes no queries and guesses `false`. -/
private def idleUakeA {m : Type → Type} {p : UAKE.Scheme m Bool Unit Unit Unit} :
    Adversary p where
  State := Unit
  challenge _ _ := pure ()
  post _ _ := pure false

private theorem allFaultUAKE_run :
    (Exp rustRuntime.toProbCompLift (forgeUakeA (p := allFaultScheme))).run =
      pure (.error (.panic .panic)) := by
  unfold Exp
  exact run_bind_panicComp _

/-- All-fault UAKE control: `(prWin, prLoss, prFail) = (0, 0, 1)`, `signed = -1/2`,
`advantage = 1/2`, `boolBias = 0`, and the defect bound holds with equality (`1 = 1`). -/
theorem allFaultUAKE_scores :
    let e := Exp rustRuntime.toProbCompLift (forgeUakeA (p := allFaultScheme))
    prWin rustRuntime e = 0 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    signedAdvantage rustRuntime (forgeUakeA (p := allFaultScheme)) = -1 / 2 ∧
    advantage rustRuntime (forgeUakeA (p := allFaultScheme)) = 1 / 2 ∧
    boolBiasAdvantage rustRuntime (forgeUakeA (p := allFaultScheme)) = 0 ∧
    abs (boolBiasAdvantage rustRuntime (forgeUakeA (p := allFaultScheme)) -
      2 * advantage rustRuntime (forgeUakeA (p := allFaultScheme))) =
        (rustRuntime.prFail e).toReal := by
  dsimp only
  set e := Exp rustRuntime.toProbCompLift (forgeUakeA (p := allFaultScheme))
  have hW : prWin rustRuntime e = 0 := by
    rw [prWin, probOutput_rustRuntime, allFaultUAKE_run]; simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, allFaultUAKE_run]; simp
  have hF : rustRuntime.prFail e = 1 := by
    rw [probFailure_rustRuntime, allFaultUAKE_run]; simp [Except.toBool]
  have hB : boolBiasAdvantage rustRuntime (forgeUakeA (p := allFaultScheme)) = 0 := by
    rw [boolBiasAdvantage, Measure.toReal_boolBias]
    change abs ((prWin rustRuntime e).toReal - (prLoss rustRuntime e).toReal) = 0
    rw [hW, hL]; norm_num
  have hS : signedAdvantage rustRuntime (forgeUakeA (p := allFaultScheme)) = -1 / 2 := by
    rw [signedAdvantage, hW]; norm_num
  have hA : advantage rustRuntime (forgeUakeA (p := allFaultScheme)) = 1 / 2 := by
    change abs ((prWin rustRuntime e).toReal - 1 / 2) = 1 / 2
    rw [hW]; norm_num
  refine ⟨hW, hL, hF, fun h0 => by rw [h0] at hF; exact zero_ne_one hF, hS, hA, hB, ?_⟩
  rw [hB, hA, hF]; norm_num

private theorem halfFaultForgeUAKE_run :
    (Exp rustRuntime.toProbCompLift (forgeUakeA (p := halfFaultScheme))).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun c =>
        if c then (($ᵗ Bool : ProbComp Bool) >>= fun _ => pure (.ok true))
        else pure (.error (.panic .panic))) := by
  unfold Exp
  simp only [halfFaultScheme, halfPanic, bind_assoc, ExceptT.run_bind, ExceptT.run_liftM,
    map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
  refine bind_congr (m := ProbComp) fun c => ?_
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_panicComp, pure_bind]
  | true =>
    simp only [↓reduceIte, rustRuntime, ProbCompLift.ofMonadLift, MonadHom.ofLift_apply,
      ExceptT.run_liftM, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr (m := ProbComp) fun b => rfl

/-- Half-failure forgery control: surviving half of runs are 100% forgeries, yet
`(prWin, prLoss, prFail) = (1/2, 0, 1/2)` gives `signed = 0` and `advantage = 0`, while
`boolBias = 1/2` detects the asymmetry and saturates the defect bound. -/
theorem halfFaultForgeUAKE_scores :
    let e := Exp rustRuntime.toProbCompLift (forgeUakeA (p := halfFaultScheme))
    prWin rustRuntime e = 1 / 2 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 / 2 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    signedAdvantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 0 ∧
    advantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 0 ∧
    boolBiasAdvantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 1 / 2 ∧
    abs (boolBiasAdvantage rustRuntime (forgeUakeA (p := halfFaultScheme)) -
      2 * advantage rustRuntime (forgeUakeA (p := halfFaultScheme))) =
        (rustRuntime.prFail e).toReal := by
  dsimp only
  set e := Exp rustRuntime.toProbCompLift (forgeUakeA (p := halfFaultScheme))
  have hW : prWin rustRuntime e = 1 / 2 := by
    rw [prWin, probOutput_rustRuntime, halfFaultForgeUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool_const]
    simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, halfFaultForgeUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool_const]
    simp
  have hF : rustRuntime.prFail e = 1 / 2 := by
    rw [probFailure_rustRuntime, halfFaultForgeUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool_const]
    simp [Except.toBool]
  have hB : boolBiasAdvantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 1 / 2 := by
    rw [boolBiasAdvantage, Measure.toReal_boolBias]
    change abs ((prWin rustRuntime e).toReal - (prLoss rustRuntime e).toReal) = 1 / 2
    rw [hW, hL]; norm_num
  have hS : signedAdvantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 0 := by
    rw [signedAdvantage, hW]; norm_num
  have hA : advantage rustRuntime (forgeUakeA (p := halfFaultScheme)) = 0 := by
    change abs ((prWin rustRuntime e).toReal - 1 / 2) = 0
    rw [hW]; norm_num
  refine ⟨hW, hL, hF, fun h0 => ennreal_half_ne_zero (hF.symm.trans h0), hS, hA, hB, ?_⟩
  rw [hB, hA, hF]; norm_num

private theorem halfFaultCoinUAKE_run :
    (Exp rustRuntime.toProbCompLift (idleUakeA (p := halfFaultScheme))).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun c =>
        if c then (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (.ok (false == b)))
        else pure (.error (.panic .panic))) := by
  unfold Exp
  simp only [halfFaultScheme, halfPanic, bind_assoc, ExceptT.run_bind, ExceptT.run_liftM,
    map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
  refine bind_congr (m := ProbComp) fun c => ?_
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_panicComp, pure_bind]
  | true =>
    simp only [↓reduceIte, rustRuntime, ProbCompLift.ofMonadLift, MonadHom.ofLift_apply,
      ExceptT.run_liftM, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr (m := ProbComp) fun b => rfl

/-- Half-failure fair-coin control: `(prWin, prLoss, prFail) = (1/4, 1/4, 1/2)`,
`signed = -1/4`, `advantage = 1/4`, `boolBias = 0`, saturating the defect bound. -/
theorem halfFaultCoinUAKE_scores :
    let e := Exp rustRuntime.toProbCompLift (idleUakeA (p := halfFaultScheme))
    prWin rustRuntime e = 1 / 4 ∧
    prLoss rustRuntime e = 1 / 4 ∧
    rustRuntime.prFail e = 1 / 2 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    signedAdvantage rustRuntime (idleUakeA (p := halfFaultScheme)) = -1 / 4 ∧
    advantage rustRuntime (idleUakeA (p := halfFaultScheme)) = 1 / 4 ∧
    boolBiasAdvantage rustRuntime (idleUakeA (p := halfFaultScheme)) = 0 ∧
    abs (boolBiasAdvantage rustRuntime (idleUakeA (p := halfFaultScheme)) -
      2 * advantage rustRuntime (idleUakeA (p := halfFaultScheme))) =
        (rustRuntime.prFail e).toReal := by
  dsimp only
  set e := Exp rustRuntime.toProbCompLift (idleUakeA (p := halfFaultScheme))
  have hW : prWin rustRuntime e = 1 / 4 := by
    rw [prWin, probOutput_rustRuntime, halfFaultCoinUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool]
    simpa using ennreal_half_div_two
  have hL : prLoss rustRuntime e = 1 / 4 := by
    rw [prLoss, probOutput_rustRuntime, halfFaultCoinUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool]
    simpa using ennreal_half_div_two
  have hF : rustRuntime.prFail e = 1 / 2 := by
    rw [probFailure_rustRuntime, halfFaultCoinUAKE_run, prEvent_bind_uniformBool]
    simp only [↓reduceIte, Bool.false_eq_true, prEvent_bind_uniformBool, Except.toBool]
    simp
  have hB : boolBiasAdvantage rustRuntime (idleUakeA (p := halfFaultScheme)) = 0 := by
    rw [boolBiasAdvantage, Measure.toReal_boolBias]
    change abs ((prWin rustRuntime e).toReal - (prLoss rustRuntime e).toReal) = 0
    rw [hW, hL]; norm_num
  have hS : signedAdvantage rustRuntime (idleUakeA (p := halfFaultScheme)) = -1 / 4 := by
    rw [signedAdvantage, hW]; norm_num
  have hA : advantage rustRuntime (idleUakeA (p := halfFaultScheme)) = 1 / 4 := by
    change abs ((prWin rustRuntime e).toReal - 1 / 2) = 1 / 4
    rw [hW]; norm_num
  refine ⟨hW, hL, hF, fun h0 => ennreal_half_ne_zero (hF.symm.trans h0), hS, hA, hB, ?_⟩
  rw [hB, hA, hF]; norm_num

/-- Positive total UAKE witness on `ProbComp`: `ZeroLostMass`, `advantage = 0 < 1/2`. -/
theorem totalCoinUAKE_scores :
    let e := Exp ProbCompRuntime.probComp.toProbCompLift (idleUakeA (p := totalScheme))
    prWin ProbCompRuntime.probComp e = 1 / 2 ∧
    prLoss ProbCompRuntime.probComp e = 1 / 2 ∧
    ProbCompRuntime.probComp.prFail e = 0 ∧
    ZeroLostMass ProbCompRuntime.probComp e ∧
    signedAdvantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 ∧
    advantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 ∧
    advantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) < 1 / 2 ∧
    boolBiasAdvantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 := by
  dsimp only
  set e := Exp ProbCompRuntime.probComp.toProbCompLift (idleUakeA (p := totalScheme))
  have he : e = (($ᵗ Bool : ProbComp Bool) >>= fun b => pure (false == b)) := by
    change (do
      let (uk, tk) ← totalScheme.setup
      let b ← ($ᵗ Bool : ProbComp Bool)
      let (cr, st) ← challengeSession ProbCompLift.id (idleUakeA (p := totalScheme)) uk tk
      if cr.K0.isNone then finalize ProbCompLift.id (idleUakeA (p := totalScheme)) st cr b none
      else if !isPingPong cr then return true
      else do
        let K1 ← some <$> ($ᵗ Bool : ProbComp Bool)
        finalize ProbCompLift.id (idleUakeA (p := totalScheme)) st cr b K1) = _
    rw [show totalScheme.setup = pure ((), ()) from rfl, pure_bind]
    refine bind_congr (m := ProbComp) fun b => rfl
  have hW : prWin ProbCompRuntime.probComp e = 1 / 2 := by
    rw [prWin, ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, he,
      prEvent_bind_uniformBool]
    simp
  have hL : prLoss ProbCompRuntime.probComp e = 1 / 2 := by
    rw [prLoss, ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, he,
      prEvent_bind_uniformBool]
    simp
  have h0 : ZeroLostMass ProbCompRuntime.probComp e := zeroLostMass_probComp e
  have hS : signedAdvantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 := by
    rw [signedAdvantage, hW]; norm_num
  have hA : advantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 := by
    change abs ((prWin ProbCompRuntime.probComp e).toReal - 1 / 2) = 0
    rw [hW]; norm_num
  have hB : boolBiasAdvantage ProbCompRuntime.probComp (idleUakeA (p := totalScheme)) = 0 := by
    rw [boolBiasAdvantage_eq_two_mul_advantage _ _ h0, hA]; norm_num
  exact ⟨hW, hL, h0, h0, hS, hA, by rw [hA]; norm_num, hB⟩

/-! ## AEAD fault controls with active encrypt queries -/

private def constLen : Bool → ℕ := fun _ => 1

/-- Monadic AEAD whose `encrypt` always panics. -/
private def allFaultAEAD : AEAD.Scheme (RustOracleComp unifSpec) Bool Bool Unit Bool where
  encrypt _ _ _ := panicComp
  decrypt _ _ _ := none

/-- Monadic AEAD whose `encrypt` leaks the plaintext w.p. `1/2` and panics w.p. `1/2`, while
`decrypt` accepts every ciphertext. -/
private def halfFaultLeakAEAD : AEAD.Scheme (RustOracleComp unifSpec) Bool Bool Unit Bool where
  encrypt _ _ m := do let _ ← halfPanic; pure m
  decrypt _ _ c := some c

/-- One-query IND-CPA adversary that queries `((), false, true)` and returns the ciphertext. -/
private def cpaQueryA {m : Type → Type} [Monad m] {aead : AEAD.Scheme m Bool Bool Unit Bool} :
    IND_CPA_AdversaryM aead constLen where
  run := liftM (OracleSpec.query
    (spec := unifSpec + (EqualLengthChallenge Unit Bool constLen →ₒ Bool))
    (.inr ⟨(), false, true, rfl⟩))

/-- Plain INT-CTXT adversary that makes one encrypt query and outputs a forged ciphertext `!c`. -/
private def ctxtForgeQueryA {m : Type → Type} [Monad m]
    {aead : AEAD.Scheme m Bool Bool Unit Bool} : INT_CTXT_AdversaryM aead where
  run := do
    let c ← liftM (OracleSpec.query (spec := unifSpec + ((Unit × Bool) →ₒ Bool))
      (.inr ((), false)))
    pure ((), !c)

/-- Decryption-oracle INT-CTXT adversary that makes one encrypt query and decrypts `!c`. -/
private def ctxtDecForgeQueryA {m : Type → Type} [Monad m]
    {aead : AEAD.Scheme m Bool Bool Unit Bool} : INT_CTXT_D_AdversaryM aead where
  run := do
    let c ← liftM (OracleSpec.query
      (spec := unifSpec + (((Unit × Bool) →ₒ Bool) + ((Unit × Bool) →ₒ Option Bool)))
      (.inr (.inl ((), false))))
    let _ ← liftM (OracleSpec.query
      (spec := unifSpec + (((Unit × Bool) →ₒ Bool) + ((Unit × Bool) →ₒ Option Bool)))
      (.inr (.inr ((), !c))))
    pure ()

private theorem allFaultAEAD_cpa_run :
    (IND_CPA_GameM rustRuntime.toProbCompLift allFaultAEAD cpaQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ =>
        ($ᵗ Bool : ProbComp Bool) >>= fun _ => pure (.error (.panic .panic))) := by
  simp only [IND_CPA_GameM, rustRuntime, ProbCompLift.ofMonadLift,
    MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp,
    bind_assoc]
  refine bind_congr (m := ProbComp) fun k => bind_congr (m := ProbComp) fun b => rfl

/-- All-fault AEAD IND-CPA control (active query): `(0, 0, 1)`, `advantage = 1/2`,
`boolBias = 0`. -/
theorem allFaultAEAD_cpa_scores :
    let e := IND_CPA_GameM rustRuntime.toProbCompLift allFaultAEAD cpaQueryA
    prWin rustRuntime e = 0 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    IND_CPA_SignedAdvantageM rustRuntime allFaultAEAD cpaQueryA = -1 / 2 ∧
    IND_CPA_AdvantageM rustRuntime allFaultAEAD cpaQueryA = 1 / 2 ∧
    IND_CPA_BoolBiasAdvantageM rustRuntime allFaultAEAD cpaQueryA = 0 := by
  dsimp only
  set e := IND_CPA_GameM rustRuntime.toProbCompLift allFaultAEAD cpaQueryA
  have hW : prWin rustRuntime e = 0 := by
    rw [prWin, probOutput_rustRuntime, allFaultAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const]; simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, allFaultAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const]; simp
  have hF : rustRuntime.prFail e = 1 := by
    rw [probFailure_rustRuntime, allFaultAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const]; simp [Except.toBool]
  have hS : IND_CPA_SignedAdvantageM rustRuntime allFaultAEAD cpaQueryA = -1 / 2 := by
    rw [IND_CPA_SignedAdvantageM, hW]; norm_num
  have hA : IND_CPA_AdvantageM rustRuntime allFaultAEAD cpaQueryA = 1 / 2 := by
    rw [IND_CPA_AdvantageM, hW]; norm_num
  have hB : IND_CPA_BoolBiasAdvantageM rustRuntime allFaultAEAD cpaQueryA = 0 := by
    rw [IND_CPA_BoolBiasAdvantageM, Measure.toReal_boolBias]
    change abs ((prWin rustRuntime e).toReal - (prLoss rustRuntime e).toReal) = 0
    rw [hW, hL]; norm_num
  exact ⟨hW, hL, hF, fun h0 => by rw [h0] at hF; exact zero_ne_one hF, hS, hA, hB⟩

private theorem allFaultAEAD_ctxt_run :
    (INT_CTXT_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtForgeQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ => pure (.error (.panic .panic))) := by
  simp only [INT_CTXT_GameM, rustRuntime, ProbCompLift.ofMonadLift,
    MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp,
    bind_assoc]
  refine bind_congr (m := ProbComp) fun k => rfl

/-- All-fault AEAD plain INT-CTXT control (active query): `(0, 0, 1)`, `advantage = 0`. -/
theorem allFaultAEAD_ctxt_scores :
    let e := INT_CTXT_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtForgeQueryA
    prWin rustRuntime e = 0 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    INT_CTXT_AdvantageM rustRuntime allFaultAEAD ctxtForgeQueryA = 0 := by
  dsimp only
  set e := INT_CTXT_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtForgeQueryA
  have hW : prWin rustRuntime e = 0 := by
    rw [prWin, probOutput_rustRuntime, allFaultAEAD_ctxt_run, prEvent_bind_uniformBool_const]; simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, allFaultAEAD_ctxt_run, prEvent_bind_uniformBool_const]; simp
  have hF : rustRuntime.prFail e = 1 := by
    rw [probFailure_rustRuntime, allFaultAEAD_ctxt_run, prEvent_bind_uniformBool_const]
    simp [Except.toBool]
  exact ⟨hW, hL, hF, fun h0 => by rw [h0] at hF; exact zero_ne_one hF,
    by rw [INT_CTXT_AdvantageM, hW]; simp⟩

private theorem allFaultAEAD_ctxtD_run :
    (INT_CTXT_D_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtDecForgeQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ => pure (.error (.panic .panic))) := by
  simp only [INT_CTXT_D_GameM, rustRuntime,
    ProbCompLift.ofMonadLift, MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM,
    map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr (m := ProbComp) fun k => rfl

/-- All-fault AEAD INT-CTXT-D control (active query): `(0, 0, 1)`, `advantage = 0`. -/
theorem allFaultAEAD_ctxtD_scores :
    let e := INT_CTXT_D_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtDecForgeQueryA
    prWin rustRuntime e = 0 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    INT_CTXT_D_AdvantageM rustRuntime allFaultAEAD ctxtDecForgeQueryA = 0 := by
  dsimp only
  set e := INT_CTXT_D_GameM rustRuntime.toProbCompLift allFaultAEAD ctxtDecForgeQueryA
  have hW : prWin rustRuntime e = 0 := by
    rw [prWin, probOutput_rustRuntime, allFaultAEAD_ctxtD_run, prEvent_bind_uniformBool_const]
    simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, allFaultAEAD_ctxtD_run, prEvent_bind_uniformBool_const]
    simp
  have hF : rustRuntime.prFail e = 1 := by
    rw [probFailure_rustRuntime, allFaultAEAD_ctxtD_run, prEvent_bind_uniformBool_const]
    simp [Except.toBool]
  exact ⟨hW, hL, hF, fun h0 => by rw [h0] at hF; exact zero_ne_one hF,
    by rw [INT_CTXT_D_AdvantageM, hW]; simp⟩

private theorem halfFaultLeakAEAD_cpa_run :
    (IND_CPA_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD cpaQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ =>
        ($ᵗ Bool : ProbComp Bool) >>= fun _ =>
          ($ᵗ Bool : ProbComp Bool) >>= fun c =>
            if c then pure (.ok true) else pure (.error (.panic .panic))) := by
  simp only [IND_CPA_GameM, rustRuntime, ProbCompLift.ofMonadLift,
    MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp,
    Function.comp_apply, bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun k => bind_congr (m := ProbComp) fun b => ?_
  have hs :
      (simulateQ (cpaImplM { liftProbComp := MonadHom.ofLift ProbComp (RustOracleComp unifSpec) }
          halfFaultLeakAEAD constLen k b)
        (cpaQueryA (aead := halfFaultLeakAEAD)).run).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun c =>
        if c then pure (.ok (if b then true else false))
        else pure (.error (.panic .panic))) := by
    rw [cpaQueryA, simulateQ_spec_query]
    change (halfPanic >>= fun _ =>
      (pure (if b then true else false) : RustOracleComp unifSpec Bool)).run = _
    simp only [halfPanic, ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp,
      Function.comp_apply, bind_assoc, pure_bind]
    refine bind_congr (m := ProbComp) fun c => ?_
    cases c <;> rfl
  rw [hs, bind_assoc]
  refine bind_congr (m := ProbComp) fun c => ?_
  cases c <;> cases b <;> rfl

/-- Half-failure AEAD IND-CPA plaintext-leak control: surviving runs leak the bit with
probability `1`, yet `(prWin, prLoss, prFail) = (1/2, 0, 1/2)` gives `IND_CPA_AdvantageM = 0`
while `IND_CPA_BoolBiasAdvantageM = 1/2`. -/
theorem halfFaultLeakAEAD_cpa_scores :
    let e := IND_CPA_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD cpaQueryA
    prWin rustRuntime e = 1 / 2 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 / 2 ∧
    ¬ ZeroLostMass rustRuntime e ∧
    IND_CPA_SignedAdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 0 ∧
    IND_CPA_AdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 0 ∧
    IND_CPA_BoolBiasAdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 1 / 2 := by
  dsimp only
  set e := IND_CPA_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD cpaQueryA
  have hW : prWin rustRuntime e = 1 / 2 := by
    rw [prWin, probOutput_rustRuntime, halfFaultLeakAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, halfFaultLeakAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hF : rustRuntime.prFail e = 1 / 2 := by
    rw [probFailure_rustRuntime, halfFaultLeakAEAD_cpa_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp [Except.toBool]
  have hS : IND_CPA_SignedAdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 0 := by
    rw [IND_CPA_SignedAdvantageM, hW]; norm_num
  have hA : IND_CPA_AdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 0 := by
    rw [IND_CPA_AdvantageM, hW]; norm_num
  have hB : IND_CPA_BoolBiasAdvantageM rustRuntime halfFaultLeakAEAD cpaQueryA = 1 / 2 := by
    rw [IND_CPA_BoolBiasAdvantageM, Measure.toReal_boolBias]
    change abs ((prWin rustRuntime e).toReal - (prLoss rustRuntime e).toReal) = 1 / 2
    rw [hW, hL]; norm_num
  exact ⟨hW, hL, hF, fun h0 => ennreal_half_ne_zero (hF.symm.trans h0), hS, hA, hB⟩

private theorem halfFaultLeakAEAD_ctxt_run :
    (INT_CTXT_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtForgeQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ =>
        ($ᵗ Bool : ProbComp Bool) >>= fun c =>
          if c then pure (.ok true) else pure (.error (.panic .panic))) := by
  simp only [INT_CTXT_GameM, rustRuntime, ProbCompLift.ofMonadLift,
    MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp,
    Function.comp_apply, bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun k => ?_
  simp only [ctxtForgeQueryA, withUnifM, ctxtImplM, halfFaultLeakAEAD, halfPanic,
    simulateQ_bind, simulateQ_query, simulateQ_pure,
    OracleQuery.input_query, OracleQuery.cont_query, add_apply_inr, QueryImpl.add_apply_inr,
    StateT.run_bind, StateT.run_monadLift, monadLift_self,
    ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp, Function.comp_apply,
    bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun c => ?_
  cases c <;> rfl

/-- Half-failure AEAD plain INT-CTXT control: `(prWin, prLoss, prFail) = (1/2, 0, 1/2)`. -/
theorem halfFaultLeakAEAD_ctxt_scores :
    let e := INT_CTXT_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtForgeQueryA
    prWin rustRuntime e = 1 / 2 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 / 2 ∧
    INT_CTXT_AdvantageM rustRuntime halfFaultLeakAEAD ctxtForgeQueryA = 1 / 2 := by
  dsimp only
  set e := INT_CTXT_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtForgeQueryA
  have hW : prWin rustRuntime e = 1 / 2 := by
    rw [prWin, probOutput_rustRuntime, halfFaultLeakAEAD_ctxt_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, halfFaultLeakAEAD_ctxt_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hF : rustRuntime.prFail e = 1 / 2 := by
    rw [probFailure_rustRuntime, halfFaultLeakAEAD_ctxt_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp [Except.toBool]
  exact ⟨hW, hL, hF, by rw [INT_CTXT_AdvantageM, hW]; norm_num⟩

private theorem halfFaultLeakAEAD_ctxtD_run :
    (INT_CTXT_D_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtDecForgeQueryA).run =
      (($ᵗ Bool : ProbComp Bool) >>= fun _ =>
        ($ᵗ Bool : ProbComp Bool) >>= fun c =>
          if c then pure (.ok true) else pure (.error (.panic .panic))) := by
  simp only [INT_CTXT_D_GameM, rustRuntime,
    ProbCompLift.ofMonadLift, MonadHom.ofLift_apply, ExceptT.run_bind, ExceptT.run_liftM,
    map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun k => ?_
  simp only [ctxtDecForgeQueryA, withUnifM, ctxtDecImplM, halfFaultLeakAEAD, halfPanic,
    simulateQ_bind, simulateQ_query, simulateQ_pure,
    OracleQuery.input_query, OracleQuery.cont_query, add_apply_inr, add_apply_inl,
    QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_bind, StateT.run_monadLift, monadLift_self,
    ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp, Function.comp_apply,
    bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun c => ?_
  cases c <;> rfl

/-- Half-failure AEAD INT-CTXT-D control: `(prWin, prLoss, prFail) = (1/2, 0, 1/2)`. -/
theorem halfFaultLeakAEAD_ctxtD_scores :
    let e := INT_CTXT_D_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtDecForgeQueryA
    prWin rustRuntime e = 1 / 2 ∧
    prLoss rustRuntime e = 0 ∧
    rustRuntime.prFail e = 1 / 2 ∧
    INT_CTXT_D_AdvantageM rustRuntime halfFaultLeakAEAD ctxtDecForgeQueryA = 1 / 2 := by
  dsimp only
  set e := INT_CTXT_D_GameM rustRuntime.toProbCompLift halfFaultLeakAEAD ctxtDecForgeQueryA
  have hW : prWin rustRuntime e = 1 / 2 := by
    rw [prWin, probOutput_rustRuntime, halfFaultLeakAEAD_ctxtD_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hL : prLoss rustRuntime e = 0 := by
    rw [prLoss, probOutput_rustRuntime, halfFaultLeakAEAD_ctxtD_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp
  have hF : rustRuntime.prFail e = 1 / 2 := by
    rw [probFailure_rustRuntime, halfFaultLeakAEAD_ctxtD_run,
      prEvent_bind_uniformBool_const, prEvent_bind_uniformBool]
    simp [Except.toBool]
  exact ⟨hW, hL, hF, by rw [INT_CTXT_D_AdvantageM, hW]; norm_num⟩

/-- One-bit one-time pad on `ProbComp` (total positive AEAD witness for a one-query adversary). -/
private def otpAEAD : AEAD.Scheme ProbComp Bool Bool Unit Bool where
  encrypt k _ m := pure (xor k m)
  decrypt k _ c := some (xor k c)

private def otpQueryA : IND_CPA_Adversary otpAEAD constLen where
  run := cpaQueryA (aead := otpAEAD).run

/-- Positive total AEAD witness: one-query OTP has `ZeroLostMass`, `IND_CPA_Advantage = 0 < 1/2`,
`IND_CPA_BoolBiasAdvantage = 0`, `IND_CPA_DistAdvantage = 0`, and exact flip symmetry. -/
theorem otpAEAD_scores :
    ZeroLostMass ProbCompRuntime.probComp (IND_CPA_Game otpAEAD otpQueryA) ∧
    IND_CPA_Advantage otpAEAD otpQueryA = 0 ∧
    IND_CPA_Advantage otpAEAD otpQueryA < 1 / 2 ∧
    IND_CPA_BoolBiasAdvantage otpAEAD otpQueryA = 0 ∧
    IND_CPA_DistAdvantage otpAEAD otpQueryA = 0 ∧
    IND_CPA_Advantage otpAEAD otpQueryA =
      max (IND_CPA_SignedAdvantage otpAEAD otpQueryA)
          (IND_CPA_SignedAdvantage otpAEAD otpQueryA.flip) := by
  have hwin : Pr{let y ← IND_CPA_Game otpAEAD otpQueryA}[y = true] = 1 / 2 := by
    have hg : IND_CPA_Game otpAEAD otpQueryA =
        (($ᵗ Bool : ProbComp Bool) >>= fun k =>
          ($ᵗ Bool : ProbComp Bool) >>= fun b =>
            pure ((xor k (if b then true else false)) == b)) := by
      unfold IND_CPA_Game
      refine bind_congr (m := ProbComp) fun k => bind_congr (m := ProbComp) fun b => rfl
    rw [hg, prEvent_bind_uniformBool]
    simp only [prEvent_bind_uniformBool, ↓reduceIte, Bool.false_eq_true, prEvent_pure]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div, ENNReal.toReal_add]
  have hA : IND_CPA_Advantage otpAEAD otpQueryA = 0 := by
    rw [IND_CPA_Advantage, hwin]; norm_num
  have hB : IND_CPA_BoolBiasAdvantage otpAEAD otpQueryA = 0 := by
    rw [IND_CPA_BoolBiasAdvantage_eq_two_mul_IND_CPA_Advantage, hA]; norm_num
  have hD : IND_CPA_DistAdvantage otpAEAD otpQueryA = 0 := by
    rw [IND_CPA_DistAdvantage_eq_two_mul_IND_CPA_Advantage, hA]; norm_num
  exact ⟨zeroLostMass_probComp _, hA, by rw [hA]; norm_num, hB, hD,
    IND_CPA_Advantage_eq_max_signed_flip otpAEAD otpQueryA⟩

/-! ## UAKE bit-flipping forgery asymmetry (`Pr[F] = 1/4`) -/

/-- Two-message `Bool`-key scheme where `U` speaks first, `T` speaks last, and both output
`false`. -/
private def flipScheme : UAKE.Scheme ProbComp Bool Unit Unit Bool where
  rounds := 2
  setup := pure ((), ())
  U := {
    State := Bool
    init := fun _ => pure (.speakFirst false false)
    step := fun _ _ => pure (.complete true)
    output := fun st => pure (if st then some (some false) else none)
  }
  T := {
    State := Bool
    init := fun _ => pure (.waitForMsg false)
    step := fun _ _ => pure (.acceptAndSend true true true)
    output := fun st => pure (if st then some (some false) else none)
  }

/-- Adversary that forges w.p. `1/4` (stepping `U` directly with no `T` session) and relays
honestly w.p. `3/4`, then outputs `!(kb.getD false)` in `post`. -/
private def forgeryFlipA : Adversary flipScheme where
  State := Unit
  challenge _ uOpen := do
    let c : Fin 4 ← query (spec := unifSpec + oracleSpec Bool Bool) (.inl 3)
    if c.val = 0 then
      let _ ← query (spec := unifSpec + oracleSpec Bool Bool) (.inr (.stepChallenge true))
      pure ()
    else
      let (sid, _) ← query (spec := unifSpec + oracleSpec Bool Bool) (.inr .openT)
      let r ← query (spec := unifSpec + oracleSpec Bool Bool)
        (.inr (.stepT sid (uOpen.getD false)))
      let _ ← query (spec := unifSpec + oracleSpec Bool Bool)
        (.inr (.stepChallenge (r.elim id fun _ => true)))
      pure ()
  post _ kb := pure (!(kb.getD false))

private theorem forgeryFlipA_cs :
    challengeSession ProbCompLift.id forgeryFlipA () () =
      (($[0..3] : ProbComp (Fin 4)) >>= fun c =>
        if c.val = 0 then
          pure (⟨some false, ⟨[(false, 0), (true, 1)]⟩, []⟩,
            ((), (⟨2, ⟨(true : flipScheme.U.State), ⟨[(false, 0), (true, 1)]⟩⟩,
              true, []⟩ : Env flipScheme), ()))
        else
          pure (⟨some false, ⟨[(false, 0), (true, 3)]⟩, [⟨[(false, 1), (true, 2)]⟩]⟩,
            ((), (⟨4, ⟨(true : flipScheme.U.State), ⟨[(false, 0), (true, 3)]⟩⟩, true,
              [⟨(true : flipScheme.T.State), ⟨[(false, 1), (true, 2)]⟩,
                some (some false), false⟩]⟩ : Env flipScheme), ()))) := by
  have hsim :
      (simulateQ (oracleImpl ProbCompLift.id flipScheme ())
        (forgeryFlipA.challenge () (some false))).run
        (⟨1, ⟨(false : flipScheme.U.State), ⟨[(false, 0)]⟩⟩, false, []⟩ : Env flipScheme) =
      (($[0..3] : ProbComp (Fin 4)) >>= fun c =>
        if c.val = 0 then
          pure ((), (⟨2, ⟨(true : flipScheme.U.State), ⟨[(false, 0), (true, 1)]⟩⟩,
            true, []⟩ : Env flipScheme))
        else
          pure ((), (⟨4, ⟨(true : flipScheme.U.State), ⟨[(false, 0), (true, 3)]⟩⟩, true,
            [⟨(true : flipScheme.T.State), ⟨[(false, 1), (true, 2)]⟩,
              some (some false), false⟩]⟩ : Env flipScheme))) := by
    change (($[0..3] : ProbComp (Fin 4)) >>= fun c =>
      (simulateQ (oracleImpl ProbCompLift.id flipScheme ())
        (if c.val = 0 then
          query (spec := unifSpec + oracleSpec Bool Bool) (.inr (.stepChallenge true)) >>=
            fun _ => pure ()
         else
          query (spec := unifSpec + oracleSpec Bool Bool) (.inr .openT) >>= fun p =>
          query (spec := unifSpec + oracleSpec Bool Bool) (.inr (.stepT p.1 false)) >>= fun r =>
          query (spec := unifSpec + oracleSpec Bool Bool)
            (.inr (.stepChallenge (r.elim id fun _ => true))) >>= fun _ => pure ())).run
        (⟨1, ⟨(false : flipScheme.U.State), ⟨[(false, 0)]⟩⟩, false, []⟩ : Env flipScheme)) = _
    refine bind_congr (m := ProbComp) fun c => ?_
    fin_cases c <;> rfl
  unfold challengeSession
  rw [show flipScheme.U.init () =
    pure (.speakFirst (false : flipScheme.U.State) false) from rfl, pure_bind]
  dsimp only [Party.InitResult.opening, Party.InitResult.state, recordOpt]
  change ((simulateQ (oracleImpl ProbCompLift.id flipScheme ())
      (forgeryFlipA.challenge () (some false))).run
      (⟨1, ⟨(false : flipScheme.U.State), ⟨[(false, 0)]⟩⟩, false, []⟩ : Env flipScheme) >>=
    fun p => flipScheme.U.output p.2.challenge.state >>= fun k0 =>
      pure ((⟨k0.join, p.2.challenge.transcript,
          p.2.tSessions.map (·.transcript)⟩ : ChallengeResult flipScheme),
        (p.1, p.2, ()))) = _
  rw [hsim]
  exact (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun c => by fin_cases c <;> rfl)

private theorem forgeryFlipA_exp :
    Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($[0..3] : ProbComp (Fin 4)) >>= fun c =>
          if c.val = 0 then pure true
          else ($ᵗ Bool : ProbComp Bool) >>= fun k1 =>
            pure ((!(if b then k1 else false)) == b)) := by
  unfold Exp
  rw [show flipScheme.setup = pure ((), ()) from rfl, pure_bind]
  dsimp only
  refine bind_congr (m := ProbComp) fun b => ?_
  change (challengeSession ProbCompLift.id forgeryFlipA () () >>= fun x =>
    if x.1.K0.isNone then finalize ProbCompLift.id forgeryFlipA x.2 x.1 b none
    else if !isPingPong x.1 then pure true
    else (some <$> ($ᵗ Bool : ProbComp Bool)) >>= fun K1 =>
      finalize ProbCompLift.id forgeryFlipA x.2 x.1 b K1) = _
  rw [forgeryFlipA_cs]
  refine (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun c => ?_)
  fin_cases c
  · rfl
  all_goals
    simp only [bind_map_left]
    cases b <;> rfl

private theorem forgeryFlipA_flip_exp :
    Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA.flip =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($[0..3] : ProbComp (Fin 4)) >>= fun c =>
          if c.val = 0 then pure true
          else ($ᵗ Bool : ProbComp Bool) >>= fun k1 =>
            pure ((if b then k1 else false) == b)) := by
  unfold Exp
  rw [show flipScheme.setup = pure ((), ()) from rfl, pure_bind]
  dsimp only
  refine bind_congr (m := ProbComp) fun b => ?_
  change (challengeSession ProbCompLift.id forgeryFlipA () () >>= fun x =>
    if x.1.K0.isNone then finalize ProbCompLift.id forgeryFlipA.flip x.2 x.1 b none
    else if !isPingPong x.1 then pure true
    else (some <$> ($ᵗ Bool : ProbComp Bool)) >>= fun K1 =>
      finalize ProbCompLift.id forgeryFlipA.flip x.2 x.1 b K1) = _
  rw [forgeryFlipA_cs]
  refine (bind_assoc _ _ _).trans (bind_congr (m := ProbComp) fun c => ?_)
  fin_cases c
  · rfl
  all_goals
    simp only [bind_map_left]
    cases b with
    | false => rfl
    | true =>
      change (($ᵗ Bool : ProbComp Bool) >>= fun k1 => pure ((!!k1) == true)) =
        (($ᵗ Bool : ProbComp Bool) >>= fun k1 => pure (k1 == true))
      refine bind_congr (m := ProbComp) fun k1 => ?_
      cases k1 <;> rfl

private theorem prEvent_uniformBool_map_eq_true (f : Bool → Bool) :
    Pr{let y ← (($ᵗ Bool : ProbComp Bool) >>= fun k => pure (f k))}[y = true] =
      ((if f true then 1 else 0) + (if f false then 1 else 0)) / 2 := by
  rw [prEvent_bind_uniformBool]
  simp

/-- Strict bit-flipping asymmetry witness for UAKE: with `Pr[forgery] = 1/4`,
`prWin(A) = 7/16`, `prWin(A.flip) = 13/16`, `signed(A) = -1/16`, `signed(A.flip) = 5/16`,
`signed(A) + signed(A.flip) = 1/4 = Pr[forgery]`, and
`advantage(A) = 1/16 < 5/16 = max (signed A) (signed A.flip)`. -/
theorem forgeryFlipUAKE_strict :
    prWin ProbCompRuntime.probComp
      (Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA) = 7 / 16 ∧
    prWin ProbCompRuntime.probComp
      (Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA.flip) = 13 / 16 ∧
    signedAdvantage ProbCompRuntime.probComp forgeryFlipA = -1 / 16 ∧
    signedAdvantage ProbCompRuntime.probComp forgeryFlipA.flip = 5 / 16 ∧
    signedAdvantage ProbCompRuntime.probComp forgeryFlipA +
      signedAdvantage ProbCompRuntime.probComp forgeryFlipA.flip = 1 / 4 ∧
    advantage ProbCompRuntime.probComp forgeryFlipA = 1 / 16 ∧
    advantage ProbCompRuntime.probComp forgeryFlipA <
      max (signedAdvantage ProbCompRuntime.probComp forgeryFlipA)
          (signedAdvantage ProbCompRuntime.probComp forgeryFlipA.flip) := by
  have hhalf : (1 + (0 + 1 : ℝ≥0∞) / 2 + (0 + 1) / 2 + (0 + 1) / 2) / 4 = 5 / 8 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [zero_add, ENNReal.toReal_div]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hhalf2 : (1 + (1 + 0 : ℝ≥0∞) / 2 + (1 + 0) / 2 + (1 + 0) / 2) / 4 = 5 / 8 := by
    simpa [add_comm] using hhalf
  have hqtr : (1 + (0 + 0 : ℝ≥0∞) / 2 + (0 + 0) / 2 + (0 + 0) / 2) / 4 = 1 / 4 := by
    simp
  have hone : (1 + (1 + 1 : ℝ≥0∞) / 2 + (1 + 1) / 2 + (1 + 1) / 2) / 4 = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hW : prWin ProbCompRuntime.probComp
      (Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA) = 7 / 16 := by
    rw [prWin, ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton,
      forgeryFlipA_exp, prEvent_bind_uniformBool, prEvent_bind_uniformFin4,
      prEvent_bind_uniformFin4]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, OfNat.ofNat_ne_zero, one_ne_zero,
      ↓reduceIte, Bool.false_eq_true, prEvent_uniformBool_map_eq_true, prEvent_pure]
    simp only [Bool.not_true, Bool.not_false, beq_self_eq_true, Bool.false_beq, Bool.true_beq,
      ↓reduceIte, Bool.false_eq_true]
    rw [hhalf, hqtr, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hWf : prWin ProbCompRuntime.probComp
      (Exp ProbCompRuntime.probComp.toProbCompLift forgeryFlipA.flip) = 13 / 16 := by
    rw [prWin, ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton,
      forgeryFlipA_flip_exp, prEvent_bind_uniformBool, prEvent_bind_uniformFin4,
      prEvent_bind_uniformFin4]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, OfNat.ofNat_ne_zero, one_ne_zero,
      ↓reduceIte, Bool.false_eq_true, prEvent_uniformBool_map_eq_true, prEvent_pure]
    simp only [Bool.not_true, beq_self_eq_true, Bool.false_beq, ↓reduceIte, Bool.false_eq_true]
    rw [hhalf2, hone, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hS : signedAdvantage ProbCompRuntime.probComp forgeryFlipA = -1 / 16 := by
    rw [signedAdvantage, hW]
    simp [ENNReal.toReal_div]
    norm_num
  have hSf : signedAdvantage ProbCompRuntime.probComp forgeryFlipA.flip = 5 / 16 := by
    rw [signedAdvantage, hWf]
    simp [ENNReal.toReal_div]
    norm_num
  have hA : advantage ProbCompRuntime.probComp forgeryFlipA = 1 / 16 := by
    change abs ((prWin ProbCompRuntime.probComp _).toReal - 1 / 2) = 1 / 16
    rw [hW]
    simp [ENNReal.toReal_div]
    norm_num
  refine ⟨hW, hWf, hS, hSf, by rw [hS, hSf]; norm_num, hA, ?_⟩
  rw [hA, hS, hSf]
  norm_num

end ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures

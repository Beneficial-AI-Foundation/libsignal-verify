/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.DistAdvantage
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.SessionPartnering
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.EvalDist.Monad.Bool

/-!
# Raw outcome scores, zero-lost-mass interface, and advantage normalizations for UAKE

This module provides a uniform scoring layer for Boolean experiments evaluated under an arbitrary
`ProbCompRuntime m`, together with the signed-to-absolute and factor-of-two relations for the UAKE
games `Exp`, `PartneredExp`, and `SessionExp`.

1. **Raw outcome scores and conservation.** Every Boolean experiment `e : m Bool` partitions unit
   probability mass into `prWin runtime e` (mass on `true`), `prLoss runtime e` (mass on `false`),
   and `runtime.prFail e` (missing mass from faults or divergence):
   `prWin + prLoss + runtime.prFail = 1`.
2. **Zero-lost-mass interface.** `ZeroLostMass runtime e` states `runtime.prFail e = 0`, which is
   equivalent to `MeasureTheory.IsProbabilityMeasure (runtime.evalDist e)` and to
   `prWin + prLoss = 1`. Without this condition, the guess-form distance `|prWin - 1/2|` and
   VCVio's `Measure.boolBias` can disagree by up to `runtime.prFail e`:
   `abs (boolBias - 2 * abs (prWin - 1/2)) ≤ (runtime.prFail e).toReal`.
   Under `ZeroLostMass`, the defect vanishes and `boolBias = 2 * abs (prWin - 1/2)`.
3. **Dodis-Fiore Def. 8 signed advantage.** `signedAdvantage`, `signedPartneredAdvantage`, and
   `signedSessionAdvantage` record the signed excess `Pr[win] - 1/2` of Dodis and Fiore (2017,
   Definition 8). The repository's absolute advantages upper-bound the signed forms unconditionally
   (`signed* ≤ *`). In the converse direction on `ProbComp`, flipping the adversary's final guess
   bit via `Adversary.flip` does not negate the outright-win forgery branch, so
   `signed(A) + signed(A.flip) = Pr[forgery] ≥ 0`, yielding the inequality
   `advantage A ≤ max (signed A) (signed A.flip)` (which can be strict when forgery occurs with
   positive probability).

Note on namespaces: this module imports only the local `AKE.UAKE` modules and generic measure
lemmas from `ToMathlib.MeasureTheory.Measure.Bool` and `VCVio.EvalDist.Monad.Bool`, avoiding the
upstream `VCVio.CryptoFoundations.AKE.UAKE` declarations that share the `AKE.UAKE` namespace.
Note on coherence: `ZeroLostMass` ensures total output mass only; interpreting lifted public
randomness as unbiased still requires `RuntimeCoherent`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace AKE.UAKE

/-! ## Raw outcome scores and zero-lost-mass interface -/

section RawScores

variable {m : Type → Type} [Monad m]

/-- Probability mass of the `true` outcome of a Boolean experiment under `runtime`. -/
noncomputable def prWin (runtime : ProbCompRuntime m) (e : m Bool) : ℝ≥0∞ :=
  runtime.evalDist e {true}

/-- Probability mass of the `false` outcome of a Boolean experiment under `runtime`. -/
noncomputable def prLoss (runtime : ProbCompRuntime m) (e : m Bool) : ℝ≥0∞ :=
  runtime.evalDist e {false}

/-- Three-way outcome score `(win, loss, fail)` of a Boolean experiment. -/
structure RawScore where
  /-- Probability mass of outcome `true`. -/
  win : ℝ≥0∞
  /-- Probability mass of outcome `false`. -/
  loss : ℝ≥0∞
  /-- Missing probability mass (faults or nontermination). -/
  fail : ℝ≥0∞

/-- The raw three-way outcome score of `e` under `runtime`. -/
noncomputable def rawScore (runtime : ProbCompRuntime m) (e : m Bool) : RawScore :=
  ⟨prWin runtime e, prLoss runtime e, runtime.prFail e⟩

/-- Conservation of probability mass in `ℝ≥0∞`: `prWin + prLoss + runtime.prFail = 1`. -/
theorem prWin_add_prLoss_add_prFail (runtime : ProbCompRuntime m) (e : m Bool) :
    prWin runtime e + prLoss runtime e + runtime.prFail e = 1 := by
  unfold prWin prLoss ProbCompRuntime.prFail SemanticsVia.prFail ProbCompRuntime.evalDist
  rw [Measure.apply_true_add_apply_false]
  exact add_tsub_cancel_of_le (runtime.toSemanticsVia.evalDist_apply_univ_le_one e)

/-- Conservation of probability mass in `ℝ`:
`(prWin).toReal + (prLoss).toReal + (runtime.prFail).toReal = 1`. -/
theorem prWin_toReal_add_prLoss_toReal_add_prFail_toReal
    (runtime : ProbCompRuntime m) (e : m Bool) :
    (prWin runtime e).toReal + (prLoss runtime e).toReal + (runtime.prFail e).toReal = 1 := by
  have hW : prWin runtime e ≠ ⊤ := measure_ne_top (runtime.evalDist e) {true}
  have hL : prLoss runtime e ≠ ⊤ := measure_ne_top (runtime.evalDist e) {false}
  have hF : runtime.prFail e ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (SemanticsVia.prFail_le_one _ _)
  have h := congrArg ENNReal.toReal (prWin_add_prLoss_add_prFail runtime e)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hW, hL⟩) hF,
    ENNReal.toReal_add hW hL, ENNReal.toReal_one] at h
  exact h

/-- A Boolean experiment loses no probability mass under `runtime` when its failure mass is `0`. -/
def ZeroLostMass (runtime : ProbCompRuntime m) (e : m Bool) : Prop :=
  runtime.prFail e = 0

/-- Every `ProbComp` Boolean experiment loses no mass under `ProbCompRuntime.probComp`. -/
theorem zeroLostMass_probComp (e : ProbComp Bool) :
    ZeroLostMass ProbCompRuntime.probComp e := by
  unfold ZeroLostMass ProbCompRuntime.prFail SemanticsVia.prFail
  change 1 - (ProbCompRuntime.probComp.evalDist e) Set.univ = 0
  rw [measure_univ, tsub_self]

/-- `ZeroLostMass` holds if and only if the observed output measure is a probability measure. -/
theorem zeroLostMass_iff_isProbabilityMeasure (runtime : ProbCompRuntime m) (e : m Bool) :
    ZeroLostMass runtime e ↔ MeasureTheory.IsProbabilityMeasure (runtime.evalDist e) := by
  unfold ZeroLostMass ProbCompRuntime.prFail SemanticsVia.prFail ProbCompRuntime.evalDist
  constructor
  · intro h
    refine ⟨le_antisymm (runtime.toSemanticsVia.evalDist_apply_univ_le_one e) ?_⟩
    exact tsub_eq_zero_iff_le.mp h
  · intro h
    rw [h.measure_univ, tsub_self]

/-- `ZeroLostMass` holds if and only if the `true` and `false` outcome masses sum to `1`. -/
theorem zeroLostMass_iff_prWin_add_prLoss (runtime : ProbCompRuntime m) (e : m Bool) :
    ZeroLostMass runtime e ↔ prWin runtime e + prLoss runtime e = 1 := by
  rw [zeroLostMass_iff_isProbabilityMeasure]
  unfold prWin prLoss
  rw [Measure.apply_true_add_apply_false]
  exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩

/-- Quantitative defect under lost mass: the discrepancy between VCVio's `Measure.boolBias` and
twice the guess-form distance `|prWin - 1/2|` is bounded by `(runtime.prFail e).toReal`. This
bound is tight on all-fault and half-failure experiments. -/
theorem abs_boolBias_sub_two_mul_absDiff_half_le_prFail
    (runtime : ProbCompRuntime m) (e : m Bool) :
    abs ((runtime.evalDist e).boolBias.toReal -
      2 * abs ((prWin runtime e).toReal - 1 / 2)) ≤ (runtime.prFail e).toReal := by
  have hsum := prWin_toReal_add_prLoss_toReal_add_prFail_toReal runtime e
  have hbias : (runtime.evalDist e).boolBias.toReal =
      abs ((prWin runtime e).toReal - (prLoss runtime e).toReal) :=
    Measure.toReal_boolBias (runtime.evalDist e)
  have hf : 0 ≤ (runtime.prFail e).toReal := ENNReal.toReal_nonneg
  have h1 : (prWin runtime e).toReal - (prLoss runtime e).toReal =
      (2 * (prWin runtime e).toReal - 1) + (runtime.prFail e).toReal := by
    linarith
  have h2 : 2 * abs ((prWin runtime e).toReal - 1 / 2) =
      abs (2 * (prWin runtime e).toReal - 1) := by
    rw [show 2 * (prWin runtime e).toReal - 1 = 2 * ((prWin runtime e).toReal - 1 / 2) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hbias, h1, h2]
  calc
    abs (abs ((2 * (prWin runtime e).toReal - 1) + (runtime.prFail e).toReal) -
        abs (2 * (prWin runtime e).toReal - 1))
      ≤ abs (((2 * (prWin runtime e).toReal - 1) + (runtime.prFail e).toReal) -
          (2 * (prWin runtime e).toReal - 1)) := abs_abs_sub_abs_le_abs_sub _ _
    _ = abs (runtime.prFail e).toReal := by ring_nf
    _ = (runtime.prFail e).toReal := abs_of_nonneg hf

/-- Under `ZeroLostMass`, VCVio's `Measure.boolBias` equals twice the guess-form distance from
one half. -/
theorem boolBias_toReal_eq_two_mul_absDiff_half
    (runtime : ProbCompRuntime m) (e : m Bool) (h0 : ZeroLostMass runtime e) :
    (runtime.evalDist e).boolBias.toReal = 2 * abs ((prWin runtime e).toReal - 1 / 2) := by
  have h := abs_boolBias_sub_two_mul_absDiff_half_le_prFail runtime e
  rw [h0, ENNReal.toReal_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end RawScores

/-! ## Signed advantages, Boolean-bias advantages, and bit-flipping adversary -/

section UAKEAdvantages

variable {m : Type → Type} {K UK TK W : Type}

/-- Dodis-Fiore Definition 8 signed advantage for `Exp`: `Pr[Exp = true] - 1/2`. -/
noncomputable def signedAdvantage [Monad m] [SampleableType K] [DecidableEq W]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (A : Adversary proto) : ℝ :=
  (prWin runtime (Exp runtime.toProbCompLift A)).toReal - 1 / 2

/-- Signed advantage for `PartneredExp`: `Pr[PartneredExp = true] - 1/2`. -/
noncomputable def signedPartneredAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : Partnering proto)
    (A : Adversary proto) : ℝ :=
  (prWin runtime (PartneredExp runtime.toProbCompLift π A)).toReal - 1 / 2

/-- Signed advantage for `SessionExp`: `Pr[SessionExp = true] - 1/2`. -/
noncomputable def signedSessionAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : SessionPartnering proto)
    (A : Adversary proto) : ℝ :=
  (prWin runtime (SessionExp runtime.toProbCompLift π A)).toReal - 1 / 2

/-- VCVio Boolean-bias advantage for `Exp`. -/
noncomputable def boolBiasAdvantage [Monad m] [SampleableType K] [DecidableEq W]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (A : Adversary proto) : ℝ :=
  (runtime.evalDist (Exp runtime.toProbCompLift A)).boolBias.toReal

/-- VCVio Boolean-bias advantage for `PartneredExp`. -/
noncomputable def partneredBoolBiasAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : Partnering proto)
    (A : Adversary proto) : ℝ :=
  (runtime.evalDist (PartneredExp runtime.toProbCompLift π A)).boolBias.toReal

/-- VCVio Boolean-bias advantage for `SessionExp`. -/
noncomputable def sessionBoolBiasAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : SessionPartnering proto)
    (A : Adversary proto) : ℝ :=
  (runtime.evalDist (SessionExp runtime.toProbCompLift π A)).boolBias.toReal

/-- The signed advantage of `Exp` is bounded above by the absolute guess-form `advantage`
unconditionally (for every runtime, with or without lost mass). -/
theorem signedAdvantage_le_advantage [Monad m] [SampleableType K] [DecidableEq W]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (A : Adversary proto) :
    signedAdvantage runtime A ≤ advantage runtime A :=
  le_abs_self _

/-- The signed advantage of `PartneredExp` is bounded above by `partneredAdvantage`
unconditionally. -/
theorem signedPartneredAdvantage_le_partneredAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : Partnering proto)
    (A : Adversary proto) :
    signedPartneredAdvantage runtime π A ≤ partneredAdvantage runtime π A :=
  le_abs_self _

/-- The signed advantage of `SessionExp` is bounded above by `sessionAdvantage`
unconditionally. -/
theorem signedSessionAdvantage_le_sessionAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : SessionPartnering proto)
    (A : Adversary proto) :
    signedSessionAdvantage runtime π A ≤ sessionAdvantage runtime π A :=
  le_abs_self _

/-- Flip the final guess bit returned by `A.post`, leaving `A.challenge` and every oracle query
unchanged. -/
def Adversary.flip {proto : Scheme m K UK TK W} (A : Adversary proto) : Adversary proto where
  State := A.State
  challenge := A.challenge
  post st k := (!·) <$> A.post st k

/-- `Adversary.flip` preserves every query budget `β`. -/
theorem Adversary.Within.flip {proto : Scheme m K UK TK W} {A : Adversary proto} {β : Budget}
    (hβ : A.Within β) : A.flip.Within β := by
  refine ⟨hβ.1, fun st k => ?_⟩
  have hp := hβ.2 st k
  exact ⟨(OracleComp.isQueryBoundP_map_iff _ _ _).2 hp.1,
    (OracleComp.isQueryBoundP_map_iff _ _ _).2 hp.2.1,
    (OracleComp.isQueryBoundP_map_iff _ _ _).2 hp.2.2.1,
    (OracleComp.isQueryBoundP_map_iff _ _ _).2 hp.2.2.2.1,
    (OracleComp.isQueryBoundP_map_iff _ _ _).2 hp.2.2.2.2⟩

/-- Factor-of-two conversion for `Exp` under `ZeroLostMass`. -/
theorem boolBiasAdvantage_eq_two_mul_advantage [Monad m] [SampleableType K] [DecidableEq W]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (A : Adversary proto)
    (h0 : ZeroLostMass runtime (Exp runtime.toProbCompLift A)) :
    boolBiasAdvantage runtime A = 2 * advantage runtime A :=
  boolBias_toReal_eq_two_mul_absDiff_half runtime (Exp runtime.toProbCompLift A) h0

/-- Factor-of-two conversion for `PartneredExp` under `ZeroLostMass`. -/
theorem partneredBoolBiasAdvantage_eq_two_mul_partneredAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : Partnering proto)
    (A : Adversary proto)
    (h0 : ZeroLostMass runtime (PartneredExp runtime.toProbCompLift π A)) :
    partneredBoolBiasAdvantage runtime π A = 2 * partneredAdvantage runtime π A :=
  boolBias_toReal_eq_two_mul_absDiff_half runtime (PartneredExp runtime.toProbCompLift π A) h0

/-- Factor-of-two conversion for `SessionExp` under `ZeroLostMass`. -/
theorem sessionBoolBiasAdvantage_eq_two_mul_sessionAdvantage [Monad m] [SampleableType K]
    {proto : Scheme m K UK TK W} (runtime : ProbCompRuntime m) (π : SessionPartnering proto)
    (A : Adversary proto)
    (h0 : ZeroLostMass runtime (SessionExp runtime.toProbCompLift π A)) :
    sessionBoolBiasAdvantage runtime π A = 2 * sessionAdvantage runtime π A :=
  boolBias_toReal_eq_two_mul_absDiff_half runtime (SessionExp runtime.toProbCompLift π A) h0

/-- Under `ProbCompRuntime.probComp`, the real-versus-random advantage `distAdvantage` equals
`boolBiasAdvantage`. -/
theorem distAdvantage_eq_boolBiasAdvantage [SampleableType K] [DecidableEq W]
    {proto : Scheme ProbComp K UK TK W} (A : Adversary proto) :
    distAdvantage ProbCompRuntime.probComp A = boolBiasAdvantage ProbCompRuntime.probComp A := by
  rw [boolBiasAdvantage_eq_two_mul_advantage ProbCompRuntime.probComp A (zeroLostMass_probComp _),
    advantage_eq_distAdvantage_div_two]
  ring

/-! ### Bit-flipping converse on `ProbComp` -/

/-- For `SessionExp` on `ProbComp`, flipping `A.post` yields `signed(A) + signed(A.flip) = Pr[F]`,
where `F` is the outright-win forgery branch, so `sessionAdvantage` is bounded above by the maximum
of the signed advantages of `A` and `A.flip`. The inequality can be strict when `Pr[F] > 0`.
This result is specific to `ProbComp` and does not generalize to subprobability runtimes. -/
theorem sessionAdvantage_le_max_signed_flip [SampleableType K]
    {proto : Scheme ProbComp K UK TK W} (π : SessionPartnering proto) (A : Adversary proto) :
    sessionAdvantage ProbCompRuntime.probComp π A ≤
      max (signedSessionAdvantage ProbCompRuntime.probComp π A)
          (signedSessionAdvantage ProbCompRuntime.probComp π A.flip) := by
  sorry

/-- Bit-flipping converse for `Exp` on `ProbComp`. Follows from
`sessionAdvantage_le_max_signed_flip` via `SessionExp_transcript`. -/
theorem advantage_le_max_signed_flip [SampleableType K] [DecidableEq W]
    {proto : Scheme ProbComp K UK TK W} (A : Adversary proto) :
    advantage ProbCompRuntime.probComp A ≤
      max (signedAdvantage ProbCompRuntime.probComp A)
          (signedAdvantage ProbCompRuntime.probComp A.flip) := by
  have h1 : advantage ProbCompRuntime.probComp A =
      sessionAdvantage ProbCompRuntime.probComp (transcriptPartnering proto) A :=
    (sessionAdvantage_transcript ProbCompRuntime.probComp A).symm
  have h2 : signedAdvantage ProbCompRuntime.probComp A =
      signedSessionAdvantage ProbCompRuntime.probComp (transcriptPartnering proto) A := by
    unfold signedAdvantage signedSessionAdvantage prWin
    rw [SessionExp_transcript]
  have h3 : signedAdvantage ProbCompRuntime.probComp A.flip =
      signedSessionAdvantage ProbCompRuntime.probComp (transcriptPartnering proto) A.flip := by
    unfold signedAdvantage signedSessionAdvantage prWin
    rw [SessionExp_transcript]
  rw [h1, h2, h3]
  exact sessionAdvantage_le_max_signed_flip (transcriptPartnering proto) A

/-- Bit-flipping converse for `PartneredExp` on `ProbComp`. Follows from
`sessionAdvantage_le_max_signed_flip` via `SessionExp_toSession`. -/
theorem partneredAdvantage_le_max_signed_flip [SampleableType K]
    {proto : Scheme ProbComp K UK TK W} (π : Partnering proto) (A : Adversary proto) :
    partneredAdvantage ProbCompRuntime.probComp π A ≤
      max (signedPartneredAdvantage ProbCompRuntime.probComp π A)
          (signedPartneredAdvantage ProbCompRuntime.probComp π A.flip) := by
  have h1 : partneredAdvantage ProbCompRuntime.probComp π A =
      sessionAdvantage ProbCompRuntime.probComp π.toSession A :=
    (sessionAdvantage_toSession ProbCompRuntime.probComp π A).symm
  have h2 : signedPartneredAdvantage ProbCompRuntime.probComp π A =
      signedSessionAdvantage ProbCompRuntime.probComp π.toSession A := by
    unfold signedPartneredAdvantage signedSessionAdvantage prWin
    rw [SessionExp_toSession]
  have h3 : signedPartneredAdvantage ProbCompRuntime.probComp π A.flip =
      signedSessionAdvantage ProbCompRuntime.probComp π.toSession A.flip := by
    unfold signedPartneredAdvantage signedSessionAdvantage prWin
    rw [SessionExp_toSession]
  rw [h1, h2, h3]
  exact sessionAdvantage_le_max_signed_flip π.toSession A

end UAKEAdvantages

end AKE.UAKE

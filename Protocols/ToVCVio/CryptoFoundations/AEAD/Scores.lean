/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.CryptoFoundations.AEAD
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Scores
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.EvalDist.Monad.Bool

/-!
# AEAD advantage normalizations and monadic games over `ProbCompRuntime`

This module leaves `Protocols/ToVCVio/CryptoFoundations/AEAD.lean` unchanged and adds:

1. **Factor-of-two and bit-flipping identities for `IND_CPA_Game` on `ProbComp`:**
   - `IND_CPA_BoolBiasAdvantage = 2 * IND_CPA_Advantage`,
   - `IND_CPA_DistAdvantage = 2 * IND_CPA_Advantage` (comparing right `b = true` against left
     `b = false`),
   - `IND_CPA_Advantage = max (IND_CPA_SignedAdvantage A) (IND_CPA_SignedAdvantage A.flip)`
     (exact equality, since `IND_CPA_Game` is a pure distinguishing game with no outright-win
     forgery branch).
2. **Monadic games over `ProbCompRuntime m`:**
   - `IND_CPA_GameM`, `INT_CTXT_GameM`, and `INT_CTXT_D_GameM` lift uniform queries via
     `ProbCompLift m` and execute `aead.encrypt` in `m`, exposing raw outcome scores
     `(prWin, prLoss, runtime.prFail)` and `ZeroLostMass` for runtimes that can fault.
   - `IND_CPA_BoolBiasAdvantageM_eq_two_mul` converts Boolean bias to twice the guess-form
     advantage under `ZeroLostMass`.
   - `IND_CPA_GameM_probComp`, `INT_CTXT_GameM_probComp`, and `INT_CTXT_D_GameM_probComp` (and
     their advantage counterparts) show that specializing to `ProbCompRuntime.probComp` recovers
     the frozen games of `AEAD.lean` literally.

Scope note: multi-query `IND-CPA` is a reference notion here. Production's deterministic message
encryption derives its IV from the message key and cannot satisfy multi-query `IND-CPA`; the
PQXDH protocol bounds use `INT_CTXT_D_Advantage`, which is a search probability with no factor-two
normalization.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace AEAD

/-! ## `ProbComp` IND-CPA normalizations and bit-flip symmetry -/

section ProbCompINDCPA

variable {Msg Key AD C : Type} [SampleableType Key]

/-- Signed advantage for `IND_CPA_Game`: `Pr[IND_CPA_Game = true] - 1/2`. -/
noncomputable def IND_CPA_SignedAdvantage {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) : ℝ :=
  (Pr{let b ← IND_CPA_Game aead A}[b = true]).toReal - 1 / 2

/-- VCVio Boolean-bias advantage for `IND_CPA_Game`. -/
noncomputable def IND_CPA_BoolBiasAdvantage {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) : ℝ :=
  (𝒟[IND_CPA_Game aead A]).boolBias.toReal

/-- Left-or-right distinguishing game for fixed bit `b`: `b = true` encrypts the right message
`q.m₁` and `b = false` encrypts the left message `q.m₀`, returning the adversary's guess bit. -/
def IND_CPA_LR_Game {msgLen : Msg → ℕ} (aead : Scheme ProbComp Msg Key AD C)
    (A : IND_CPA_Adversary aead msgLen) (b : Bool) : ProbComp Bool := do
  let k ← $ᵗ Key
  simulateQ (cpaImpl aead msgLen k b) A.run

/-- Real-versus-random (right-versus-left) distinguishing advantage for `IND_CPA_LR_Game`. -/
noncomputable def IND_CPA_DistAdvantage {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) : ℝ :=
  abs ((Pr{let y ← IND_CPA_LR_Game aead A true}[y = true]).toReal -
    (Pr{let y ← IND_CPA_LR_Game aead A false}[y = true]).toReal)

/-- Flip the final guess bit of an `IND_CPA_Adversary`. -/
def IND_CPA_Adversary.flip {msgLen : Msg → ℕ} {aead : Scheme ProbComp Msg Key AD C}
    (A : IND_CPA_Adversary aead msgLen) : IND_CPA_Adversary aead msgLen :=
  ⟨(!·) <$> A.run⟩

/-- On `ProbComp`, `IND_CPA_BoolBiasAdvantage` is twice `IND_CPA_Advantage`. -/
theorem IND_CPA_BoolBiasAdvantage_eq_two_mul_IND_CPA_Advantage {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_BoolBiasAdvantage aead A = 2 * IND_CPA_Advantage aead A := by
  unfold IND_CPA_BoolBiasAdvantage IND_CPA_Advantage
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure,
    ENNReal.toReal_mul, ENNReal.absDiff_toReal (measure_ne_top _ _) (by simp)]
  simp [prEvent_eq_evalDist_singleton, one_div, ENNReal.toReal_inv]

/-- `IND_CPA_Game` has the same output distribution as sampling the fair challenge bit first and
comparing it with the guess of `IND_CPA_LR_Game`. -/
private theorem evalDist_IND_CPA_Game_eq_branch {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    𝒟[IND_CPA_Game aead A] =
      𝒟[(do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let z ← if b then IND_CPA_LR_Game aead A true else IND_CPA_LR_Game aead A false
        pure (b == z) : ProbComp Bool)] := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  have hswap : Pr{let y ← IND_CPA_Game aead A}[y = x] =
      Pr{let y ← (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let k ← ($ᵗ Key : ProbComp Key)
        let b' ← simulateQ (cpaImpl aead msgLen k b) A.run
        pure (b' == b) : ProbComp Bool)}[y = x] := by
    rw [IND_CPA_Game]
    exact (OracleComp.EvalDistEq.bind_bind_swap _ _ _) (fun y => y = x)
  rw [hswap]
  refine prEvent_bind_congr _ _ _ _ _ fun b => ?_
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, IND_CPA_LR_Game, bind_assoc, Bool.beq_comm]

/-- On `ProbComp`, `IND_CPA_DistAdvantage` equals twice `IND_CPA_Advantage`. -/
theorem IND_CPA_DistAdvantage_eq_two_mul_IND_CPA_Advantage {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_DistAdvantage aead A = 2 * IND_CPA_Advantage aead A := by
  rw [← IND_CPA_BoolBiasAdvantage_eq_two_mul_IND_CPA_Advantage]
  unfold IND_CPA_BoolBiasAdvantage IND_CPA_DistAdvantage
  have hcoin := evalDist_boolBias_bind_coin ($ᵗ Bool : ProbComp Bool)
    (IND_CPA_LR_Game aead A true) (IND_CPA_LR_Game aead A false)
    (by simp) (by simp)
  rw [evalDist_IND_CPA_Game_eq_branch, hcoin, Measure.toReal_boolDist]
  simp [prEvent_eq_evalDist_singleton]

/-- Flipping the guess bit negates the Boolean outcome of `IND_CPA_Game`. -/
private theorem IND_CPA_Game_flip {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_Game aead A.flip = (!·) <$> IND_CPA_Game aead A := by
  unfold IND_CPA_Game IND_CPA_Adversary.flip
  simp only [map_bind, simulateQ_map, bind_map_left]
  refine bind_congr fun k => bind_congr fun b => bind_congr fun b' => ?_
  cases b <;> cases b' <;> rfl

/-- Exact bit-flip symmetry for `IND_CPA_Game`: flipping the adversary's guess bit negates its
signed advantage, so `IND_CPA_Advantage` equals the maximum of `signed A` and `signed A.flip`. -/
theorem IND_CPA_Advantage_eq_max_signed_flip {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_Advantage aead A =
      max (IND_CPA_SignedAdvantage aead A) (IND_CPA_SignedAdvantage aead A.flip) := by
  have hcomp : Pr{let y ← IND_CPA_Game aead A.flip}[y = true] =
      Pr{let y ← IND_CPA_Game aead A}[y = false] := by
    rw [IND_CPA_Game_flip, prEvent_map]
    simp only [Bool.not_eq_true']
  have htot : Pr{let y ← IND_CPA_Game aead A}[y = true] +
      Pr{let y ← IND_CPA_Game aead A}[y = false] = 1 := by
    rw [prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton]
    exact Measure.apply_true_add_apply_false_eq_one _
  have hreal : (Pr{let y ← IND_CPA_Game aead A}[y = true]).toReal +
      (Pr{let y ← IND_CPA_Game aead A.flip}[y = true]).toReal = 1 := by
    rw [hcomp]
    have h := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _), ENNReal.toReal_one] at h
    exact h
  have hneg : IND_CPA_SignedAdvantage aead A.flip = -IND_CPA_SignedAdvantage aead A := by
    unfold IND_CPA_SignedAdvantage
    linarith
  unfold IND_CPA_Advantage IND_CPA_SignedAdvantage at *
  rw [hneg]
  exact abs_eq_max_neg

end ProbCompINDCPA

/-! ## Monadic AEAD games over `ProbCompRuntime m` -/

section MonadicAEAD

variable {m : Type → Type} [Monad m] {Msg Key AD C : Type}

/-- Lift `unifSpec` queries via `ProbCompLift m` alongside a stateful oracle handler in `m`. -/
def withUnifM {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (lift : ProbCompLift m) (impl : QueryImpl spec (StateT σ m)) :
    QueryImpl (unifSpec + spec) (StateT σ m) :=
  (fun q => liftM (lift.liftProbComp
    ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q))) + impl

/-- Adversary in the monadic multi-query equal-length IND-CPA game. -/
structure IND_CPA_AdversaryM (_aead : Scheme m Msg Key AD C) (msgLen : Msg → ℕ) where
  /-- The adversary's computation returning a guess bit. -/
  run : OracleComp (unifSpec + (EqualLengthChallenge AD Msg msgLen →ₒ C)) Bool

/-- Monadic IND-CPA challenge oracle handler for key `k` and challenge bit `b`. -/
def cpaImplM (lift : ProbCompLift m) (aead : Scheme m Msg Key AD C) (msgLen : Msg → ℕ)
    (k : Key) (b : Bool) :
    QueryImpl (unifSpec + (EqualLengthChallenge AD Msg msgLen →ₒ C)) m :=
  (fun q => lift.liftProbComp ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q)) +
    fun q : EqualLengthChallenge AD Msg msgLen =>
      aead.encrypt k q.ad (if b then q.m₁ else q.m₀)

/-- Monadic equal-length IND-CPA game over an ambient monad `m` with `ProbCompLift m`. -/
def IND_CPA_GameM [SampleableType Key] {msgLen : Msg → ℕ} (lift : ProbCompLift m)
    (aead : Scheme m Msg Key AD C) (A : IND_CPA_AdversaryM aead msgLen) : m Bool := do
  let k ← lift.liftProbComp ($ᵗ Key)
  let b ← lift.liftProbComp ($ᵗ Bool)
  let b' ← simulateQ (cpaImplM lift aead msgLen k b) A.run
  pure (b' == b)

/-- Signed advantage for `IND_CPA_GameM` under `runtime`. -/
noncomputable def IND_CPA_SignedAdvantageM [SampleableType Key] {msgLen : Msg → ℕ}
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : IND_CPA_AdversaryM aead msgLen) : ℝ :=
  (AKE.UAKE.prWin runtime (IND_CPA_GameM runtime.toProbCompLift aead A)).toReal - 1 / 2

/-- Absolute guess-form advantage for `IND_CPA_GameM` under `runtime`. -/
noncomputable def IND_CPA_AdvantageM [SampleableType Key] {msgLen : Msg → ℕ}
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : IND_CPA_AdversaryM aead msgLen) : ℝ :=
  abs ((AKE.UAKE.prWin runtime (IND_CPA_GameM runtime.toProbCompLift aead A)).toReal - 1 / 2)

/-- VCVio Boolean-bias advantage for `IND_CPA_GameM` under `runtime`. -/
noncomputable def IND_CPA_BoolBiasAdvantageM [SampleableType Key] {msgLen : Msg → ℕ}
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : IND_CPA_AdversaryM aead msgLen) : ℝ :=
  (runtime.evalDist (IND_CPA_GameM runtime.toProbCompLift aead A)).boolBias.toReal

/-- Under `ZeroLostMass`, the monadic IND-CPA Boolean-bias advantage is twice the guess-form
advantage. -/
theorem IND_CPA_BoolBiasAdvantageM_eq_two_mul [SampleableType Key] {msgLen : Msg → ℕ}
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : IND_CPA_AdversaryM aead msgLen)
    (h0 : AKE.UAKE.ZeroLostMass runtime (IND_CPA_GameM runtime.toProbCompLift aead A)) :
    IND_CPA_BoolBiasAdvantageM runtime aead A = 2 * IND_CPA_AdvantageM runtime aead A :=
  AKE.UAKE.boolBias_toReal_eq_two_mul_absDiff_half runtime
    (IND_CPA_GameM runtime.toProbCompLift aead A) h0

/-- Monadic encryption oracle handler for the plain ciphertext-integrity game. -/
def ctxtImplM (aead : Scheme m Msg Key AD C) (k : Key) :
    QueryImpl ((AD × Msg) →ₒ C) (StateT (List (AD × C)) m) :=
  fun p => do
    let c ← (aead.encrypt k p.1 p.2 : m C)
    modify (fun log => log ++ [(p.1, c)])
    pure c

/-- Adversary in the monadic plain ciphertext-integrity game. -/
structure INT_CTXT_AdversaryM (_aead : Scheme m Msg Key AD C) where
  /-- The adversary's computation outputting a candidate forged `(ad, ciphertext)` pair. -/
  run : OracleComp (unifSpec + ((AD × Msg) →ₒ C)) (AD × C)

/-- Monadic plain ciphertext-integrity game over `m` with `ProbCompLift m`. -/
def INT_CTXT_GameM [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (lift : ProbCompLift m) (aead : Scheme m Msg Key AD C)
    (A : INT_CTXT_AdversaryM aead) : m Bool := do
  let k ← lift.liftProbComp ($ᵗ Key)
  let (forge, log) ← (simulateQ (withUnifM lift (ctxtImplM aead k)) A.run).run []
  pure ((aead.decrypt k forge.1 forge.2).isSome && decide (forge ∉ log))

/-- Forgery probability for `INT_CTXT_GameM` under `runtime`. This is a search probability (not a
distinguishing bias), so no factor of two applies. -/
noncomputable def INT_CTXT_AdvantageM [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : INT_CTXT_AdversaryM aead) : ℝ :=
  (AKE.UAKE.prWin runtime (INT_CTXT_GameM runtime.toProbCompLift aead A)).toReal

/-- Monadic encryption and decryption oracle handler for the decryption ciphertext-integrity
game. -/
def ctxtDecImplM [DecidableEq AD] [DecidableEq C] (aead : Scheme m Msg Key AD C) (k : Key) :
    QueryImpl (((AD × Msg) →ₒ C) + ((AD × C) →ₒ Option Msg))
      (StateT (List (AD × C) × Bool) m) :=
  (show QueryImpl ((AD × Msg) →ₒ C) (StateT (List (AD × C) × Bool) m) from
    fun p => do
      let c ← (aead.encrypt k p.1 p.2 : m C)
      modify (fun s => (s.1 ++ [(p.1, c)], s.2))
      pure c) +
  (show QueryImpl ((AD × C) →ₒ Option Msg) (StateT (List (AD × C) × Bool) m) from
    fun p => do
      modify (fun s => (s.1, s.2 || ((aead.decrypt k p.1 p.2).isSome && decide (p ∉ s.1))))
      pure (aead.decrypt k p.1 p.2))

/-- Adversary in the monadic ciphertext-integrity game with a decryption oracle. -/
structure INT_CTXT_D_AdversaryM (_aead : Scheme m Msg Key AD C) where
  /-- The adversary's computation making encryption and decryption oracle queries. -/
  run : OracleComp (unifSpec + (((AD × Msg) →ₒ C) + ((AD × C) →ₒ Option Msg))) Unit

/-- Monadic ciphertext-integrity game with a decryption oracle over `m` with `ProbCompLift m`. -/
def INT_CTXT_D_GameM [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (lift : ProbCompLift m) (aead : Scheme m Msg Key AD C)
    (A : INT_CTXT_D_AdversaryM aead) : m Bool := do
  let k ← lift.liftProbComp ($ᵗ Key)
  let (_, _, won) ← (simulateQ (withUnifM lift (ctxtDecImplM aead k)) A.run).run ([], false)
  pure won

/-- Forgery probability for `INT_CTXT_D_GameM` under `runtime`. This is a search probability, so
no factor of two applies. -/
noncomputable def INT_CTXT_D_AdvantageM [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (runtime : ProbCompRuntime m) (aead : Scheme m Msg Key AD C)
    (A : INT_CTXT_D_AdversaryM aead) : ℝ :=
  (AKE.UAKE.prWin runtime (INT_CTXT_D_GameM runtime.toProbCompLift aead A)).toReal

/-! ### Specialization to `ProbCompRuntime.probComp` -/

/-- Specializing `IND_CPA_GameM` to `ProbCompLift.id` yields `IND_CPA_Game` literally. -/
theorem IND_CPA_GameM_probComp [SampleableType Key] {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_GameM ProbCompLift.id aead ⟨A.run⟩ = IND_CPA_Game aead A := rfl

/-- Specializing `IND_CPA_AdvantageM` to `ProbCompRuntime.probComp` yields `IND_CPA_Advantage`. -/
theorem IND_CPA_AdvantageM_probComp [SampleableType Key] {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_AdvantageM ProbCompRuntime.probComp aead ⟨A.run⟩ = IND_CPA_Advantage aead A := by
  unfold IND_CPA_AdvantageM IND_CPA_Advantage AKE.UAKE.prWin
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  rfl

/-- Specializing `IND_CPA_BoolBiasAdvantageM` to `ProbCompRuntime.probComp` yields
`IND_CPA_BoolBiasAdvantage`. -/
theorem IND_CPA_BoolBiasAdvantageM_probComp [SampleableType Key] {msgLen : Msg → ℕ}
    (aead : Scheme ProbComp Msg Key AD C) (A : IND_CPA_Adversary aead msgLen) :
    IND_CPA_BoolBiasAdvantageM ProbCompRuntime.probComp aead ⟨A.run⟩ =
      IND_CPA_BoolBiasAdvantage aead A := rfl

/-- Specializing `INT_CTXT_GameM` to `ProbCompLift.id` yields `INT_CTXT_Game` literally. -/
theorem INT_CTXT_GameM_probComp [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (aead : Scheme ProbComp Msg Key AD C) (A : INT_CTXT_Adversary aead) :
    INT_CTXT_GameM ProbCompLift.id aead ⟨A.run⟩ = INT_CTXT_Game aead A := rfl

/-- Specializing `INT_CTXT_AdvantageM` to `ProbCompRuntime.probComp` yields
`INT_CTXT_Advantage`. -/
theorem INT_CTXT_AdvantageM_probComp [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (aead : Scheme ProbComp Msg Key AD C) (A : INT_CTXT_Adversary aead) :
    INT_CTXT_AdvantageM ProbCompRuntime.probComp aead ⟨A.run⟩ = INT_CTXT_Advantage aead A := by
  unfold INT_CTXT_AdvantageM INT_CTXT_Advantage AKE.UAKE.prWin
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  rfl

/-- Specializing `INT_CTXT_D_GameM` to `ProbCompLift.id` yields `INT_CTXT_D_Game` literally. -/
theorem INT_CTXT_D_GameM_probComp [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (aead : Scheme ProbComp Msg Key AD C) (A : INT_CTXT_D_Adversary aead) :
    INT_CTXT_D_GameM ProbCompLift.id aead ⟨A.run⟩ = INT_CTXT_D_Game aead A := rfl

/-- Specializing `INT_CTXT_D_AdvantageM` to `ProbCompRuntime.probComp` yields
`INT_CTXT_D_Advantage`. -/
theorem INT_CTXT_D_AdvantageM_probComp [SampleableType Key] [DecidableEq AD] [DecidableEq C]
    (aead : Scheme ProbComp Msg Key AD C) (A : INT_CTXT_D_Adversary aead) :
    INT_CTXT_D_AdvantageM ProbCompRuntime.probComp aead ⟨A.run⟩ =
      INT_CTXT_D_Advantage (aead := aead) A := by
  unfold INT_CTXT_D_AdvantageM INT_CTXT_D_Advantage AKE.UAKE.prWin
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  rfl

end MonadicAEAD

end AEAD

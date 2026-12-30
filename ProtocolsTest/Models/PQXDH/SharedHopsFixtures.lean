/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDH.UAKE.SecurityLemmas.SharedHops

/-!
# Fixtures for the replaced legacy signature hop (`SharedHops.sigForgeProb_le_sig`)

Zero-`sorry`, zero-`sorryAx` fixtures checking:
1. `old_sigForgeProb_le_sig_from_new`: derives the exact earlier unbounded statement of
   `sigForgeProb_le_sig` in one line from the new reduction-form `sigForgeProb_le_sig`.
2. `toyLegacy_verifyDet` and `toyLegacy_rhs_lt_half`: instantiates `Parameters` with a
   deterministic verifier (`verify _ _ _ := pure false`) and proves the reduction-form RHS is
   `0 < 1/2`.
-/

open OracleSpec OracleComp AKE AKE.UAKE Protocols.Models.PQXDH

namespace ProtocolsTest.Models.PQXDH.SharedHopsFixtures

section Derivation

variable {F G SS PQPK PQSK CT S C Msg K IdC IdK : Type}
  [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
  [DecidableEq G] [DecidableEq PQPK] [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
  (P : Parameters F G SS PQPK PQSK CT S C Msg K IdC IdK) (msg : Msg) (hasOPK : Bool)

/-- Exact derivation of the earlier unbounded `sigForgeProb_le_sig` statement from the
reduction-form replacement `Protocols.Models.PQXDH.sigForgeProb_le_sig`. -/
theorem old_sigForgeProb_le_sig_from_new [Inhabited F]
    (A : UAKE.Adversary (uakeInitiator P msg hasOPK)) (εsig : ℝ)
    (hverifyDet : ∀ (pk : G) (m : G ⊕ PQPK) (σ : S), ∃ b, P.sig.verify pk m σ = pure b)
    (hsig : ∀ B : P.sig.JointAdversary (DH : F → G → G), B.advantage.toReal ≤ εsig) :
    sigForgeProb P msg hasOPK A ≤ εsig :=
  (sigForgeProb_le_sig P msg hasOPK A hverifyDet).trans (hsig _)

end Derivation

section ToyInstance

private local instance : Field (ZMod 2) where
  inv x := x
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

/-- `SampleableType` instance on `ZMod 2` via `Fin 2`. -/
private instance : SampleableType (ZMod 2) :=
  SampleableType.ofEquiv (ZMod.finEquiv 2).toEquiv.symm

/-- Deterministic-verifier toy instance of `Protocols.Models.PQXDH.Parameters`. -/
private noncomputable def toyLegacyParams :
    Parameters (ZMod 2) (ZMod 2) Unit Unit Unit Unit Unit Unit Unit Bool Unit Unit where
  gen := 1
  pqkem := {
    keygen := pure ((), ())
    encaps := fun _ => pure ((), ())
    decaps := fun _ _ => pure (some ())
  }
  sign := fun _ _ _ => pure ()
  verify := fun _ _ _ => pure false
  aead := {
    encrypt := fun _ _ _ => pure ()
    decrypt := fun _ _ _ => some ()
  }
  kdf := fun _ => (false, false, false)
  idEC := fun _ => ()
  idKEM := fun _ => ()

/-- Idle adversary for `toyLegacyParams`. -/
private def toyLegacyIdleA :
    UAKE.Adversary (uakeInitiator toyLegacyParams () false) where
  State := Unit
  challenge _ _ := pure ()
  post _ _ := pure false

/-- `toyLegacyParams.sig.verify` is deterministic. -/
theorem toyLegacy_verifyDet :
    ∀ (pk : ZMod 2) (m : ZMod 2 ⊕ Unit) (σ : Unit),
      ∃ b, toyLegacyParams.sig.verify pk m σ = pure b :=
  fun _ _ _ => ⟨false, rfl⟩

/-- At `toyLegacyParams`, the reduction-form RHS of `sigForgeProb_le_sig` is `0 < 1/2`. -/
theorem toyLegacy_rhs_lt_half :
    (SigReduction.sigAdversary toyLegacyParams () false toyLegacyIdleA).advantage.toReal = 0 ∧
    (SigReduction.sigAdversary toyLegacyParams () false toyLegacyIdleA).advantage.toReal <
      1 / 2 := by
  have hzero :
      (SigReduction.sigAdversary toyLegacyParams () false toyLegacyIdleA).advantage = 0 := by
    rw [SignatureAlg.JointAdversary.advantage, prEvent_eq_zero_iff]
    intro b hb
    simp only [SignatureAlg.jointUnforgeableExp, Parameters.sig, toyLegacyParams,
      mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨_, _, ⟨⟨m, σ⟩, signed⟩, _, ok, hok, rfl⟩ := hb
    subst hok
    simp
  rw [hzero, ENNReal.toReal_zero]
  exact ⟨rfl, by norm_num⟩

end ToyInstance

end ProtocolsTest.Models.PQXDH.SharedHopsFixtures

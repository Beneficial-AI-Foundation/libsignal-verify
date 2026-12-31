/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Security
import Protocols.PQXDH.FG.Security

/-!
# Faithfulness checks for the restated Fiedler–Günther headlines

The eight FG headlines (four on the abstract model, four on the extracted code) are stated over a
setting record, an assumption or contract record, and named bound terms. This file checks that
each of them says exactly what its earlier statement over explicit binders said. For each
headline `<name>`:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show that the adversary type, the assumption and contract aliases, and each
  named bound term of the setting assembled from the earlier binders unfold to the earlier
  expressions; `<name>_rhs_unfold` does the same for the whole right-hand side. All model-side
  unfoldings hold by `rfl`. On the code side, the Diffie–Hellman terms multiply by
  `x25519PointBound = 1 / 2 ^ 250` where the earlier statements divide by `2 ^ 250`, so those
  unfoldings and the code-side conversions rewrite with `x25519PointBound` and `mul_one_div`.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use no `sorryAx`, and
  `<name>_legacyForm` has exactly the axioms of `<name>`, whose own guards live in `FGAxioms.lean`.
  The model-side conversions use only `propext`, `Classical.choice`, and `Quot.sound`; the
  code-side ones also list the opaque extraction declarations that the types in their statements
  mention (see the note before them).
-/

/-! ## Abstract model -/

namespace Protocols.Models.PQXDHGen.FG.Faithfulness

open OracleSpec OracleComp ENNReal

section Unfold

variable {t : Types} {DHNorm κ : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p : ℕ} (n_ss : ℕ) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop) (enc : κ → t.Bytes)

/-- The `FGSetting` assembled from the earlier explicit binders of the model headlines. -/
abbrev legacySetting : FGSetting :=
  { t := t, DHNorm := DHNorm, KeySpace := κ, numParties := n_p, numEpochs := n_ss, ops := o,
    params := prm, dhNorm := dhNorm, validEC := valid, validPQ := shape, goodBytes := good,
    validCT := cipher, encodeSS := enc }

/-- The `KemKeygenFactor` assembled from the earlier binders `rDist`, `kgen`, and `hfac`. -/
abbrev legacyFactor {R : Type} (rDist : ProbComp R) (kgen : R → PQ t)
    (hfac : o.pqKeys = kgen <$> rDist) :
    KemKeygenFactor (legacySetting o n_ss prm dhNorm valid shape good cipher enc) :=
  { Rand := R, dist := rDist, keygen := kgen, factors := hfac }

theorem adversary_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).Adversary =
      FGAdversary t n_p n_ss := rfl

theorem kemAssumptions_unfold (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) :
    FGKemAssumptions (legacySetting o n_ss prm dhNorm valid shape good cipher enc) ε_ecpk ε_pk δ =
      FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ := rfl

theorem hybridAssumptions_unfold (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞) :
    FGHybridAssumptions (legacySetting o n_ss prm dhNorm valid shape good cipher enc)
        ε_ecpk ε_pk ε_dh δ =
      FGThm51Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk ε_dh δ := rfl

variable (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)

theorem kemAdvantage_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).kemAdvantage A =
      AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
        (fgModelScheme o prm dhNorm n_ss) A := rfl

theorem hybridAdvantage_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).hybridAdvantage A =
      AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
        (fgModelScheme o prm dhNorm n_ss) A := rfl

theorem numDHKeys_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).numDHKeys β =
      fgNumDH n_p n_ss β := rfl

theorem numKemKeys_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).numKemKeys β =
      fgNumKEM n_p n_ss β := rfl

theorem sharedSecretHitBound_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).sharedSecretHitBound β =
      (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ) := rfl

theorem dhAgreeHitBound_unfold (ε_dh : ℝ) :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).dhAgreeHitBound β ε_dh =
      (β.respDelivers + β.initSends : ℝ) * ε_dh := rfl

theorem advKemBind_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advKemBind A β =
      genLeakBindAdvantage o (max 2 (fgNumKEM n_p n_ss β)) (fgBindRed52 o prm dhNorm A β) := rfl

theorem advKemBind_hybrid_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advKemBind_hybrid A β =
      genLeakBindAdvantage o (max 2 (fgNumKEM n_p n_ss β)) (fgBindRed51 o prm dhNorm A β) := rfl

theorem advIndCCA_semiStatic_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advIndCCA_semiStatic A β =
      UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β) := rfl

theorem advPRF_semiStatic_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advPRF_semiStatic A β =
      UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β) := rfl

theorem advIndCCA_ephemeral_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advIndCCA_ephemeral A β =
      UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β) := rfl

theorem advPRF_ephemeral_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advPRF_ephemeral A β =
      UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β) := rfl

theorem advSig_ltSemiStatic_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSig_ltSemiStatic A β =
      (fgSigRed_LTSS o prm dhNorm A β).advantage.toReal := rfl

theorem advODH2_ltSemiStatic_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advODH2_ltSemiStatic A β =
      genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) := rfl

theorem advSlotODH_ephLT_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSlotODH_ephLT A β =
      genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) := rfl

theorem advSig_ephSemiStaticFull_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSig_ephSemiStaticFull A β =
      (fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal := rfl

theorem advODH_ephSemiStaticFull_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advODH_ephSemiStaticFull A β =
      UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) := rfl

theorem advSig_ephSemiStaticReduced_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSig_ephSemiStaticReduced A β =
      (fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal := rfl

theorem advODH_ephSemiStaticReduced_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advODH_ephSemiStaticReduced A β =
      UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) := rfl

theorem advIndCCA_semiStaticReduced_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advIndCCA_semiStaticReduced A β =
      UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β) := rfl

theorem advPRF_semiStaticReduced_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advPRF_semiStaticReduced A β =
      UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β) := rfl

theorem advSlotODH_ephPeer_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSlotODH_ephPeer A β =
      genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) := rfl

theorem advIndCCA_ephPeer_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advIndCCA_ephPeer A β =
      UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β) := rfl

theorem advPRF_ephPeer_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advPRF_ephPeer A β =
      UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β) := rfl

theorem advSig_ephSigned_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advSig_ephSigned A β =
      (fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal := rfl

theorem advIndCCA_ephSigned_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advIndCCA_ephSigned A β =
      UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β) := rfl

theorem advPRF_ephSigned_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advPRF_ephSigned A β =
      UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β) := rfl

theorem advKemBindLeakPlusR_unfold {R : Type} (rDist : ProbComp R) (kgen : R → PQ t)
    (hfac : o.pqKeys = kgen <$> rDist) :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advKemBindLeakPlusR (legacyFactor
        o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac) A β =
      KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
        (max 2 (fgNumKEM n_p n_ss β))
        (KEMBinding.leakPlusROfLeak (max 2 (fgNumKEM n_p n_ss β))
          (fgBindRed52 o prm dhNorm A β)) := rfl

theorem advKemBindLeakPlusR_hybrid_unfold {R : Type} (rDist : ProbComp R) (kgen : R → PQ t)
    (hfac : o.pqKeys = kgen <$> rDist) :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advKemBindLeakPlusR_hybrid
        (legacyFactor o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac) A β =
      KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
        (max 2 (fgNumKEM n_p n_ss β))
        (KEMBinding.leakPlusROfLeak (max 2 (fgNumKEM n_p n_ss β))
          (fgBindRed51 o prm dhNorm A β)) := rfl

/-- The right-hand side of `pqxdh_fg_secure_kem` on the assembled setting is the earlier right-hand
side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_rhs_unfold (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o n_ss prm dhNorm valid shape good cipher enc);
    ((S.numDHKeys β : ℝ) ^ 2 * ε_ecpk + (S.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * S.numKemKeys β : ℝ) * δ.toReal + S.advKemBind A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β)) =
    (let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ);
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit)) := rfl

/-- The right-hand side of `pqxdh_fg_secure_classic` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_classic_rhs_unfold (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o n_ss prm dhNorm valid shape good cipher enc);
    ((S.numDHKeys β : ℝ) ^ 2 * ε_ecpk + (S.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * S.numKemKeys β : ℝ) * δ.toReal + S.advKemBind_hybrid A β
      + (S.numParties : ℝ) * (S.advSig_ltSemiStatic A β
          + (S.numParties * S.numEpochs * β.initSends : ℝ) *
              (S.advODH2_ltSemiStatic A β + S.dhAgreeHitBound β ε_dh))
      + (S.numParties * β.initSends : ℝ) *
          (S.advSlotODH_ephLT A β + S.dhAgreeHitBound β ε_dh)
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticFull A β
          + (S.numEpochs * β.initSends : ℝ) *
              (S.advODH_ephSemiStaticFull A β + S.dhAgreeHitBound β ε_dh))
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticReduced A β
          + (S.numEpochs * β.initSends : ℝ) *
              min (S.advODH_ephSemiStaticReduced A β + S.dhAgreeHitBound β ε_dh)
                  (S.advIndCCA_semiStaticReduced A β + S.advPRF_semiStaticReduced A β
                   + S.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (S.advSlotODH_ephPeer A β + S.dhAgreeHitBound β ε_dh)
              (S.advIndCCA_ephPeer A β + S.advPRF_ephPeer A β + S.sharedSecretHitBound β)
      + (S.numParties : ℝ) * (S.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (S.advIndCCA_ephSigned A β + S.advPRF_ephSigned A β
               + S.sharedSecretHitBound β))) =
    (let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
     let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ);
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit))) := rfl

/-- The right-hand side of `pqxdh_fg_secure_kem_leakPlusR` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_leakPlusR_rhs_unfold (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) {R : Type} (rDist :
    ProbComp R)
    (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist) :
    let S := (legacySetting o n_ss prm dhNorm valid shape good cipher enc);
    let F := (legacyFactor o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac);
    ((S.numDHKeys β : ℝ) ^ 2 * ε_ecpk + (S.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * S.numKemKeys β : ℝ) * δ.toReal + S.advKemBindLeakPlusR F A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β)) =
    (let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ);
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β))
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit)) := rfl

/-- The right-hand side of `pqxdh_fg_secure_classic_leakPlusR` on the assembled setting is the
earlier right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_classic_leakPlusR_rhs_unfold (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞) {R : Type}
    (rDist : ProbComp R)
    (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist) :
    let S := (legacySetting o n_ss prm dhNorm valid shape good cipher enc);
    let F := (legacyFactor o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac);
    ((S.numDHKeys β : ℝ) ^ 2 * ε_ecpk + (S.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * S.numKemKeys β : ℝ) * δ.toReal + S.advKemBindLeakPlusR_hybrid F A β
      + (S.numParties : ℝ) * (S.advSig_ltSemiStatic A β
          + (S.numParties * S.numEpochs * β.initSends : ℝ) *
              (S.advODH2_ltSemiStatic A β + S.dhAgreeHitBound β ε_dh))
      + (S.numParties * β.initSends : ℝ) *
          (S.advSlotODH_ephLT A β + S.dhAgreeHitBound β ε_dh)
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticFull A β
          + (S.numEpochs * β.initSends : ℝ) *
              (S.advODH_ephSemiStaticFull A β + S.dhAgreeHitBound β ε_dh))
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticReduced A β
          + (S.numEpochs * β.initSends : ℝ) *
              min (S.advODH_ephSemiStaticReduced A β + S.dhAgreeHitBound β ε_dh)
                  (S.advIndCCA_semiStaticReduced A β + S.advPRF_semiStaticReduced A β
                   + S.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (S.advSlotODH_ephPeer A β + S.dhAgreeHitBound β ε_dh)
              (S.advIndCCA_ephPeer A β + S.advPRF_ephPeer A β + S.sharedSecretHitBound β)
      + (S.numParties : ℝ) * (S.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (S.advIndCCA_ephSigned A β + S.advPRF_ephSigned A β
               + S.sharedSecretHitBound β))) =
    (let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
     let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ);
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β))
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit))) := rfl

end Unfold

/-- The earlier statement of `pqxdh_fg_secure_kem`, word for word, derived from the new statement
taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_kem_toLegacy (hNew : type_of% @pqxdh_fg_secure_kem)
    {t : Types} {DHNorm κ : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞)
    (hReqs : FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit) :=
  hNew (legacySetting o n_ss prm dhNorm valid shape good cipher enc) hReqs A β hβ hTest

/-- The earlier statement of `pqxdh_fg_secure_kem`, word for word, obtained from the headline. -/
theorem pqxdh_fg_secure_kem_legacyForm
    {t : Types} {DHNorm κ : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞)
    (hReqs : FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit) :=
  pqxdh_fg_secure_kem_toLegacy @pqxdh_fg_secure_kem o prm dhNorm valid shape good cipher enc ε_ecpk
      ε_pk δ hReqs A β hβ hTest

/-- The new statement of `pqxdh_fg_secure_kem`, derived from the earlier one. -/
theorem pqxdh_fg_secure_kem_fromLegacy (hLegacy : type_of% @pqxdh_fg_secure_kem_legacyForm)
    (S : FGSetting) {ε_dhPub ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGKemAssumptions S ε_dhPub ε_kemPub δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.kemAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBind A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β) :=
  @hLegacy S.t S.DHNorm S.KeySpace S.decPub S.decPK S.decCT S.decBytes S.decKey S.decDHNorm
      S.sampleKey S.sampleKeySpace S.fintypeKeySpace S.ops S.numParties S.numEpochs S.params
      S.dhNorm S.validEC S.validPQ S.goodBytes S.validCT S.encodeSS ε_dhPub ε_kemPub δ_kem h A β hβ
      hTest

example : type_of% @pqxdh_fg_secure_kem_toLegacy =
    (type_of% @pqxdh_fg_secure_kem →
      type_of% @pqxdh_fg_secure_kem_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_legacyForm →
      type_of% @pqxdh_fg_secure_kem) := rfl

/-- The earlier statement of `pqxdh_fg_secure_classic`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_classic_toLegacy (hNew : type_of% @pqxdh_fg_secure_classic)
    {t : Types} {DHNorm κ : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞)
    (hReqs : FGThm51Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk ε_dh δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit)) :=
  hNew (legacySetting o n_ss prm dhNorm valid shape good cipher enc) hReqs A β hβ hTest

/-- The earlier statement of `pqxdh_fg_secure_classic`, word for word, obtained from the headline.
-/
theorem pqxdh_fg_secure_classic_legacyForm
    {t : Types} {DHNorm κ : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞)
    (hReqs : FGThm51Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk ε_dh δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit)) :=
  pqxdh_fg_secure_classic_toLegacy @pqxdh_fg_secure_classic o prm dhNorm valid shape good cipher enc
      ε_ecpk ε_pk ε_dh δ hReqs A β hβ hTest

/-- The new statement of `pqxdh_fg_secure_classic`, derived from the earlier one. -/
theorem pqxdh_fg_secure_classic_fromLegacy (hLegacy : type_of% @pqxdh_fg_secure_classic_legacyForm)
    (S : FGSetting) {ε_dhPub ε_kemPub ε_dhAgree : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGHybridAssumptions S ε_dhPub ε_kemPub ε_dhAgree δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.hybridAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBind_hybrid A β
      + (S.numParties : ℝ) * (S.advSig_ltSemiStatic A β
          + (S.numParties * S.numEpochs * β.initSends : ℝ) *
              (S.advODH2_ltSemiStatic A β + S.dhAgreeHitBound β ε_dhAgree))
      + (S.numParties * β.initSends : ℝ) *
          (S.advSlotODH_ephLT A β + S.dhAgreeHitBound β ε_dhAgree)
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticFull A β
          + (S.numEpochs * β.initSends : ℝ) *
              (S.advODH_ephSemiStaticFull A β + S.dhAgreeHitBound β ε_dhAgree))
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticReduced A β
          + (S.numEpochs * β.initSends : ℝ) *
              min (S.advODH_ephSemiStaticReduced A β + S.dhAgreeHitBound β ε_dhAgree)
                  (S.advIndCCA_semiStaticReduced A β + S.advPRF_semiStaticReduced A β
                   + S.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (S.advSlotODH_ephPeer A β + S.dhAgreeHitBound β ε_dhAgree)
              (S.advIndCCA_ephPeer A β + S.advPRF_ephPeer A β + S.sharedSecretHitBound β)
      + (S.numParties : ℝ) * (S.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (S.advIndCCA_ephSigned A β + S.advPRF_ephSigned A β
               + S.sharedSecretHitBound β)) :=
  @hLegacy S.t S.DHNorm S.KeySpace S.decPub S.decPK S.decCT S.decBytes S.decKey S.decDHNorm
      S.sampleKey S.sampleKeySpace S.fintypeKeySpace S.ops S.numParties S.numEpochs S.params
      S.dhNorm S.validEC S.validPQ S.goodBytes S.validCT S.encodeSS ε_dhPub ε_kemPub ε_dhAgree δ_kem
      h A β hβ hTest

example : type_of% @pqxdh_fg_secure_classic_toLegacy =
    (type_of% @pqxdh_fg_secure_classic →
      type_of% @pqxdh_fg_secure_classic_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_classic_fromLegacy =
    (type_of% @pqxdh_fg_secure_classic_legacyForm →
      type_of% @pqxdh_fg_secure_classic) := rfl

/-- The earlier statement of `pqxdh_fg_secure_kem_leakPlusR`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_kem_leakPlusR_toLegacy (hNew : type_of% @pqxdh_fg_secure_kem_leakPlusR)
    {t : Types} {DHNorm κ R : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞)
    (rDist : ProbComp R) (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist)
    (hReqs : FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β))
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit) :=
  hNew (legacySetting o n_ss prm dhNorm valid shape good cipher enc)
      (legacyFactor o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac) hReqs A β hβ
      hTest

/-- The earlier statement of `pqxdh_fg_secure_kem_leakPlusR`, word for word, obtained from the
headline. -/
theorem pqxdh_fg_secure_kem_leakPlusR_legacyForm
    {t : Types} {DHNorm κ R : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞)
    (rDist : ProbComp R) (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist)
    (hReqs : FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed52 o prm dhNorm A β))
      + (n_p * n_ss * β.initSends : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_ESS o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_ESS o prm dhNorm A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (UAKE.genCCAAdvantage enc (fgCcaRed52_EE o prm dhNorm A β)
           + UAKE.genPRFAdvantage good enc (fgPrfRed52_EE o prm dhNorm A β)
           + ssHit) :=
  pqxdh_fg_secure_kem_leakPlusR_toLegacy @pqxdh_fg_secure_kem_leakPlusR o prm dhNorm valid shape
      good cipher enc ε_ecpk ε_pk δ rDist kgen hfac hReqs A β hβ hTest

/-- The new statement of `pqxdh_fg_secure_kem_leakPlusR`, derived from the earlier one. -/
theorem pqxdh_fg_secure_kem_leakPlusR_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_kem_leakPlusR_legacyForm)
    (S : FGSetting) (F : KemKeygenFactor S) {ε_dhPub ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGKemAssumptions S ε_dhPub ε_kemPub δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.kemAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBindLeakPlusR F A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β) :=
  @hLegacy S.t S.DHNorm S.KeySpace F.Rand S.decPub S.decPK S.decCT S.decBytes S.decKey S.decDHNorm
      S.sampleKey S.sampleKeySpace S.fintypeKeySpace S.ops S.numParties S.numEpochs S.params
      S.dhNorm S.validEC S.validPQ S.goodBytes S.validCT S.encodeSS ε_dhPub ε_kemPub δ_kem F.dist
      F.keygen F.factors h A β hβ hTest

example : type_of% @pqxdh_fg_secure_kem_leakPlusR_toLegacy =
    (type_of% @pqxdh_fg_secure_kem_leakPlusR →
      type_of% @pqxdh_fg_secure_kem_leakPlusR_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_leakPlusR_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_leakPlusR_legacyForm →
      type_of% @pqxdh_fg_secure_kem_leakPlusR) := rfl

/-- The earlier statement of `pqxdh_fg_secure_classic_leakPlusR`, word for word, derived from the
new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_classic_leakPlusR_toLegacy
    (hNew : type_of% @pqxdh_fg_secure_classic_leakPlusR)
    {t : Types} {DHNorm κ R : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞)
    (rDist : ProbComp R) (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist)
    (hReqs : FGThm51Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk ε_dh δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β))
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit)) :=
  hNew (legacySetting o n_ss prm dhNorm valid shape good cipher enc)
      (legacyFactor o n_ss prm dhNorm valid shape good cipher enc rDist kgen hfac) hReqs A β hβ
      hTest

/-- The earlier statement of `pqxdh_fg_secure_classic_leakPlusR`, word for word, obtained from the
headline. -/
theorem pqxdh_fg_secure_classic_leakPlusR_legacyForm
    {t : Types} {DHNorm κ R : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm]
    [SampleableType t.Key] [SampleableType κ] [Fintype κ]
    (o : Ops t) {n_p n_ss : ℕ} (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (enc : κ → t.Bytes) (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞)
    (rDist : ProbComp R) (kgen : R → PQ t) (hfac : o.pqKeys = kgen <$> rDist)
    (hReqs : FGThm51Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk ε_dh δ)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card κ : ℝ)
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
        (fgModelScheme o prm dhNorm n_ss) A ≤
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + KEMBinding.leakPlusRBindAdvantage rDist kgen (fun sk ct => (o.decaps sk ct).toOption)
          (max 2 N_KEM) (KEMBinding.leakPlusROfLeak (max 2 N_KEM) (fgBindRed51 o prm dhNorm A β))
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm dhNorm A β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true good (fgOdh2Red_LTSS o prm dhNorm A β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true good (fgOdhRed_ELT o prm dhNorm A β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (UAKE.genODHAdvantage good (fgOdhRed_ESS_full o prm dhNorm A β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm dhNorm A β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (UAKE.genODHAdvantage good (fgOdhRed_ESS_red o prm dhNorm A β) + dhHit)
                  (UAKE.genCCAAdvantage enc (fgCcaRed_ESS_red o prm dhNorm A β)
                   + UAKE.genPRFAdvantage good enc (fgPrfRed_ESS_red o prm dhNorm A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false good (fgOdhRed_EE_peer o prm dhNorm A β) + dhHit)
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_peer o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_peer o prm dhNorm A β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm dhNorm A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (UAKE.genCCAAdvantage enc (fgCcaRed_EE_sig o prm dhNorm A β)
               + UAKE.genPRFAdvantage good enc (fgPrfRed_EE_sig o prm dhNorm A β)
               + ssHit)) :=
  pqxdh_fg_secure_classic_leakPlusR_toLegacy @pqxdh_fg_secure_classic_leakPlusR o prm dhNorm valid
      shape good cipher enc ε_ecpk ε_pk ε_dh δ rDist kgen hfac hReqs A β hβ hTest

/-- The new statement of `pqxdh_fg_secure_classic_leakPlusR`, derived from the earlier one. -/
theorem pqxdh_fg_secure_classic_leakPlusR_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_classic_leakPlusR_legacyForm)
    (S : FGSetting) (F : KemKeygenFactor S) {ε_dhPub ε_kemPub ε_dhAgree : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGHybridAssumptions S ε_dhPub ε_kemPub ε_dhAgree δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.hybridAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBindLeakPlusR_hybrid F A β
      + (S.numParties : ℝ) * (S.advSig_ltSemiStatic A β
          + (S.numParties * S.numEpochs * β.initSends : ℝ) *
              (S.advODH2_ltSemiStatic A β + S.dhAgreeHitBound β ε_dhAgree))
      + (S.numParties * β.initSends : ℝ) *
          (S.advSlotODH_ephLT A β + S.dhAgreeHitBound β ε_dhAgree)
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticFull A β
          + (S.numEpochs * β.initSends : ℝ) *
              (S.advODH_ephSemiStaticFull A β + S.dhAgreeHitBound β ε_dhAgree))
      + (S.numParties : ℝ) * (S.advSig_ephSemiStaticReduced A β
          + (S.numEpochs * β.initSends : ℝ) *
              min (S.advODH_ephSemiStaticReduced A β + S.dhAgreeHitBound β ε_dhAgree)
                  (S.advIndCCA_semiStaticReduced A β + S.advPRF_semiStaticReduced A β
                   + S.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (S.advSlotODH_ephPeer A β + S.dhAgreeHitBound β ε_dhAgree)
              (S.advIndCCA_ephPeer A β + S.advPRF_ephPeer A β + S.sharedSecretHitBound β)
      + (S.numParties : ℝ) * (S.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (S.advIndCCA_ephSigned A β + S.advPRF_ephSigned A β
               + S.sharedSecretHitBound β)) :=
  @hLegacy S.t S.DHNorm S.KeySpace F.Rand S.decPub S.decPK S.decCT S.decBytes S.decKey S.decDHNorm
      S.sampleKey S.sampleKeySpace S.fintypeKeySpace S.ops S.numParties S.numEpochs S.params
      S.dhNorm S.validEC S.validPQ S.goodBytes S.validCT S.encodeSS ε_dhPub ε_kemPub ε_dhAgree δ_kem
      F.dist F.keygen F.factors h A β hβ hTest

example : type_of% @pqxdh_fg_secure_classic_leakPlusR_toLegacy =
    (type_of% @pqxdh_fg_secure_classic_leakPlusR →
      type_of% @pqxdh_fg_secure_classic_leakPlusR_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_classic_leakPlusR_fromLegacy =
    (type_of% @pqxdh_fg_secure_classic_leakPlusR_legacyForm →
      type_of% @pqxdh_fg_secure_classic_leakPlusR) := rfl

end Protocols.Models.PQXDHGen.FG.Faithfulness

/-! ## Extracted code -/

namespace Protocols.PQXDH.FG.Faithfulness

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen.FG (FGModelParams FGAdversary cleanPQXDH cleanPQXDHQ fgNumDH
  fgNumKEM genLeakBindAdvantage genSlotODHAdvantage genODH2Advantage
  fgBindRed52 fgCcaRed52_ESS fgPrfRed52_ESS fgCcaRed52_EE fgPrfRed52_EE
  fgBindRed51 fgSigRed_LTSS fgOdh2Red_LTSS fgOdhRed_ELT fgSigRed_ESS_full fgOdhRed_ESS_full
  fgSigRed_ESS_red fgOdhRed_ESS_red fgCcaRed_ESS_red fgPrfRed_ESS_red
  fgOdhRed_EE_peer fgCcaRed_EE_peer fgPrfRed_EE_peer
  fgSigRed_EE_sig fgCcaRed_EE_sig fgPrfRed_EE_sig)

open scoped Protocols.PQXDH

section Unfold

variable {Rand : Type} (P : FGParams Rand) {n_p : ℕ} (n_ss : ℕ)
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)

/-- The `FGCodeSetting` assembled from the earlier explicit binders of the code headlines. -/
abbrev legacyCodeSetting : FGCodeSetting :=
  { Rand := Rand, params := P, numParties := n_p, numEpochs := n_ss, modelParams := prm,
    consts := cc }

theorem adversary_unfold :
    (legacyCodeSetting P n_ss prm cc).Adversary = FGAdversary codeTypes n_p n_ss := rfl

theorem faultContracts_unfold (β : AKE.FG.Budget) :
    (legacyCodeSetting P n_ss prm cc).FaultContracts β =
      FGFaultContracts P (max 1 β.initSends) := rfl

theorem extractedContracts_unfold (β : AKE.FG.Budget) :
    (legacyCodeSetting P n_ss prm cc).ExtractedContracts β =
      FGExtractedContracts P prm (max 1 β.initSends) := rfl

theorem kemContracts_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    (legacyCodeSetting P n_ss prm cc).KemContracts ε_pk δ = FGExtractedKEMContracts P ε_pk δ :=
  rfl

variable (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget)

theorem kemAdvantage_unfold :
    (legacyCodeSetting P n_ss prm cc).kemAdvantage A =
      fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDHQ A := rfl

theorem hybridAdvantage_unfold :
    (legacyCodeSetting P n_ss prm cc).hybridAdvantage A =
      fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDH A := rfl

theorem kemFaultProb_unfold :
    (legacyCodeSetting P n_ss prm cc).kemFaultProb A =
      (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDHQ A)).toReal := rfl

theorem hybridFaultProb_unfold :
    (legacyCodeSetting P n_ss prm cc).hybridFaultProb A =
      (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDH A)).toReal := rfl

theorem numDHKeys_unfold :
    (legacyCodeSetting P n_ss prm cc).numDHKeys β =
      fgNumDH n_p n_ss β := rfl

theorem numKemKeys_unfold :
    (legacyCodeSetting P n_ss prm cc).numKemKeys β =
      fgNumKEM n_p n_ss β := rfl

theorem sharedSecretHitBound_unfold :
    (legacyCodeSetting P n_ss prm cc).sharedSecretHitBound β =
      (β.respDelivers + β.initSends : ℝ) / 2 ^ 256 := rfl

theorem dhAgreeHitBound_unfold :
    (legacyCodeSetting P n_ss prm cc).dhAgreeHitBound β =
      (β.respDelivers + β.initSends : ℝ) / 2 ^ 250 := by
  rw [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div]

theorem advKemBind_unfold :
    (legacyCodeSetting P n_ss prm cc).advKemBind A β =
      genLeakBindAdvantage (codeOps P.toParams.withCodeKeygen) (max 2 (fgNumKEM n_p n_ss β))
        (fgBindRed52 (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) := rfl

theorem advKemBind_hybrid_unfold :
    (legacyCodeSetting P n_ss prm cc).advKemBind_hybrid A β =
      genLeakBindAdvantage (codeOps P.toParams.withCodeKeygen) (max 2 (fgNumKEM n_p n_ss β))
        (fgBindRed51 (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) := rfl

theorem advIndCCA_semiStatic_unfold :
    (legacyCodeSetting P n_ss prm cc).advIndCCA_semiStatic A β =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
        (fgCcaRed52_ESS (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advPRF_semiStatic_unfold :
    (legacyCodeSetting P n_ss prm cc).advPRF_semiStatic A β =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
        (fgPrfRed52_ESS (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advIndCCA_ephemeral_unfold :
    (legacyCodeSetting P n_ss prm cc).advIndCCA_ephemeral A β =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
        (fgCcaRed52_EE (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advPRF_ephemeral_unfold :
    (legacyCodeSetting P n_ss prm cc).advPRF_ephemeral A β =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
        (fgPrfRed52_EE (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advSig_ltSemiStatic_unfold :
    (legacyCodeSetting P n_ss prm cc).advSig_ltSemiStatic A β =
      (fgSigRed_LTSS (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A)
        β).advantage.toReal := rfl

theorem advODH2_ltSemiStatic_unfold :
    (legacyCodeSetting P n_ss prm cc).advODH2_ltSemiStatic A β =
      genODH2Advantage true codeGood
        (fgOdh2Red_LTSS (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advSlotODH_ephLT_unfold :
    (legacyCodeSetting P n_ss prm cc).advSlotODH_ephLT A β =
      genSlotODHAdvantage .dh2 true codeGood
        (fgOdhRed_ELT (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) := rfl

theorem advSig_ephSemiStaticFull_unfold :
    (legacyCodeSetting P n_ss prm cc).advSig_ephSemiStaticFull A β =
      (fgSigRed_ESS_full (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A)
        β).advantage.toReal := rfl

theorem advODH_ephSemiStaticFull_unfold :
    (legacyCodeSetting P n_ss prm cc).advODH_ephSemiStaticFull A β =
      Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
        (fgOdhRed_ESS_full (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β)
    := rfl

theorem advSig_ephSemiStaticReduced_unfold :
    (legacyCodeSetting P n_ss prm cc).advSig_ephSemiStaticReduced A β =
      (fgSigRed_ESS_red (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A)
        β).advantage.toReal := rfl

theorem advODH_ephSemiStaticReduced_unfold :
    (legacyCodeSetting P n_ss prm cc).advODH_ephSemiStaticReduced A β =
      Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
        (fgOdhRed_ESS_red (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advIndCCA_semiStaticReduced_unfold :
    (legacyCodeSetting P n_ss prm cc).advIndCCA_semiStaticReduced A β =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
        (fgCcaRed_ESS_red (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advPRF_semiStaticReduced_unfold :
    (legacyCodeSetting P n_ss prm cc).advPRF_semiStaticReduced A β =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
        (fgPrfRed_ESS_red (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advSlotODH_ephPeer_unfold :
    (legacyCodeSetting P n_ss prm cc).advSlotODH_ephPeer A β =
      genSlotODHAdvantage .dh4 false codeGood
        (fgOdhRed_EE_peer (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advIndCCA_ephPeer_unfold :
    (legacyCodeSetting P n_ss prm cc).advIndCCA_ephPeer A β =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
        (fgCcaRed_EE_peer (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advPRF_ephPeer_unfold :
    (legacyCodeSetting P n_ss prm cc).advPRF_ephPeer A β =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
        (fgPrfRed_EE_peer (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advSig_ephSigned_unfold :
    (legacyCodeSetting P n_ss prm cc).advSig_ephSigned A β =
      (fgSigRed_EE_sig (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A)
        β).advantage.toReal := rfl

theorem advIndCCA_ephSigned_unfold :
    (legacyCodeSetting P n_ss prm cc).advIndCCA_ephSigned A β =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
        (fgCcaRed_EE_sig (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

theorem advPRF_ephSigned_unfold :
    (legacyCodeSetting P n_ss prm cc).advPRF_ephSigned A β =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
        (fgPrfRed_EE_sig (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

/-- The right-hand side of `pqxdh_fg_secure_kem_code` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_code_rhs_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P n_ss prm cc);
    ((C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * C.numKemKeys β : ℝ) * (δ : ℝ) + C.advKemBind A β
      + (C.numParties * C.numEpochs * β.initSends : ℝ) *
          (C.advIndCCA_semiStatic A β + C.advPRF_semiStatic A β + C.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β)
      + C.kemFaultProb A) =
    (let o := codeOps P.toParams.withCodeKeygen
     let A' := fgDropReplays A
     let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256;
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit)
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDHQ A)).toReal) := by
  simp only [x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `pqxdh_fg_secure_kem_extracted` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_extracted_rhs_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P n_ss prm cc);
    ((C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * C.numKemKeys β : ℝ) * (δ : ℝ) + C.advKemBind A β
      + (C.numParties * C.numEpochs * β.initSends : ℝ) *
          (C.advIndCCA_semiStatic A β + C.advPRF_semiStatic A β + C.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β)) =
    (let o := codeOps P.toParams.withCodeKeygen
     let A' := fgDropReplays A
     let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256;
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit)) := by
  simp only [x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `pqxdh_fg_secure_classic_code` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_classic_code_rhs_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P n_ss prm cc);
    ((C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * C.numKemKeys β : ℝ) * (δ : ℝ) + C.advKemBind_hybrid A β
      + (C.numParties : ℝ) * (C.advSig_ltSemiStatic A β
          + (C.numParties * C.numEpochs * β.initSends : ℝ) *
              (C.advODH2_ltSemiStatic A β + C.dhAgreeHitBound β))
      + (C.numParties * β.initSends : ℝ) *
          (C.advSlotODH_ephLT A β + C.dhAgreeHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticFull A β
          + (C.numEpochs * β.initSends : ℝ) *
              (C.advODH_ephSemiStaticFull A β + C.dhAgreeHitBound β))
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticReduced A β
          + (C.numEpochs * β.initSends : ℝ) *
              min (C.advODH_ephSemiStaticReduced A β + C.dhAgreeHitBound β)
                  (C.advIndCCA_semiStaticReduced A β + C.advPRF_semiStaticReduced A β
                   + C.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (C.advSlotODH_ephPeer A β + C.dhAgreeHitBound β)
              (C.advIndCCA_ephPeer A β + C.advPRF_ephPeer A β + C.sharedSecretHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (C.advIndCCA_ephSigned A β + C.advPRF_ephSigned A β
               + C.sharedSecretHitBound β))
      + C.hybridFaultProb A) =
    (let o := codeOps P.toParams.withCodeKeygen
     let A' := fgDropReplays A
     let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
     let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256;
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit))
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDH A)).toReal) := by
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `pqxdh_fg_secure_classic_extracted` on the assembled setting is the
earlier right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_classic_extracted_rhs_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P n_ss prm cc);
    ((C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_pk
      + (β.initSends * C.numKemKeys β : ℝ) * (δ : ℝ) + C.advKemBind_hybrid A β
      + (C.numParties : ℝ) * (C.advSig_ltSemiStatic A β
          + (C.numParties * C.numEpochs * β.initSends : ℝ) *
              (C.advODH2_ltSemiStatic A β + C.dhAgreeHitBound β))
      + (C.numParties * β.initSends : ℝ) *
          (C.advSlotODH_ephLT A β + C.dhAgreeHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticFull A β
          + (C.numEpochs * β.initSends : ℝ) *
              (C.advODH_ephSemiStaticFull A β + C.dhAgreeHitBound β))
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticReduced A β
          + (C.numEpochs * β.initSends : ℝ) *
              min (C.advODH_ephSemiStaticReduced A β + C.dhAgreeHitBound β)
                  (C.advIndCCA_semiStaticReduced A β + C.advPRF_semiStaticReduced A β
                   + C.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (C.advSlotODH_ephPeer A β + C.dhAgreeHitBound β)
              (C.advIndCCA_ephPeer A β + C.advPRF_ephPeer A β + C.sharedSecretHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (C.advIndCCA_ephSigned A β + C.advPRF_ephSigned A β
               + C.sharedSecretHitBound β))) =
    (let o := codeOps P.toParams.withCodeKeygen
     let A' := fgDropReplays A
     let N_DH := fgNumDH n_p n_ss β
     let N_KEM := fgNumKEM n_p n_ss β
     let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
     let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256;
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit))) := by
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div]
  rfl

end Unfold

/-! The statements of the code headlines and of their earlier forms mention concrete extracted
types and functions (`codeTypes`, `codeOps`, `fgCodeAdvantage`, `fgCodeExp`, and the contracts on
them). These depend on opaque declarations of the extraction boundary, so `#print axioms` on the
conversions below lists them in addition to `propext`, `Classical.choice`, and `Quot.sound`. The
list holds neither `sorryAx` nor `RustAx.subtle`. -/

/-- The earlier statement of `pqxdh_fg_secure_kem_code`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_kem_code_toLegacy (hNew : type_of% @pqxdh_fg_secure_kem_code)
    {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hC : FGFaultContracts P (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDHQ A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit)
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDHQ A)).toReal :=
by
  have h := hNew (legacyCodeSetting P n_ss prm cc) β hC hK A hβ hTest
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_fg_secure_kem_code`, word for word, obtained from the headline.
-/
theorem pqxdh_fg_secure_kem_code_legacyForm {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hC : FGFaultContracts P (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDHQ A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit)
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDHQ A)).toReal :=
  pqxdh_fg_secure_kem_code_toLegacy @pqxdh_fg_secure_kem_code P prm cc A β hβ hTest hC hK

/-- The new statement of `pqxdh_fg_secure_kem_code`, derived from the earlier one. -/
theorem pqxdh_fg_secure_kem_code_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_kem_code_legacyForm)
    (C : FGCodeSetting) (β : AKE.FG.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hFault : C.FaultContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    C.kemAdvantage A ≤
      (C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * C.numKemKeys β : ℝ) * (δ_kem : ℝ) + C.advKemBind A β
      + (C.numParties * C.numEpochs * β.initSends : ℝ) *
          (C.advIndCCA_semiStatic A β + C.advPRF_semiStatic A β + C.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β)
      + C.kemFaultProb A :=
by
  have h := @hLegacy C.Rand C.params C.numParties C.numEpochs C.modelParams C.consts A β hβ hTest
      hFault ε_kemPub δ_kem hKem
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_fg_secure_kem_code_toLegacy =
    (type_of% @pqxdh_fg_secure_kem_code →
      type_of% @pqxdh_fg_secure_kem_code_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_code_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_code_legacyForm →
      type_of% @pqxdh_fg_secure_kem_code) := rfl

/-- The earlier statement of `pqxdh_fg_secure_kem_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_kem_extracted_toLegacy (hNew : type_of% @pqxdh_fg_secure_kem_extracted)
    {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (hA : A.SendsFittingFGMessages)
    (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hExt : FGExtractedContracts P prm (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDHQ A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit) :=
by
  have h := hNew (legacyCodeSetting P n_ss prm cc) β hExt hK A hA hβ hTest
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_fg_secure_kem_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_fg_secure_kem_extracted_legacyForm {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (hA : A.SendsFittingFGMessages)
    (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hExt : FGExtractedContracts P prm (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDHQ A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm codeDHNorm A' β)
      + (n_p * n_ss * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_ESS o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_ESS o prm codeDHNorm A' β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (fgCcaRed52_EE o prm codeDHNorm A' β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (fgPrfRed52_EE o prm codeDHNorm A' β)
           + ssHit) :=
  pqxdh_fg_secure_kem_extracted_toLegacy @pqxdh_fg_secure_kem_extracted P prm cc A hA β hβ hTest
      hExt hK

/-- The new statement of `pqxdh_fg_secure_kem_extracted`, derived from the earlier one. -/
theorem pqxdh_fg_secure_kem_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_kem_extracted_legacyForm)
    (C : FGCodeSetting) (β : AKE.FG.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingFGMessages) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    C.kemAdvantage A ≤
      (C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * C.numKemKeys β : ℝ) * (δ_kem : ℝ) + C.advKemBind A β
      + (C.numParties * C.numEpochs * β.initSends : ℝ) *
          (C.advIndCCA_semiStatic A β + C.advPRF_semiStatic A β + C.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β) :=
by
  have h := @hLegacy C.Rand C.params C.numParties C.numEpochs C.modelParams C.consts A hA β hβ hTest
      hExt ε_kemPub δ_kem hKem
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_fg_secure_kem_extracted_toLegacy =
    (type_of% @pqxdh_fg_secure_kem_extracted →
      type_of% @pqxdh_fg_secure_kem_extracted_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_extracted_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_extracted_legacyForm →
      type_of% @pqxdh_fg_secure_kem_extracted) := rfl

/-- The earlier statement of `pqxdh_fg_secure_classic_code`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_classic_code_toLegacy (hNew : type_of% @pqxdh_fg_secure_classic_code)
    {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hC : FGFaultContracts P (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDH A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit))
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDH A)).toReal :=
by
  have h := hNew (legacyCodeSetting P n_ss prm cc) β hC hK A hβ hTest
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_fg_secure_classic_code`, word for word, obtained from the
headline. -/
theorem pqxdh_fg_secure_classic_code_legacyForm {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget)
    (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hC : FGFaultContracts P (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDH A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit))
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDH A)).toReal :=
  pqxdh_fg_secure_classic_code_toLegacy @pqxdh_fg_secure_classic_code P prm cc A β hβ hTest hC hK

/-- The new statement of `pqxdh_fg_secure_classic_code`, derived from the earlier one. -/
theorem pqxdh_fg_secure_classic_code_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_classic_code_legacyForm)
    (C : FGCodeSetting) (β : AKE.FG.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hFault : C.FaultContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    C.hybridAdvantage A ≤
      (C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * C.numKemKeys β : ℝ) * (δ_kem : ℝ) + C.advKemBind_hybrid A β
      + (C.numParties : ℝ) * (C.advSig_ltSemiStatic A β
          + (C.numParties * C.numEpochs * β.initSends : ℝ) *
              (C.advODH2_ltSemiStatic A β + C.dhAgreeHitBound β))
      + (C.numParties * β.initSends : ℝ) *
          (C.advSlotODH_ephLT A β + C.dhAgreeHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticFull A β
          + (C.numEpochs * β.initSends : ℝ) *
              (C.advODH_ephSemiStaticFull A β + C.dhAgreeHitBound β))
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticReduced A β
          + (C.numEpochs * β.initSends : ℝ) *
              min (C.advODH_ephSemiStaticReduced A β + C.dhAgreeHitBound β)
                  (C.advIndCCA_semiStaticReduced A β + C.advPRF_semiStaticReduced A β
                   + C.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (C.advSlotODH_ephPeer A β + C.dhAgreeHitBound β)
              (C.advIndCCA_ephPeer A β + C.advPRF_ephPeer A β + C.sharedSecretHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (C.advIndCCA_ephSigned A β + C.advPRF_ephSigned A β
               + C.sharedSecretHitBound β))
      + C.hybridFaultProb A :=
by
  have h := @hLegacy C.Rand C.params C.numParties C.numEpochs C.modelParams C.consts A β hβ hTest
      hFault ε_kemPub δ_kem hKem
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_fg_secure_classic_code_toLegacy =
    (type_of% @pqxdh_fg_secure_classic_code →
      type_of% @pqxdh_fg_secure_classic_code_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_classic_code_fromLegacy =
    (type_of% @pqxdh_fg_secure_classic_code_legacyForm →
      type_of% @pqxdh_fg_secure_classic_code) := rfl

/-- The earlier statement of `pqxdh_fg_secure_classic_extracted`, word for word, derived from the
new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_fg_secure_classic_extracted_toLegacy
    (hNew : type_of% @pqxdh_fg_secure_classic_extracted)
    {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (hA : A.SendsFittingFGMessages)
    (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hExt : FGExtractedContracts P prm (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDH A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit)) :=
by
  have h := hNew (legacyCodeSetting P n_ss prm cc) β hExt hK A hA hβ hTest
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_fg_secure_classic_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_fg_secure_classic_extracted_legacyForm
    {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)
    (A : FGAdversary codeTypes n_p n_ss) (hA : A.SendsFittingFGMessages)
    (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1)
    (hExt : FGExtractedContracts P prm (max 1 β.initSends))
    {ε_pk : ℝ} {δ : ℝ≥0} (hK : FGExtractedKEMContracts P ε_pk δ) :
    let o := codeOps P.toParams.withCodeKeygen
    let A' := fgDropReplays A
    let N_DH := fgNumDH n_p n_ss β
    let N_KEM := fgNumKEM n_p n_ss β
    let dhHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 250
    let ssHit := (β.respDelivers + β.initSends : ℝ) / 2 ^ 256
    fgCodeAdvantage P prm cc .initiatorOnly cleanPQXDH A ≤
      (N_DH : ℝ) ^ 2 / 2 ^ 250
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * (δ : ℝ)
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm codeDHNorm A' β)
      + (n_p : ℝ) * ((fgSigRed_LTSS o prm codeDHNorm A' β).advantage.toReal
          + (n_p * n_ss * β.initSends : ℝ) *
              (genODH2Advantage true codeGood (fgOdh2Red_LTSS o prm codeDHNorm A' β) + dhHit))
      + (n_p * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true codeGood (fgOdhRed_ELT o prm codeDHNorm A' β) + dhHit)
      + (n_p : ℝ) * ((fgSigRed_ESS_full o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                (fgOdhRed_ESS_full o prm codeDHNorm A' β) + dhHit))
      + (n_p : ℝ) * ((fgSigRed_ESS_red o prm codeDHNorm A' β).advantage.toReal
          + (n_ss * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
                    (fgOdhRed_ESS_red o prm codeDHNorm A' β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                      (fgCcaRed_ESS_red o prm codeDHNorm A' β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                      (fgPrfRed_ESS_red o prm codeDHNorm A' β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false codeGood
                (fgOdhRed_EE_peer o prm codeDHNorm A' β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_peer o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_peer o prm codeDHNorm A' β)
               + ssHit)
      + (n_p : ℝ) * ((fgSigRed_EE_sig o prm codeDHNorm A' β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
                  (fgCcaRed_EE_sig o prm codeDHNorm A' β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
                  (fgPrfRed_EE_sig o prm codeDHNorm A' β)
               + ssHit)) :=
  pqxdh_fg_secure_classic_extracted_toLegacy @pqxdh_fg_secure_classic_extracted P prm cc A hA β hβ
      hTest hExt hK

/-- The new statement of `pqxdh_fg_secure_classic_extracted`, derived from the earlier one. -/
theorem pqxdh_fg_secure_classic_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_fg_secure_classic_extracted_legacyForm)
    (C : FGCodeSetting) (β : AKE.FG.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingFGMessages) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    C.hybridAdvantage A ≤
      (C.numDHKeys β : ℝ) ^ 2 * x25519PointBound + (C.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * C.numKemKeys β : ℝ) * (δ_kem : ℝ) + C.advKemBind_hybrid A β
      + (C.numParties : ℝ) * (C.advSig_ltSemiStatic A β
          + (C.numParties * C.numEpochs * β.initSends : ℝ) *
              (C.advODH2_ltSemiStatic A β + C.dhAgreeHitBound β))
      + (C.numParties * β.initSends : ℝ) *
          (C.advSlotODH_ephLT A β + C.dhAgreeHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticFull A β
          + (C.numEpochs * β.initSends : ℝ) *
              (C.advODH_ephSemiStaticFull A β + C.dhAgreeHitBound β))
      + (C.numParties : ℝ) * (C.advSig_ephSemiStaticReduced A β
          + (C.numEpochs * β.initSends : ℝ) *
              min (C.advODH_ephSemiStaticReduced A β + C.dhAgreeHitBound β)
                  (C.advIndCCA_semiStaticReduced A β + C.advPRF_semiStaticReduced A β
                   + C.sharedSecretHitBound β))
      + (β.initSends * β.respCreates : ℝ) *
          min (C.advSlotODH_ephPeer A β + C.dhAgreeHitBound β)
              (C.advIndCCA_ephPeer A β + C.advPRF_ephPeer A β + C.sharedSecretHitBound β)
      + (C.numParties : ℝ) * (C.advSig_ephSigned A β
          + (β.initSends * β.respCreates : ℝ) *
              (C.advIndCCA_ephSigned A β + C.advPRF_ephSigned A β
               + C.sharedSecretHitBound β)) :=
by
  have h := @hLegacy C.Rand C.params C.numParties C.numEpochs C.modelParams C.consts A hA β hβ hTest
      hExt ε_kemPub δ_kem hKem
  simp only [FGCodeSetting.dhAgreeHitBound, x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_fg_secure_classic_extracted_toLegacy =
    (type_of% @pqxdh_fg_secure_classic_extracted →
      type_of% @pqxdh_fg_secure_classic_extracted_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_classic_extracted_fromLegacy =
    (type_of% @pqxdh_fg_secure_classic_extracted_legacyForm →
      type_of% @pqxdh_fg_secure_classic_extracted) := rfl

end Protocols.PQXDH.FG.Faithfulness

/-! ## Axiom guards -/

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_leakPlusR_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_classic_leakPlusR_fromLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_toLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_legacyForm

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_code_fromLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_toLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_legacyForm

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_kem_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_toLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_legacyForm

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_code_fromLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_toLegacy

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_legacyForm

/--
info: 'Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.FG.Faithfulness.pqxdh_fg_secure_classic_extracted_fromLegacy

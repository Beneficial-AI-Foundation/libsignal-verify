/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Security
import Protocols.Models.PQXDHGen.FG.Security
import Protocols.PQXDH.FG.Security

/-!
# Faithfulness checks for three restated headline statements

`pqxdh_fg_secure_kem`, `pqxdh_fg_secure_kem_extracted`, and `pqxdh_bake_secure_dh` are stated over
a setting record, an assumption record, and named bound terms. This file checks that each of them
says exactly what its earlier statement over explicit binders said. For each headline `<name>`:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show by `rfl` that the adversary type, the assumption and contract aliases,
  and each named bound term of the setting assembled from the earlier binders unfold to the earlier
  expressions; `<name>_rhs_unfold` does the same for the whole right-hand side. The BAKE assumption
  record is a structure with two fields, so `assumptions_iff` states a two-way implication instead.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use no `sorryAx`, and
  `<name>_legacyForm` has exactly the axioms of `<name>`, whose own guards live in `FGAxioms.lean`
  and `BAKEAxioms.lean`. The two model-side conversions use only `propext`, `Classical.choice`, and
  `Quot.sound`; the code-side ones also list the opaque extraction declarations that the types in
  their statements mention (see the note before them).
-/

/-! ## `pqxdh_fg_secure_kem` (abstract model) -/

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

/-- The `FGSetting` assembled from the earlier explicit binders of `pqxdh_fg_secure_kem`. -/
abbrev legacySetting : FGSetting :=
  { t := t, DHNorm := DHNorm, KeySpace := κ, numParties := n_p, numEpochs := n_ss, ops := o,
    params := prm, dhNorm := dhNorm, validEC := valid, validPQ := shape, goodBytes := good,
    validCT := cipher, encodeSS := enc }

theorem adversary_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).Adversary =
      FGAdversary t n_p n_ss := rfl

theorem assumptions_unfold (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) :
    FGKemAssumptions (legacySetting o n_ss prm dhNorm valid shape good cipher enc) ε_ecpk ε_pk δ =
      FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ := rfl

variable (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget)

theorem kemAdvantage_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).kemAdvantage A =
      AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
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

theorem advKemBind_unfold :
    (legacySetting o n_ss prm dhNorm valid shape good cipher enc).advKemBind A β =
      genLeakBindAdvantage o (max 2 (fgNumKEM n_p n_ss β)) (fgBindRed52 o prm dhNorm A β) := rfl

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

/-- The right-hand side of `pqxdh_fg_secure_kem` on the assembled setting is the earlier
right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_rhs_unfold (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) :
    let S := legacySetting o n_ss prm dhNorm valid shape good cipher enc;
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
  pqxdh_fg_secure_kem_toLegacy @pqxdh_fg_secure_kem o prm dhNorm valid shape good cipher enc
    ε_ecpk ε_pk δ hReqs A β hβ hTest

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
    (type_of% @pqxdh_fg_secure_kem → type_of% @pqxdh_fg_secure_kem_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_legacyForm → type_of% @pqxdh_fg_secure_kem) := rfl

end Protocols.Models.PQXDHGen.FG.Faithfulness

/-! ## `pqxdh_fg_secure_kem_extracted` (extracted code) -/

namespace Protocols.PQXDH.FG.Faithfulness

open NNReal
open Protocols.Models.PQXDHGen.FG (FGModelParams FGAdversary cleanPQXDHQ fgNumDH fgNumKEM
  genLeakBindAdvantage fgBindRed52 fgCcaRed52_ESS fgPrfRed52_ESS fgCcaRed52_EE fgPrfRed52_EE)

section Unfold

variable {Rand : Type} (P : FGParams Rand) {n_p : ℕ} (n_ss : ℕ)
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p)

/-- The `FGCodeSetting` assembled from the earlier explicit binders of
`pqxdh_fg_secure_kem_extracted`. -/
abbrev legacyCodeSetting : FGCodeSetting :=
  { Rand := Rand, params := P, numParties := n_p, numEpochs := n_ss, modelParams := prm,
    consts := cc }

theorem adversary_unfold :
    (legacyCodeSetting P n_ss prm cc).Adversary = FGAdversary codeTypes n_p n_ss := rfl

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

theorem numDHKeys_unfold :
    (legacyCodeSetting P n_ss prm cc).numDHKeys β = fgNumDH n_p n_ss β := rfl

theorem numKemKeys_unfold :
    (legacyCodeSetting P n_ss prm cc).numKemKeys β = fgNumKEM n_p n_ss β := rfl

theorem sharedSecretHitBound_unfold :
    (legacyCodeSetting P n_ss prm cc).sharedSecretHitBound β =
      (β.respDelivers + β.initSends : ℝ) / 2 ^ 256 := rfl

theorem advKemBind_unfold :
    (legacyCodeSetting P n_ss prm cc).advKemBind A β =
      genLeakBindAdvantage (codeOps P.toParams.withCodeKeygen) (max 2 (fgNumKEM n_p n_ss β))
        (fgBindRed52 (codeOps P.toParams.withCodeKeygen) prm codeDHNorm (fgDropReplays A) β) :=
  rfl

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

/-- The right-hand side of `pqxdh_fg_secure_kem_extracted` on the assembled setting is the
earlier right-hand side, `let` bindings included. -/
theorem pqxdh_fg_secure_kem_extracted_rhs_unfold (ε_pk : ℝ) (δ : ℝ≥0) :
    let C := legacyCodeSetting P n_ss prm cc;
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

end Unfold

/-! The statements of `pqxdh_fg_secure_kem_extracted` and of its earlier form mention concrete
extracted types and functions (`codeTypes`, `codeOps`, `fgCodeAdvantage`, and the contracts on
them). These depend on opaque declarations of the extraction boundary, so `#print axioms` on the
two conversions below lists them in addition to `propext`, `Classical.choice`, and `Quot.sound`.
The list holds neither `sorryAx` nor `RustAx.subtle`, and both conversions list the same set. -/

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
           + ssHit) := by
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
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β) := by
  have h := @hLegacy C.Rand C.params C.numParties C.numEpochs C.modelParams C.consts A hA β hβ
    hTest hExt ε_kemPub δ_kem hKem
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_fg_secure_kem_extracted_toLegacy =
    (type_of% @pqxdh_fg_secure_kem_extracted →
      type_of% @pqxdh_fg_secure_kem_extracted_legacyForm) := rfl

example : type_of% @pqxdh_fg_secure_kem_extracted_fromLegacy =
    (type_of% @pqxdh_fg_secure_kem_extracted_legacyForm →
      type_of% @pqxdh_fg_secure_kem_extracted) := rfl

end Protocols.PQXDH.FG.Faithfulness

/-! ## `pqxdh_bake_secure_dh` (abstract model) -/

namespace Protocols.Models.PQXDHGen.BAKE.Faithfulness

open OracleSpec OracleComp ENNReal

section Unfold

variable {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- The `BakeSetting` assembled from the earlier explicit binders of `pqxdh_bake_secure_dh`. -/
abbrev legacySetting : BakeSetting :=
  { t := t, Msg := Msg, C := C, ops := o, aead := ae, params := prm, alloc := alloc, msg := msg,
    validEC := valid, validPQ := shape, goodBytes := good, validCT := cipher }

theorem adversary_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).Adversary =
      BakeAdversary (bakeInitiator o ae prm alloc msg) := rfl

theorem assumptions_iff (εdh εecpk : ℝ) :
    BakeDHAssumptions (legacySetting o ae prm alloc msg valid shape good cipher) εdh εecpk ↔
      UAKE.DHReqs o valid shape good cipher εdh ∧ EcSpkUnpredictable o εecpk :=
  ⟨fun h => ⟨h.dhReqs, h.spkUnpredictable⟩, fun h => ⟨h.1, h.2⟩⟩

theorem hasRoom_unfold (β : BakeBudget) :
    (legacySetting o ae prm alloc msg valid shape good cipher).alloc.HasRoom β =
      alloc.HasRoom β := rfl

theorem numChallengeEpochs_unfold (β : BakeBudget) : β.numChallengeEpochs = bakeEpochMult β := rfl

theorem spkCollisionTerm_unfold (β : BakeBudget) (εecpk : ℝ) :
    β.spkCollisionTerm εecpk = bakeSpkCollTerm β εecpk := rfl

variable (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (β : BakeBudget)

theorem advantage_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advantage A =
      bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A := rfl

theorem advSig_dh_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advSig_dh A =
      (bakeSigRed .dh A).advantage.toReal := rfl

theorem advODH_auth_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advODH_auth A β =
      UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β)) := rfl

theorem advODH_indist_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advODH_indist A β =
      UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β)) := rfl

theorem advIntCtxt_auth_dh_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_auth_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A) := rfl

theorem advIntCtxt_indist_dh_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_indist_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) := rfl

/-- The right-hand side of `pqxdh_bake_secure_dh` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_dh_rhs_unfold (εdh εecpk : ℝ) :
    let S := legacySetting o ae prm alloc msg valid shape good cipher;
    (S.advSig_dh A + (β.ch.steps : ℝ) * εdh + β.spkCollisionTerm εecpk
      + (β.numChallengeEpochs : ℝ) * S.advODH_auth A β + S.advIntCtxt_auth_dh A
      + (β.numChallengeEpochs : ℝ) * S.advODH_indist A β + S.advIntCtxt_indist_dh A) =
    ((bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + bakeSpkCollTerm β εecpk
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A)) := rfl

end Unfold

/-- The earlier statement of `pqxdh_bake_secure_dh`, word for word, derived from the new statement
taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_dh_toLegacy (hNew : type_of% @pqxdh_bake_secure_dh)
    {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh εecpk : ℝ) (h : UAKE.DHReqs o valid shape good cipher εdh)
    (hEcpk : EcSpkUnpredictable o εecpk)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + bakeSpkCollTerm β εecpk
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) :=
  hNew (legacySetting o ae prm alloc msg valid shape good cipher) ⟨h, hEcpk⟩ A β hβ hId

/-- The earlier statement of `pqxdh_bake_secure_dh`, word for word, obtained from the headline. -/
theorem pqxdh_bake_secure_dh_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh εecpk : ℝ) (h : UAKE.DHReqs o valid shape good cipher εdh)
    (hEcpk : EcSpkUnpredictable o εecpk)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + bakeSpkCollTerm β εecpk
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) :=
  pqxdh_bake_secure_dh_toLegacy @pqxdh_bake_secure_dh o ae prm alloc msg valid shape good cipher
    εdh εecpk h hEcpk A β hβ hId

/-- The new statement of `pqxdh_bake_secure_dh`, derived from the earlier one. -/
theorem pqxdh_bake_secure_dh_fromLegacy (hLegacy : type_of% @pqxdh_bake_secure_dh_legacyForm)
    (S : BakeSetting) {ε_dhAgree ε_dhPub : ℝ} (h : BakeDHAssumptions S ε_dhAgree ε_dhPub)
    (A : S.Adversary) (β : BakeBudget) (hβ : A.Within β) (hRoom : S.alloc.HasRoom β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree + β.spkCollisionTerm ε_dhPub
      + (β.numChallengeEpochs : ℝ) * S.advODH_auth A β + S.advIntCtxt_auth_dh A
      + (β.numChallengeEpochs : ℝ) * S.advODH_indist A β + S.advIntCtxt_indist_dh A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
    S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree ε_dhPub
    h.dhReqs h.spkUnpredictable A β hβ hRoom

example : type_of% @pqxdh_bake_secure_dh_toLegacy =
    (type_of% @pqxdh_bake_secure_dh → type_of% @pqxdh_bake_secure_dh_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_dh_fromLegacy =
    (type_of% @pqxdh_bake_secure_dh_legacyForm → type_of% @pqxdh_bake_secure_dh) := rfl

end Protocols.Models.PQXDHGen.BAKE.Faithfulness

/-! ## Axiom guards -/

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_toLegacy' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_legacyForm' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_fromLegacy' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.FG.Faithfulness.pqxdh_fg_secure_kem_fromLegacy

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
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_toLegacy' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_legacyForm' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_fromLegacy' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_fromLegacy

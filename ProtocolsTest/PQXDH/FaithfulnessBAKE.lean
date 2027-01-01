/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Security
import Protocols.PQXDH.BAKE.Security

/-!
# Faithfulness checks for the restated BAKE headlines

All twelve BAKE headlines (five on the abstract model, seven on the extracted code) are stated
over a setting record, assumption or contract records, dotted budget helpers, and named bound
terms. This file checks that each of them says exactly what its earlier statement over explicit
binders said. For each headline `<name>`:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show that the adversary type, the budget terms, the assumption/contract
  aliases, and each named bound term unfold to the earlier expressions; `<name>_rhs_unfold` does
  the same for each full right-hand side. All model-side, code KEM, and
  `pqxdh_bake_recovers_fixed_dh_extracted` unfoldings hold by `rfl` (since
  `x25519PointBound = (2 ^ 250 : ℝ)⁻¹` makes `(β.ch.steps : ℝ) * x25519PointBound` definitionally
  equal to `(β.ch.steps : ℝ) / 2 ^ 250`). For `pqxdh_bake_secure_dh_fault` and
  `pqxdh_bake_secure_dh_extracted`, `β.spkCollisionTerm x25519PointBound` rewrites to
  `bakeSpkCollTerm β (1 / 2 ^ 250)` by `one_div`. Multi-field structure assumptions
  (`BakeDHAssumptions`, `DHFaultContracts`, `KemFaultContracts`) are checked by two-way `↔` or
  constructor unpacking.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use no `sorryAx`, and
  `<name>_legacyForm` has exactly the axioms of `<name>`, whose own guards live in
  `BAKEAxioms.lean`. The model-side conversions use only `propext`, `Classical.choice`, and
  `Quot.sound`; the code-side ones also list the opaque extraction declarations mentioned in their
  statement types, with neither `sorryAx` nor `RustAx.subtle`.
-/

/-! ## Abstract model -/

namespace Protocols.Models.PQXDHGen.BAKE.Faithfulness

open OracleSpec OracleComp ENNReal

section Unfold

variable {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- The `BakeSetting` assembled from the earlier explicit binders of the model BAKE headlines. -/
abbrev legacySetting : BakeSetting :=
  { t := t, Msg := Msg, C := C, ops := o, aead := ae, params := prm, alloc := alloc, msg := msg,
    validEC := valid, validPQ := shape, goodBytes := good, validCT := cipher }

/-- The `BakeKemSpace` assembled from the earlier KEM binders. -/
abbrev legacyKemSpace [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t) :
    BakeKemSpace (legacySetting o ae prm alloc msg valid shape good cipher) :=
  { KeySpace := κ, encodeSS := enc, freshIn := freshIn }

theorem adversary_unfold :
    (legacySetting o ae prm alloc msg valid shape good cipher).Adversary =
      BakeAdversary (bakeInitiator o ae prm alloc msg) := rfl

theorem dhAssumptions_iff (εdh εecpk : ℝ) :
    BakeDHAssumptions (legacySetting o ae prm alloc msg valid shape good cipher) εdh εecpk ↔
      UAKE.DHReqs o valid shape good cipher εdh ∧ EcSpkUnpredictable o εecpk :=
  ⟨fun h => ⟨h.dhReqs, h.spkUnpredictable⟩, fun h => ⟨h.1, h.2⟩⟩

theorem fixedDHAssumptions_unfold (εdh : ℝ) :
    BakeFixedDHAssumptions (legacySetting o ae prm alloc msg valid shape good cipher) εdh =
      UAKE.DHReqs o valid shape good cipher εdh := rfl

theorem kemAssumptions_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t) (β : BakeBudget) (εpk : ℝ) (δ : ℝ≥0∞) :
    BakeKemAssumptions (legacySetting o ae prm alloc msg valid shape good cipher)
        (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn) β εpk δ =
      UAKE.KEMReqs o enc valid shape good cipher εpk δ β.toUAKE freshIn := rfl

theorem hasRoom_unfold (β : BakeBudget) :
    (legacySetting o ae prm alloc msg valid shape good cipher).alloc.HasRoom β =
      alloc.HasRoom β := rfl

theorem numChallengeEpochs_unfold (β : BakeBudget) :
    β.numChallengeEpochs = bakeEpochMult β := rfl

theorem spkCollisionTerm_unfold (β : BakeBudget) (εecpk : ℝ) :
    β.spkCollisionTerm εecpk = bakeSpkCollTerm β εecpk := rfl

theorem numKemKeys_unfold (β : BakeBudget) : β.numKemKeys = bakeMult β := rfl

theorem kemCollisionTerm_unfold (β : BakeBudget) (εpk : ℝ) :
    β.kemCollisionTerm εpk = bakeCollTerm β εpk := rfl

theorem totalRespSteps_unfold (β : BakeBudget) :
    β.totalRespSteps = β.ch.steps + β.po.steps := rfl

theorem uakeNumKemKeys_unfold (kind : UAKE.PrekeyKind) (β : AKE.UAKE.Budget) :
    β.numKemKeys kind = UAKE.mult kind β := rfl

theorem uakeKemCollisionTerm_unfold (kind : UAKE.PrekeyKind) (β : AKE.UAKE.Budget) (εpk : ℝ) :
    β.kemCollisionTerm kind εpk = UAKE.collTerm kind β εpk := rfl

theorem uakeTotalRespSteps_unfold (β : AKE.UAKE.Budget) :
    β.totalRespSteps = β.ch.steps + β.po.steps := rfl

theorem advantage_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advantage A =
      bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A := rfl

theorem advSig_dh_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advSig_dh A =
      (bakeSigRed .dh A).advantage.toReal := rfl

theorem advODH_auth_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (β : BakeBudget) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advODH_auth A β =
      UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β)) := rfl

theorem advODH_indist_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (β : BakeBudget)
    :
    (legacySetting o ae prm alloc msg valid shape good cipher).advODH_indist A β =
      UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β)) := rfl

theorem advIntCtxt_auth_dh_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_auth_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A) := rfl

theorem advIntCtxt_indist_dh_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_indist_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) := rfl

theorem advSig_kem_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advSig_kem A =
      (bakeSigRed .kem A).advantage.toReal := rfl

theorem advIndCCA_auth_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (n : ℕ) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIndCCA_auth (legacyKemSpace o ae
        prm alloc msg valid shape good cipher κ enc freshIn) A n =
      UAKE.genCCAAdvantage enc (bakeCcaRed₅ A n) := rfl

theorem advPRF_auth_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (n : ℕ) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advPRF_auth (legacyKemSpace o ae prm
        alloc msg valid shape good cipher κ enc freshIn) A n =
      UAKE.genPRFAdvantage good enc (bakePrfRed₅ A n) := rfl

theorem advIndCCA_indist_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (n : ℕ) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIndCCA_indist (legacyKemSpace o ae
        prm alloc msg valid shape good cipher κ enc freshIn) A n =
      UAKE.genCCAAdvantage enc (bakeCcaRed₆ A n) := rfl

theorem advPRF_indist_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (n : ℕ) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advPRF_indist (legacyKemSpace o ae
        prm alloc msg valid shape good cipher κ enc freshIn) A n =
      UAKE.genPRFAdvantage good enc (bakePrfRed₆ A n) := rfl

theorem advPRF_hit_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (n : ℕ) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advPRF_hit (legacyKemSpace o ae prm
        alloc msg valid shape good cipher κ enc freshIn) A n =
      UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A n) := rfl

theorem sessionKeyHitBound_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm alloc msg valid shape good cipher).sessionKeyHitBound (legacyKemSpace o
        ae prm alloc msg valid shape good cipher κ enc freshIn) β =
      (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3 := rfl

theorem advIntCtxt_auth_kem_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_auth_kem A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A) := rfl

theorem advIntCtxt_indist_kem_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    (legacySetting o ae prm alloc msg valid shape good cipher).advIntCtxt_indist_kem A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) := rfl

/-- The right-hand side of `pqxdh_bake_secure_dh` on the assembled setting is the earlier right-hand
side. -/
theorem pqxdh_bake_secure_dh_rhs_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (β :
    BakeBudget)
    (εdh εecpk : ℝ) :
    let S := (legacySetting o ae prm alloc msg valid shape good cipher);
    (S.advSig_dh A + (β.ch.steps : ℝ) * εdh + β.spkCollisionTerm εecpk
      + (β.numChallengeEpochs : ℝ) * S.advODH_auth A β + S.advIntCtxt_auth_dh A
      + (β.numChallengeEpochs : ℝ) * S.advODH_indist A β + S.advIntCtxt_indist_dh A) =
    ((bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + bakeSpkCollTerm β εecpk
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₅ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + (bakeEpochMult β : ℝ) * UAKE.genODHAdvantage good (bakeOdhRed₆ A (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A)) := rfl

/-- The right-hand side of `pqxdh_bake_secure_kem` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_kem_rhs_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ →
    t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) (β : BakeBudget)
    (εpk : ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o ae prm alloc msg valid shape good cipher);
    let K := (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn);
    (S.advSig_kem A + β.kemCollisionTerm εpk + (β.numKemKeys : ℝ) * δ.toReal
      + (β.numKemKeys : ℝ) * (S.advIndCCA_auth K A β.numKemKeys + S.advPRF_auth K A β.numKemKeys)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys : ℝ) *
          (S.advIndCCA_indist K A β.numKemKeys + S.advPRF_indist K A β.numKemKeys
           + S.advPRF_hit K A β.numKemKeys + S.sessionKeyHitBound K β.toUAKE)
      + S.advIntCtxt_indist_kem A) =
    ((bakeSigRed .kem A).advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) * δ.toReal
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (bakeMult β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A)) := rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_dh` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_recovers_fixed_dh_rhs_unfold (A : BakeAdversary (bakeInitiator o ae prm alloc
    msg))
    (β : AKE.UAKE.Budget) (εdh : ℝ) :
    let S := (legacySetting o ae prm alloc msg valid shape good cipher);
    (S.advSig_dh A + (β.ch.steps : ℝ) * εdh
      + S.advODH_auth A (BakeBudget.ofUAKE β) + S.advIntCtxt_auth_dh A
      + S.advODH_indist A (BakeBudget.ofUAKE β) + S.advIntCtxt_indist_dh A) =
    ((bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + UAKE.genODHAdvantage good (bakeOdhRed₅ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + UAKE.genODHAdvantage good (bakeOdhRed₆ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A)) := rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_kem_oneTime` on the assembled setting is the
earlier right-hand side. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_rhs_unfold [Fintype t.Key] (κ : Type) [SampleableType
    κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o ae prm alloc msg valid shape good cipher);
    let K := (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn);
    (S.advSig_kem A + β.kemCollisionTerm .oneTime εpk
      + (β.numKemKeys .oneTime : ℝ) * δ.toReal
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .oneTime) + S.advPRF_auth K A (β.numKemKeys .oneTime))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_hit K A (β.numKemKeys .oneTime) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A) =
    ((bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .oneTime β εpk
      + (UAKE.mult .oneTime β : ℝ) * δ.toReal
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .oneTime β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A)) := rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_kem_lastResort` on the assembled setting is
the earlier right-hand side. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_rhs_unfold [Fintype t.Key] (κ : Type)
    [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o ae prm alloc msg valid shape good cipher);
    let K := (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn);
    (S.advSig_kem A + β.kemCollisionTerm .lastResort εpk
      + (β.numKemKeys .lastResort : ℝ) * δ.toReal
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .lastResort)
           + S.advPRF_auth K A (β.numKemKeys .lastResort))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_hit K A (β.numKemKeys .lastResort) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A) =
    ((bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .lastResort β εpk
      + (UAKE.mult .lastResort β : ℝ) * δ.toReal
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .lastResort β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A)) := rfl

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
  pqxdh_bake_secure_dh_toLegacy @pqxdh_bake_secure_dh o ae prm alloc msg valid shape good cipher εdh
      εecpk h hEcpk A β hβ hId

/-- The new statement of `pqxdh_bake_secure_dh`, derived from the earlier one. -/
theorem pqxdh_bake_secure_dh_fromLegacy (hLegacy : type_of% @pqxdh_bake_secure_dh_legacyForm)
    (S : BakeSetting) {ε_dhAgree ε_dhPub : ℝ} (h : BakeDHAssumptions S ε_dhAgree ε_dhPub)
    (A : S.Adversary) (β : BakeBudget) (hβ : A.Within β) (hRoom : S.alloc.HasRoom β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree + β.spkCollisionTerm ε_dhPub
      + (β.numChallengeEpochs : ℝ) * S.advODH_auth A β + S.advIntCtxt_auth_dh A
      + (β.numChallengeEpochs : ℝ) * S.advODH_indist A β + S.advIntCtxt_indist_dh A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree
      ε_dhPub h.dhReqs h.spkUnpredictable A β hβ hRoom

example : type_of% @pqxdh_bake_secure_dh_toLegacy =
    (type_of% @pqxdh_bake_secure_dh →
      type_of% @pqxdh_bake_secure_dh_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_dh_fromLegacy =
    (type_of% @pqxdh_bake_secure_dh_legacyForm →
      type_of% @pqxdh_bake_secure_dh) := rfl

/-- The earlier statement of `pqxdh_bake_secure_kem`, word for word, derived from the new statement
taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_kem_toLegacy (hNew : type_of% @pqxdh_bake_secure_kem)
    {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β.toUAKE freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) * δ.toReal
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (bakeMult β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  hNew (legacySetting o ae prm alloc msg valid shape good cipher)
      (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn) β h A hβ hId

/-- The earlier statement of `pqxdh_bake_secure_kem`, word for word, obtained from the headline. -/
theorem pqxdh_bake_secure_kem_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β.toUAKE freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) * δ.toReal
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (bakeMult β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  pqxdh_bake_secure_kem_toLegacy @pqxdh_bake_secure_kem o ae prm alloc msg valid shape good cipher κ
      enc εpk δ A β hβ hId freshIn h

/-- The new statement of `pqxdh_bake_secure_kem`, derived from the earlier one. -/
theorem pqxdh_bake_secure_kem_fromLegacy (hLegacy : type_of% @pqxdh_bake_secure_kem_legacyForm)
    (S : BakeSetting) (K : BakeKemSpace S) (β : BakeBudget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K β ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within β) (hRoom : S.alloc.HasRoom β) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm ε_kemPub + (β.numKemKeys : ℝ) * δ_kem.toReal
      + (β.numKemKeys : ℝ) * (S.advIndCCA_auth K A β.numKemKeys + S.advPRF_auth K A β.numKemKeys)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys : ℝ) *
          (S.advIndCCA_indist K A β.numKemKeys + S.advPRF_indist K A β.numKemKeys
           + S.advPRF_hit K A β.numKemKeys + S.sessionKeyHitBound K β.toUAKE)
      + S.advIntCtxt_indist_kem A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      K.fintypeKey S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT
      K.KeySpace K.sampleKeySpace K.encodeSS ε_kemPub δ_kem A β hβ hRoom K.freshIn h

example : type_of% @pqxdh_bake_secure_kem_toLegacy =
    (type_of% @pqxdh_bake_secure_kem →
      type_of% @pqxdh_bake_secure_kem_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_kem_fromLegacy =
    (type_of% @pqxdh_bake_secure_kem_legacyForm →
      type_of% @pqxdh_bake_secure_kem) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_dh`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_dh_toLegacy (hNew : type_of% @pqxdh_bake_recovers_fixed_dh)
    {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : UAKE.DHReqs o valid shape good cipher εdh)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β)) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + UAKE.genODHAdvantage good (bakeOdhRed₅ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + UAKE.genODHAdvantage good (bakeOdhRed₆ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) :=
  hNew (legacySetting o ae prm alloc msg valid shape good cipher) h A β hβ hId

/-- The earlier statement of `pqxdh_bake_recovers_fixed_dh`, word for word, obtained from the
headline. -/
theorem pqxdh_bake_recovers_fixed_dh_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : UAKE.DHReqs o valid shape good cipher εdh)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β)) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + UAKE.genODHAdvantage good (bakeOdhRed₅ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + UAKE.genODHAdvantage good (bakeOdhRed₆ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) :=
  pqxdh_bake_recovers_fixed_dh_toLegacy @pqxdh_bake_recovers_fixed_dh o ae prm alloc msg valid shape
      good cipher εdh h A β hβ hId

/-- The new statement of `pqxdh_bake_recovers_fixed_dh`, derived from the earlier one. -/
theorem pqxdh_bake_recovers_fixed_dh_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_dh_legacyForm)
    (S : BakeSetting) {ε_dhAgree : ℝ} (h : BakeFixedDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A (BakeBudget.ofUAKE β) + S.advIntCtxt_auth_dh A
      + S.advODH_indist A (BakeBudget.ofUAKE β) + S.advIntCtxt_indist_dh A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree h A β
      hβ hRoom

example : type_of% @pqxdh_bake_recovers_fixed_dh_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_dh →
      type_of% @pqxdh_bake_recovers_fixed_dh_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_dh_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_dh_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_dh) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_oneTime`, word for word, derived from
the new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_toLegacy
    (hNew : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime) {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (_hK : A.FixedKind .oneTime)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .oneTime β εpk
      + (UAKE.mult .oneTime β : ℝ) * δ.toReal
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .oneTime β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  hNew (legacySetting o ae prm alloc msg valid shape good cipher)
      (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn) β h A hβ _hK hId

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_oneTime`, word for word, obtained from
the headline. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (_hK : A.FixedKind .oneTime)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .oneTime β εpk
      + (UAKE.mult .oneTime β : ℝ) * δ.toReal
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .oneTime β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  pqxdh_bake_recovers_fixed_kem_oneTime_toLegacy @pqxdh_bake_recovers_fixed_kem_oneTime o ae prm
      alloc msg valid shape good cipher κ enc εpk δ A β hβ _hK hId freshIn h

/-- The new statement of `pqxdh_bake_recovers_fixed_kem_oneTime`, derived from the earlier one. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm)
    (S : BakeSetting) (K : BakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K (BakeBudget.ofUAKE β) ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within (BakeBudget.ofUAKE β)) (_hKind : A.FixedKind .oneTime)
    (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm .oneTime ε_kemPub
      + (β.numKemKeys .oneTime : ℝ) * δ_kem.toReal
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .oneTime) + S.advPRF_auth K A (β.numKemKeys .oneTime))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_hit K A (β.numKemKeys .oneTime) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      K.fintypeKey S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT
      K.KeySpace K.sampleKeySpace K.encodeSS ε_kemPub δ_kem A β hβ _hKind hRoom K.freshIn h

example : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_oneTime →
      type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_kem_oneTime) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_lastResort`, word for word, derived from
the new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_toLegacy
    (hNew : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort) {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (hK : A.FixedKind .lastResort)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .lastResort β εpk
      + (UAKE.mult .lastResort β : ℝ) * δ.toReal
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .lastResort β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  hNew (legacySetting o ae prm alloc msg valid shape good cipher)
      (legacyKemSpace o ae prm alloc msg valid shape good cipher κ enc freshIn) β h A hβ hK hId

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_lastResort`, word for word, obtained
from the headline. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (hK : A.FixedKind .lastResort)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .lastResort β εpk
      + (UAKE.mult .lastResort β : ℝ) * δ.toReal
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .lastResort β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) :=
  pqxdh_bake_recovers_fixed_kem_lastResort_toLegacy @pqxdh_bake_recovers_fixed_kem_lastResort o ae
      prm alloc msg valid shape good cipher κ enc εpk δ A β hβ hK hId freshIn h

/-- The new statement of `pqxdh_bake_recovers_fixed_kem_lastResort`, derived from the earlier one.
-/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm)
    (S : BakeSetting) (K : BakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K (BakeBudget.ofUAKE β) ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within (BakeBudget.ofUAKE β)) (hKind : A.FixedKind .lastResort)
    (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm .lastResort ε_kemPub
      + (β.numKemKeys .lastResort : ℝ) * δ_kem.toReal
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .lastResort)
           + S.advPRF_auth K A (β.numKemKeys .lastResort))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_hit K A (β.numKemKeys .lastResort) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A :=
  @hLegacy S.t S.Msg S.C S.decId S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      K.fintypeKey S.ops S.aead S.params S.alloc S.msg S.validEC S.validPQ S.goodBytes S.validCT
      K.KeySpace K.sampleKeySpace K.encodeSS ε_kemPub δ_kem A β hβ hKind hRoom K.freshIn h

example : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_lastResort →
      type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_kem_lastResort) := rfl

end Protocols.Models.PQXDHGen.BAKE.Faithfulness

/-! ## Extracted code -/

namespace Protocols.PQXDH.BAKE.Faithfulness

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen.UAKE (UParams)
open Protocols.Models.PQXDHGen.BAKE (BakeBudget BakeAdversary bakeInitiator bakeEpochMult
  bakeSpkCollTerm bakeMult bakeCollTerm bakeSigRed bakeOdhRed₅ bakeOdhRed₆ bakeCcaRed₅
  bakeCcaRed₆ bakePrfRed₅ bakePrfRed₆ bakePrfHitRed bakeAeRed₅ bakeAeRed₆)

open scoped Protocols.PQXDH

section Unfold

variable {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)

/-- The `BakeCodeSetting` assembled from the earlier explicit binders of the code BAKE headlines. -/
abbrev legacyCodeSetting : BakeCodeSetting :=
  { Rand := Rand, Msg := Msg, C := C, IdC := IdC, IdK := IdK, params := P, modelParams := prm,
    msg := msg, consts := cc }

theorem adversary_unfold :
    (legacyCodeSetting P prm msg cc).Adversary =
      BakeAdversary (bakeCodeScheme P prm msg cc) := rfl

theorem extractedContracts_unfold (β : BakeBudget) :
    (legacyCodeSetting P prm msg cc).ExtractedContracts β =
      Protocols.PQXDH.ExtractedContracts P prm (max 1 β.ch.challenges) := rfl

theorem kemContracts_unfold (εpk : ℝ) (δ : ℝ≥0) :
    (legacyCodeSetting P prm msg cc).KemContracts εpk δ =
      ExtractedKEMContracts P εpk δ := rfl

theorem advantage_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advantage A =
      bakeCodeAdvantage P prm msg cc A := rfl

theorem faultProb_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).faultProb A =
      (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal := rfl

theorem sessionKeyHitBound_unfold (β : AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg cc).sessionKeyHitBound β =
      (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768 := rfl

theorem advSig_dh_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advSig_dh A =
      (bakeSigRed .dh (A.reindex (proto' := bakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        codeIdAlloc msg))).advantage.toReal := rfl

theorem advODH_auth_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (β : BakeBudget) :
    (legacyCodeSetting P prm msg cc).advODH_auth A β =
      Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₅ (A.reindex (proto' :=
        bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) (bakeEpochMult β)) :=
  rfl

theorem advODH_indist_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (β : BakeBudget) :
    (legacyCodeSetting P prm msg cc).advODH_indist A β =
      Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₆ (A.reindex (proto' :=
        bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) (bakeEpochMult β)) :=
  rfl

theorem advIntCtxt_auth_dh_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advIntCtxt_auth_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh (A.reindex (proto' := bakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm codeIdAlloc msg))) := rfl

theorem advIntCtxt_indist_dh_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advIntCtxt_indist_dh A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh (A.reindex (proto' := bakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm codeIdAlloc msg))) := rfl

theorem advSig_kem_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advSig_kem A =
      (bakeSigRed .kem (A.reindex (proto' := bakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        codeIdAlloc msg))).advantage.toReal := rfl

theorem advIndCCA_auth_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (n : ℕ) :
    (legacyCodeSetting P prm msg cc).advIndCCA_auth A n =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice (bakeCcaRed₅ (A.reindex (proto' :=
        bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) n) := rfl

theorem advIndCCA_indist_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (n : ℕ) :
    (legacyCodeSetting P prm msg cc).advIndCCA_indist A n =
      Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice (bakeCcaRed₆ (A.reindex (proto' :=
        bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) n) := rfl

theorem advPRF_auth_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (n : ℕ) :
    (legacyCodeSetting P prm msg cc).advPRF_auth A n =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice (bakePrfRed₅ (A.reindex
        (proto' := bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) n) := rfl

theorem advPRF_indist_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (n : ℕ) :
    (legacyCodeSetting P prm msg cc).advPRF_indist A n =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice (bakePrfRed₆ (A.reindex
        (proto' := bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg)) n) := rfl

theorem advPRF_hit_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (n : ℕ) :
    (legacyCodeSetting P prm msg cc).advPRF_hit A n =
      Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice (bakePrfHitRed codeFreshIn
        (A.reindex (proto' := bakeInitiator (codeOps P.withCodeKeygen) P.aead prm codeIdAlloc msg))
        n) := rfl

theorem advIntCtxt_auth_kem_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advIntCtxt_auth_kem A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem (A.reindex (proto' := bakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm codeIdAlloc msg))) := rfl

theorem advIntCtxt_indist_kem_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    (legacyCodeSetting P prm msg cc).advIntCtxt_indist_kem A =
      AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem (A.reindex (proto' := bakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm codeIdAlloc msg))) := rfl

/-- The right-hand side of `pqxdh_bake_secure_dh_fault` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_dh_fault_rhs_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (β :
    BakeBudget) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal) := by
  simp only [one_div]
  rfl

/-- The right-hand side of `pqxdh_bake_secure_kem_fault` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_kem_fault_rhs_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc)) (β
    : BakeBudget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_kem A + β.kemCollisionTerm εpk
      + (β.numKemKeys : ℝ) *
          ((δ : ℝ) + C.advIndCCA_auth A β.numKemKeys + C.advIndCCA_indist A β.numKemKeys
           + C.advPRF_auth A β.numKemKeys + C.advPRF_indist A β.numKemKeys
           + C.advPRF_hit A β.numKemKeys + C.sessionKeyHitBound β.toUAKE)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A
      + C.faultProb A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal) := rfl

/-- The right-hand side of `pqxdh_bake_secure_dh_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_dh_extracted_rhs_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A')) := by
  simp only [one_div]
  rfl

/-- The right-hand side of `pqxdh_bake_secure_kem_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_bake_secure_kem_extracted_rhs_unfold (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_kem A + β.kemCollisionTerm εpk
      + (β.numKemKeys : ℝ) *
          ((δ : ℝ) + C.advIndCCA_auth A β.numKemKeys + C.advIndCCA_indist A β.numKemKeys
           + C.advPRF_auth A β.numKemKeys + C.advPRF_indist A β.numKemKeys
           + C.advPRF_hit A β.numKemKeys + C.sessionKeyHitBound β.toUAKE)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')) := rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_dh_extracted` on the assembled setting is the
earlier right-hand side. -/
theorem pqxdh_bake_recovers_fixed_dh_extracted_rhs_unfold (A : BakeAdversary (bakeCodeScheme P prm
    msg cc)) (β : AKE.UAKE.Budget) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A (BakeBudget.ofUAKE β) + C.advODH_indist A (BakeBudget.ofUAKE β)
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₅ A' 1)
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₆ A' 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A')) :=
  rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_kem_oneTime_extracted` on the assembled
setting is the earlier right-hand side. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted_rhs_unfold (A : BakeAdversary
    (bakeCodeScheme P prm msg cc))
    (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_kem A + β.kemCollisionTerm .oneTime εpk
      + (β.numKemKeys .oneTime : ℝ) *
          ((δ : ℝ)
           + C.advIndCCA_auth A (β.numKemKeys .oneTime)
           + C.advIndCCA_indist A (β.numKemKeys .oneTime)
           + C.advPRF_auth A (β.numKemKeys .oneTime)
           + C.advPRF_indist A (β.numKemKeys .oneTime)
           + C.advPRF_hit A (β.numKemKeys .oneTime) + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .oneTime β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')) := rfl

/-- The right-hand side of `pqxdh_bake_recovers_fixed_kem_lastResort_extracted` on the assembled
setting is the earlier right-hand side. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted_rhs_unfold (A : BakeAdversary
    (bakeCodeScheme P prm msg cc))
    (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg cc);
    (C.advSig_kem A + β.kemCollisionTerm .lastResort εpk
      + (β.numKemKeys .lastResort : ℝ) *
          ((δ : ℝ)
           + C.advIndCCA_auth A (β.numKemKeys .lastResort)
           + C.advIndCCA_indist A (β.numKemKeys .lastResort)
           + C.advPRF_auth A (β.numKemKeys .lastResort)
           + C.advPRF_indist A (β.numKemKeys .lastResort)
           + C.advPRF_hit A (β.numKemKeys .lastResort) + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A) =
    (let o := codeOps P.withCodeKeygen
     let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg);
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .lastResort β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')) := rfl

end Unfold

/-! The statements of the code BAKE headlines and of their earlier forms mention concrete
extracted types and functions (`codeTypes`, `codeOps`, `bakeCodeAdvantage`, `bakeCodeExp`, and the
contracts on them). These depend on opaque declarations of the extraction boundary, so
`#print axioms` on the conversions below lists them in addition to `propext`, `Classical.choice`,
and `Quot.sound`. The list holds neither `sorryAx` nor `RustAx.subtle`. -/

/-- The earlier statement of `pqxdh_bake_secure_dh_fault`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_dh_fault_toLegacy (hNew : type_of% @pqxdh_bake_secure_dh_fault)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal :=
by
  have h := hNew (legacyCodeSetting P prm msg cc) β
      ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hSha, ⟨H, hH⟩,
    ⟨Dom, hRng, hSigRng, hCoins⟩, hPQ, hFresh⟩
      A hβ hId
  simp only [one_div]
  exact h

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_secure_dh_fault`, word for word, obtained from the
headline. -/
theorem pqxdh_bake_secure_dh_fault_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal :=
  pqxdh_bake_secure_dh_fault_toLegacy @pqxdh_bake_secure_dh_fault P prm msg cc hX hXA hPkFrom
      hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH Dom hRng hSigRng hCoins hPQ A β hβ hId hFresh

end

/-- The new statement of `pqxdh_bake_secure_dh_fault`, derived from the earlier one. -/
theorem pqxdh_bake_secure_dh_fault_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_secure_dh_fault_legacyForm)
    (C : BakeCodeSetting) (β : BakeBudget) (hFault : C.DHFaultContracts β)
    (A : C.Adversary) (hβ : A.Within β) (hRoom : codeIdAlloc.HasRoom β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A :=
by
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.consts hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom hFault.skFrom hFault.ctFrom
      hFault.ctRef hFault.encapsTotal hFault.decapsTotal hFault.sha512 H hH Dom hRng hSigRng hCoins
      hFault.pqKeyShape A β hβ hRoom hFault.drawsFresh
  simp only [one_div] at h
  exact h

example : type_of% @pqxdh_bake_secure_dh_fault_toLegacy =
    (type_of% @pqxdh_bake_secure_dh_fault →
      type_of% @pqxdh_bake_secure_dh_fault_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_dh_fault_fromLegacy =
    (type_of% @pqxdh_bake_secure_dh_fault_legacyForm →
      type_of% @pqxdh_bake_secure_dh_fault) := rfl

/-- The earlier statement of `pqxdh_bake_secure_kem_fault`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_kem_fault_toLegacy (hNew : type_of% @pqxdh_bake_secure_kem_fault)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal :=
  hNew (legacyCodeSetting P prm msg cc) β
      ⟨hX, hXA, hPkFrom, hCtRef, hCtRT, hEncL, hSha, ⟨H, hH⟩,
    ⟨Dom, hRng, hSigRng, hCoins⟩, hPQ, hpk, hδ, hFresh⟩
      A hβ hId hβF

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_secure_kem_fault`, word for word, obtained from the
headline. -/
theorem pqxdh_bake_secure_kem_fault_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A')
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal :=
  pqxdh_bake_secure_kem_fault_toLegacy @pqxdh_bake_secure_kem_fault P prm msg cc hX hXA hPkFrom
      hCtRef hCtRT hEncL hSha H hH Dom hRng hSigRng hCoins hPQ εpk hpk δ hδ A β hβ hId hβF hFresh

end

/-- The new statement of `pqxdh_bake_secure_kem_fault`, derived from the earlier one. -/
theorem pqxdh_bake_secure_kem_fault_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_secure_kem_fault_legacyForm)
    (C : BakeCodeSetting) (β : BakeBudget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hFault : C.KemFaultContracts β ε_kemPub δ_kem)
    (A : C.Adversary) (hβ : A.Within β) (hRoom : codeIdAlloc.HasRoom β)
    (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm ε_kemPub
      + (β.numKemKeys : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β.numKemKeys + C.advIndCCA_indist A β.numKemKeys
           + C.advPRF_auth A β.numKemKeys + C.advPRF_indist A β.numKemKeys
           + C.advPRF_hit A β.numKemKeys + C.sessionKeyHitBound β.toUAKE)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A
      + C.faultProb A :=
by
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  exact @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.consts
      hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom hFault.ctRef hFault.ctRoundTrip
      hFault.encapsTotal hFault.sha512 H hH Dom hRng hSigRng hCoins hFault.pqKeyShape ε_kemPub
      hFault.pkMaxProb δ_kem hFault.deltaCorrect A β hβ hRoom hβF hFault.drawsFresh

example : type_of% @pqxdh_bake_secure_kem_fault_toLegacy =
    (type_of% @pqxdh_bake_secure_kem_fault →
      type_of% @pqxdh_bake_secure_kem_fault_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_kem_fault_fromLegacy =
    (type_of% @pqxdh_bake_secure_kem_fault_legacyForm →
      type_of% @pqxdh_bake_secure_kem_fault) := rfl

/-- The earlier statement of `pqxdh_bake_secure_dh_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_dh_extracted_toLegacy (hNew : type_of% @pqxdh_bake_secure_dh_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') :=
by
  have h := hNew (legacyCodeSetting P prm msg cc) β hC A hA hβ hId
  simp only [one_div]
  exact h

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_secure_dh_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_bake_secure_dh_extracted_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + bakeSpkCollTerm β (1 / 2 ^ 250)
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₅ A' (bakeEpochMult β))
      + (bakeEpochMult β : ℝ) *
          Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood
            (bakeOdhRed₆ A' (bakeEpochMult β))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') :=
  pqxdh_bake_secure_dh_extracted_toLegacy @pqxdh_bake_secure_dh_extracted P prm msg cc A hA β hβ hId
      hC

end

/-- The new statement of `pqxdh_bake_secure_dh_extracted`, derived from the earlier one. -/
theorem pqxdh_bake_secure_dh_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_secure_dh_extracted_legacyForm)
    (C : BakeCodeSetting) (β : BakeBudget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within β) (hRoom : codeIdAlloc.HasRoom β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A :=
by
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.consts A hA β hβ hRoom hExt
  simp only [one_div] at h
  exact h

example : type_of% @pqxdh_bake_secure_dh_extracted_toLegacy =
    (type_of% @pqxdh_bake_secure_dh_extracted →
      type_of% @pqxdh_bake_secure_dh_extracted_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_dh_extracted_fromLegacy =
    (type_of% @pqxdh_bake_secure_dh_extracted_legacyForm →
      type_of% @pqxdh_bake_secure_dh_extracted) := rfl

/-- The earlier statement of `pqxdh_bake_secure_kem_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_secure_kem_extracted_toLegacy (hNew : type_of% @pqxdh_bake_secure_kem_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  hNew (legacyCodeSetting P prm msg cc) β hC hKem A hA hβ hId hβF

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_secure_kem_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_bake_secure_kem_extracted_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (bakeMult β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  pqxdh_bake_secure_kem_extracted_toLegacy @pqxdh_bake_secure_kem_extracted P prm msg cc A hA β hβ
      hId hβF hC εpk δ hKem

end

/-- The new statement of `pqxdh_bake_secure_kem_extracted`, derived from the earlier one. -/
theorem pqxdh_bake_secure_kem_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_secure_kem_extracted_legacyForm)
    (C : BakeCodeSetting) (β : BakeBudget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages) (hβ : A.Within β)
    (hRoom : codeIdAlloc.HasRoom β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm ε_kemPub
      + (β.numKemKeys : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β.numKemKeys + C.advIndCCA_indist A β.numKemKeys
           + C.advPRF_auth A β.numKemKeys + C.advPRF_indist A β.numKemKeys
           + C.advPRF_hit A β.numKemKeys + C.sessionKeyHitBound β.toUAKE)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
  @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.consts A hA β
      hβ hRoom hβF hExt ε_kemPub δ_kem hKem

example : type_of% @pqxdh_bake_secure_kem_extracted_toLegacy =
    (type_of% @pqxdh_bake_secure_kem_extracted →
      type_of% @pqxdh_bake_secure_kem_extracted_legacyForm) := rfl

example : type_of% @pqxdh_bake_secure_kem_extracted_fromLegacy =
    (type_of% @pqxdh_bake_secure_kem_extracted_legacyForm →
      type_of% @pqxdh_bake_secure_kem_extracted) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_dh_extracted`, word for word, derived from
the new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_dh_extracted_toLegacy
    (hNew : type_of% @pqxdh_bake_recovers_fixed_dh_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₅ A' 1)
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₆ A' 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') :=
by
  have h := hNew (legacyCodeSetting P prm msg cc) β hC A hA hβ hId
  exact h

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_recovers_fixed_dh_extracted`, word for word, obtained from
the headline. -/
theorem pqxdh_bake_recovers_fixed_dh_extracted_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₅ A' 1)
      + Protocols.Models.PQXDHGen.UAKE.genODHAdvantage codeGood (bakeOdhRed₆ A' 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') :=
  pqxdh_bake_recovers_fixed_dh_extracted_toLegacy @pqxdh_bake_recovers_fixed_dh_extracted P prm msg
      cc A hA β hβ hId hC

end

/-- The new statement of `pqxdh_bake_recovers_fixed_dh_extracted`, derived from the earlier one. -/
theorem pqxdh_bake_recovers_fixed_dh_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_dh_extracted_legacyForm)
    (C : BakeCodeSetting) (β : AKE.UAKE.Budget)
    (hExt : C.ExtractedContracts (BakeBudget.ofUAKE β))
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (hRoom : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β)) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A (BakeBudget.ofUAKE β) + C.advODH_indist A (BakeBudget.ofUAKE β)
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A :=
by
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.consts A hA β hβ hRoom hExt
  exact h

example : type_of% @pqxdh_bake_recovers_fixed_dh_extracted_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_dh_extracted →
      type_of% @pqxdh_bake_recovers_fixed_dh_extracted_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_dh_extracted_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_dh_extracted_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_dh_extracted) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_oneTime_extracted`, word for word,
derived from the new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted_toLegacy
    (hNew : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (_hK : A.FixedKind .oneTime) (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .oneTime β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  hNew (legacyCodeSetting P prm msg cc) β hC hKem A hA hβ _hK hId hβF

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_oneTime_extracted`, word for word,
obtained from the headline. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (_hK : A.FixedKind .oneTime) (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .oneTime β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  pqxdh_bake_recovers_fixed_kem_oneTime_extracted_toLegacy
      @pqxdh_bake_recovers_fixed_kem_oneTime_extracted P prm msg cc A hA β hβ _hK hId hβF hC εpk δ
      hKem

end

/-- The new statement of `pqxdh_bake_recovers_fixed_kem_oneTime_extracted`, derived from the earlier
one. -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm)
    (C : BakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts (BakeBudget.ofUAKE β)) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (_hKind : A.FixedKind .oneTime)
    (hRoom : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β)) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm .oneTime ε_kemPub
      + (β.numKemKeys .oneTime : ℝ) *
          ((δ_kem : ℝ)
           + C.advIndCCA_auth A (β.numKemKeys .oneTime)
           + C.advIndCCA_indist A (β.numKemKeys .oneTime)
           + C.advPRF_auth A (β.numKemKeys .oneTime)
           + C.advPRF_indist A (β.numKemKeys .oneTime)
           + C.advPRF_hit A (β.numKemKeys .oneTime) + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
  @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.consts A hA β
      hβ _hKind hRoom hβF hExt ε_kemPub δ_kem hKem

example : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted →
      type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_kem_oneTime_extracted) := rfl

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_lastResort_extracted`, word for word,
derived from the new statement taken as the hypothesis `hNew`. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted_toLegacy
    (hNew : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hK : A.FixedKind .lastResort) (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .lastResort β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  hNew (legacyCodeSetting P prm msg cc) β hC hKem A hA hβ hK hId hβF

section
variable {Rand Msg C IdC IdK : Type}

/-- The earlier statement of `pqxdh_bake_recovers_fixed_kem_lastResort_extracted`, word for word,
obtained from the headline. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hK : A.FixedKind .lastResort) (hId : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β))
    (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' := A.reindex (proto' := bakeInitiator o P.aead prm codeIdAlloc msg)
    bakeCodeAdvantage P prm msg cc A ≤
      (bakeSigRed .kem A').advantage.toReal
      + Protocols.Models.PQXDHGen.UAKE.collTerm .lastResort β εpk
      + (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β : ℝ) *
          ((δ : ℝ)
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage keyToSlice
              (bakeCcaRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₅ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfRed₆ A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage codeGood keyToSlice
              (bakePrfHitRed codeFreshIn A' (Protocols.Models.PQXDHGen.UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A')
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') :=
  pqxdh_bake_recovers_fixed_kem_lastResort_extracted_toLegacy
      @pqxdh_bake_recovers_fixed_kem_lastResort_extracted P prm msg cc A hA β hβ hK hId hβF hC εpk δ
      hKem

end

/-- The new statement of `pqxdh_bake_recovers_fixed_kem_lastResort_extracted`, derived from the
earlier one. -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm)
    (C : BakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts (BakeBudget.ofUAKE β)) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (hKind : A.FixedKind .lastResort)
    (hRoom : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β)) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm .lastResort ε_kemPub
      + (β.numKemKeys .lastResort : ℝ) *
          ((δ_kem : ℝ)
           + C.advIndCCA_auth A (β.numKemKeys .lastResort)
           + C.advIndCCA_indist A (β.numKemKeys .lastResort)
           + C.advPRF_auth A (β.numKemKeys .lastResort)
           + C.advPRF_indist A (β.numKemKeys .lastResort)
           + C.advPRF_hit A (β.numKemKeys .lastResort) + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
  @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.consts A hA β
      hβ hKind hRoom hβF hExt ε_kemPub δ_kem hKem

example : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted_toLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted →
      type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm) := rfl

example : type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted_fromLegacy =
    (type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm →
      type_of% @pqxdh_bake_recovers_fixed_kem_lastResort_extracted) := rfl

end Protocols.PQXDH.BAKE.Faithfulness

/-! ## Axiom guards -/

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_dh_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_secure_kem_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Protocols.Models.PQXDHGen.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_fault_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_fault_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_dh_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_secure_kem_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_dh_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_toLegacy' depends on axioms:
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_fromLegacy' depends on axioms:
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_oneTime_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_toLegacy' depends on axioms:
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_toLegacy

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm' depends on axioms:
 [propext,
 sorryAx,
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_legacyForm

/--
info: 'Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_fromLegacy' depends on axioms:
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
#print axioms
  Protocols.PQXDH.BAKE.Faithfulness.pqxdh_bake_recovers_fixed_kem_lastResort_extracted_fromLegacy

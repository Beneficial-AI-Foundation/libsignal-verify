/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security
import Protocols.PQXDH.Security

/-!
# Faithfulness checks for the restated UAKE headlines

All twelve UAKE headlines (four on the abstract model, eight on the extracted code) are stated
over a setting record, assumption/contract/game-bound records, dotted budget helpers, and named
bound terms. This file checks that each of them says exactly what its earlier statement over
explicit binders said. For each headline `<name>`:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show that the adversary type, the assumption/contract aliases, and each
  named bound term unfold to the earlier expressions; `<name>_rhs_unfold` does the same for each
  full right-hand side. All model-side and code KEM unfoldings hold by `rfl`; the code-side DH
  headlines multiply by `x25519PointBound = 1 / 2 ^ 250` where the earlier statements divide by
  `2 ^ 250`, so their unfoldings and conversions rewrite with `x25519PointBound` and `mul_one_div`.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use no `sorryAx`, and
  `<name>_legacyForm` has exactly the axioms of `<name>`. The model-side conversions use only
  `propext`, `Classical.choice`, and `Quot.sound`; the code-side ones also list the opaque
  extraction declarations mentioned in their statement types, with neither `sorryAx` nor
  `RustAx.subtle`.
-/

/-! ## Abstract model (`UAKE.uakeInitiator_secure_*` and `PQXDHGen.pqxdh_secure_*`) -/

namespace Protocols.Models.PQXDHGen.UAKE.Faithfulness

open OracleSpec OracleComp ENNReal

section Unfold

variable {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- The `UakeSetting` assembled from the earlier explicit binders of the model UAKE headlines. -/
abbrev legacySetting : UakeSetting :=
  { t := t, Msg := Msg, C := C, ops := o, aead := ae, params := prm, msg := msg, hasOPK := hasOPK,
    kind := kind, validEC := valid, validPQ := shape, goodBytes := good, validCT := cipher }

/-- The `UakeKemSpace` assembled from the earlier KEM binders. -/
abbrev legacyKemSpace [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t) :
    UakeKemSpace (legacySetting o ae prm msg hasOPK kind valid shape good cipher) :=
  { KeySpace := κ, encodeSS := enc, freshIn := freshIn }

theorem adversary_unfold :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).Adversary =
      AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind) := rfl

theorem dhAssumptions_unfold (εdh : ℝ) :
    UakeDHAssumptions (legacySetting o ae prm msg hasOPK kind valid shape good cipher) εdh =
      DHReqs o valid shape good cipher εdh := rfl

theorem kemAssumptions_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t) (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0∞) :
    UakeKemAssumptions (legacySetting o ae prm msg hasOPK kind valid shape good cipher)
        (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn)
        β εpk δ =
      KEMReqs o enc valid shape good cipher εpk δ β freshIn := rfl

theorem advantage_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advantage A =
      AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A := rfl

theorem advSig_dh_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advSig_dh A =
      (sigRed .dh A).advantage.toReal := rfl

theorem advODH_auth_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advODH_auth A =
      genODHAdvantage good (odhRed₅ A) := rfl

theorem advODH_indist_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advODH_indist A =
      genODHAdvantage good (odhRed₆ A) := rfl

theorem advIntCtxt_auth_dh_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIntCtxt_auth_dh A =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A) := rfl

theorem advIntCtxt_indist_dh_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK
    kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIntCtxt_indist_dh A =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) := rfl

theorem advSig_kem_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advSig_kem A =
      (sigRed .kem A).advantage.toReal := rfl

theorem advIndCCA_auth_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIndCCA_auth (legacyKemSpace
        o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) A β =
      genCCAAdvantage enc (ccaRed₅ A β) := rfl

theorem advPRF_auth_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advPRF_auth (legacyKemSpace o
        ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) A β =
      genPRFAdvantage good enc (prfRed₅ A β) := rfl

theorem advIndCCA_indist_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIndCCA_indist
        (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) A β =
      genCCAAdvantage enc (ccaRed₆ A β) := rfl

theorem advPRF_indist_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advPRF_indist (legacyKemSpace o
        ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) A β =
      genPRFAdvantage good enc (prfRed₆ A β) := rfl

theorem advPRF_hit_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advPRF_hit (legacyKemSpace o ae
        prm msg hasOPK kind valid shape good cipher κ enc freshIn) A β =
      genPRFAdvantage good enc (prfHitRed freshIn A β) := rfl

theorem sessionKeyHitBound_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ → t.Bytes)
    (freshIn : List (GIn t) → GIn t) (β : AKE.UAKE.Budget) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).sessionKeyHitBound
        (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) β =
      (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3 := rfl

theorem advIntCtxt_auth_kem_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIntCtxt_auth_kem A =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A) := rfl

theorem advIntCtxt_indist_kem_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK
    kind)) :
    (legacySetting o ae prm msg hasOPK kind valid shape good cipher).advIntCtxt_indist_kem A =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) := rfl

/-- The right-hand side of `uakeInitiator_secure_dh` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_dh_rhs_unfold (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg
    hasOPK kind)) (β : AKE.UAKE.Budget) (εdh : ℝ) :
    let S := (legacySetting o ae prm msg hasOPK kind valid shape good cipher);
    (S.advSig_dh A + (β.ch.steps : ℝ) * εdh
      + S.advODH_auth A + S.advIntCtxt_auth_dh A
      + S.advODH_indist A + S.advIntCtxt_indist_dh A) =
    ((sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A)) := rfl

/-- The right-hand side of `uakeInitiator_secure_kem` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_kem_rhs_unfold [Fintype t.Key] (κ : Type) [SampleableType κ] (enc : κ →
    t.Bytes)
    (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) (εpk :
    ℝ) (δ : ℝ≥0∞) :
    let S := (legacySetting o ae prm msg hasOPK kind valid shape good cipher);
    let K := (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn);
    (S.advSig_kem A + β.kemCollisionTerm S.kind εpk
      + (β.numKemKeys S.kind : ℝ) * δ.toReal
      + (β.numKemKeys S.kind : ℝ) * (S.advIndCCA_auth K A β + S.advPRF_auth K A β)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys S.kind : ℝ) *
          (S.advIndCCA_indist K A β + S.advPRF_indist K A β
           + S.advPRF_hit K A β + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A) =
    ((sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A)) := rfl

end Unfold

/-- The earlier statement of `uakeInitiator_secure_dh`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_dh_toLegacy (hNew : type_of% @uakeInitiator_secure_dh)
    {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) :=
  hNew (legacySetting o ae prm msg hasOPK kind valid shape good cipher) h A β hβ

/-- The earlier statement of `uakeInitiator_secure_dh`, word for word, obtained from the headline.
-/
theorem uakeInitiator_secure_dh_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) :=
  uakeInitiator_secure_dh_toLegacy @uakeInitiator_secure_dh o ae prm msg hasOPK kind valid shape
      good cipher εdh h A β hβ

/-- The new statement of `uakeInitiator_secure_dh`, derived from the earlier one. -/
theorem uakeInitiator_secure_dh_fromLegacy (hLegacy : type_of% @uakeInitiator_secure_dh_legacyForm)
    (S : UakeSetting) {ε_dhAgree : ℝ} (h : UakeDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A + S.advIntCtxt_auth_dh A
      + S.advODH_indist A + S.advIntCtxt_indist_dh A :=
  @hLegacy S.t S.Msg S.C S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey S.ops
      S.aead S.params S.msg S.hasOPK S.kind S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree h A
      β hβ

example : type_of% @uakeInitiator_secure_dh_toLegacy =
    (type_of% @uakeInitiator_secure_dh →
      type_of% @uakeInitiator_secure_dh_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_dh_fromLegacy =
    (type_of% @uakeInitiator_secure_dh_legacyForm →
      type_of% @uakeInitiator_secure_dh) := rfl

/-- The earlier statement of `uakeInitiator_secure_kem`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_kem_toLegacy (hNew : type_of% @uakeInitiator_secure_kem)
    {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) :=
  hNew (legacySetting o ae prm msg hasOPK kind valid shape good cipher)
      (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) β h A hβ

/-- The earlier statement of `uakeInitiator_secure_kem`, word for word, obtained from the headline.
-/
theorem uakeInitiator_secure_kem_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) :=
  uakeInitiator_secure_kem_toLegacy @uakeInitiator_secure_kem o ae prm msg hasOPK kind valid shape
      good cipher κ enc εpk δ A β hβ freshIn h

/-- The new statement of `uakeInitiator_secure_kem`, derived from the earlier one. -/
theorem uakeInitiator_secure_kem_fromLegacy
    (hLegacy : type_of% @uakeInitiator_secure_kem_legacyForm)
    (S : UakeSetting) (K : UakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : UakeKemAssumptions S K β ε_kemPub δ_kem) (A : S.Adversary) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm S.kind ε_kemPub
      + (β.numKemKeys S.kind : ℝ) * δ_kem.toReal
      + (β.numKemKeys S.kind : ℝ) * (S.advIndCCA_auth K A β + S.advPRF_auth K A β)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys S.kind : ℝ) *
          (S.advIndCCA_indist K A β + S.advPRF_indist K A β
           + S.advPRF_hit K A β + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A :=
  @hLegacy S.t S.Msg S.C S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      K.fintypeKey S.ops S.aead S.params S.msg S.hasOPK S.kind S.validEC S.validPQ S.goodBytes
      S.validCT K.KeySpace K.sampleKeySpace K.encodeSS ε_kemPub δ_kem A β hβ K.freshIn h

example : type_of% @uakeInitiator_secure_kem_toLegacy =
    (type_of% @uakeInitiator_secure_kem →
      type_of% @uakeInitiator_secure_kem_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_kem_fromLegacy =
    (type_of% @uakeInitiator_secure_kem_legacyForm →
      type_of% @uakeInitiator_secure_kem) := rfl

end Protocols.Models.PQXDHGen.UAKE.Faithfulness

namespace Protocols.Models.PQXDHGen.Faithfulness

open OracleSpec OracleComp ENNReal
open Protocols.Models.PQXDHGen.UAKE
open Protocols.Models.PQXDHGen.UAKE.Faithfulness (legacySetting legacyKemSpace)

/-- The earlier statement of `pqxdh_secure_dh`, word for word, derived from the new statement taken
as the hypothesis `hNew`. -/
theorem pqxdh_secure_dh_toLegacy (hNew : type_of% @pqxdh_secure_dh) {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) :=
  hNew (legacySetting o ae prm msg hasOPK kind valid shape good cipher) h A β hβ

/-- The earlier statement of `pqxdh_secure_dh`, word for word, obtained from the headline. -/
theorem pqxdh_secure_dh_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) :=
  pqxdh_secure_dh_toLegacy @pqxdh_secure_dh o ae prm msg hasOPK kind valid shape good cipher εdh h A
      β hβ

/-- The new statement of `pqxdh_secure_dh`, derived from the earlier one. -/
theorem pqxdh_secure_dh_fromLegacy (hLegacy : type_of% @pqxdh_secure_dh_legacyForm)
    (S : UakeSetting) {ε_dhAgree : ℝ} (h : UakeDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A + S.advIntCtxt_auth_dh A
      + S.advODH_indist A + S.advIntCtxt_indist_dh A :=
  @hLegacy S.t S.Msg S.C S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey S.ops
      S.aead S.params S.msg S.hasOPK S.kind S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree h A
      β hβ

example : type_of% @pqxdh_secure_dh_toLegacy =
    (type_of% @pqxdh_secure_dh →
      type_of% @pqxdh_secure_dh_legacyForm) := rfl

example : type_of% @pqxdh_secure_dh_fromLegacy =
    (type_of% @pqxdh_secure_dh_legacyForm →
      type_of% @pqxdh_secure_dh) := rfl

/-- The earlier statement of `pqxdh_secure_kem`, word for word, derived from the new statement taken
as the hypothesis `hNew`. -/
theorem pqxdh_secure_kem_toLegacy (hNew : type_of% @pqxdh_secure_kem) {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) :=
  hNew (legacySetting o ae prm msg hasOPK kind valid shape good cipher)
      (legacyKemSpace o ae prm msg hasOPK kind valid shape good cipher κ enc freshIn) β h A hβ

/-- The earlier statement of `pqxdh_secure_kem`, word for word, obtained from the headline. -/
theorem pqxdh_secure_kem_legacyForm {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) :=
  pqxdh_secure_kem_toLegacy @pqxdh_secure_kem o ae prm msg hasOPK kind valid shape good cipher κ enc
      εpk δ A β hβ freshIn h

/-- The new statement of `pqxdh_secure_kem`, derived from the earlier one. -/
theorem pqxdh_secure_kem_fromLegacy (hLegacy : type_of% @pqxdh_secure_kem_legacyForm)
    (S : UakeSetting) (K : UakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : UakeKemAssumptions S K β ε_kemPub δ_kem) (A : S.Adversary) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm S.kind ε_kemPub
      + (β.numKemKeys S.kind : ℝ) * δ_kem.toReal
      + (β.numKemKeys S.kind : ℝ) * (S.advIndCCA_auth K A β + S.advPRF_auth K A β)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys S.kind : ℝ) *
          (S.advIndCCA_indist K A β + S.advPRF_indist K A β
           + S.advPRF_hit K A β + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A :=
  @hLegacy S.t S.Msg S.C S.decPub S.decPK S.decCT S.decBytes S.decMsg S.decC S.sampleKey
      K.fintypeKey S.ops S.aead S.params S.msg S.hasOPK S.kind S.validEC S.validPQ S.goodBytes
      S.validCT K.KeySpace K.sampleKeySpace K.encodeSS ε_kemPub δ_kem A β hβ K.freshIn h

example : type_of% @pqxdh_secure_kem_toLegacy =
    (type_of% @pqxdh_secure_kem →
      type_of% @pqxdh_secure_kem_legacyForm) := rfl

example : type_of% @pqxdh_secure_kem_fromLegacy =
    (type_of% @pqxdh_secure_kem_legacyForm →
      type_of% @pqxdh_secure_kem) := rfl

end Protocols.Models.PQXDHGen.Faithfulness

/-! ## Extracted code (`Security/Full.lean` and `Security.lean`) -/

namespace Protocols.PQXDH.Faithfulness

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen.UAKE (UParams PrekeyKind mult collTerm sigRed odhRed₅ odhRed₆
  ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆ genODHAdvantage genCCAAdvantage
  genPRFAdvantage sigOf GenODHAdversary GenCCAAdversary GenPRFAdversary)

open scoped Protocols.PQXDH

section Unfold

variable {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)

/-- The `UakeCodeSetting` assembled from the earlier explicit binders of the code UAKE headlines. -/
abbrev legacyCodeSetting : UakeCodeSetting :=
  { Rand := Rand, Msg := Msg, C := C, IdC := IdC, IdK := IdK, params := P, modelParams := prm,
    msg := msg, hasOPK := hasOPK, kind := kind, consts := cc }

theorem adversary_unfold :
    (legacyCodeSetting P prm msg hasOPK kind cc).Adversary =
      AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc) := rfl

theorem extractedContracts_unfold (β : AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).ExtractedContracts β =
      Protocols.PQXDH.ExtractedContracts P prm (max 1 β.ch.challenges) := rfl

theorem kemContracts_unfold (εpk : ℝ) (δ : ℝ≥0) :
    (legacyCodeSetting P prm msg hasOPK kind cc).KemContracts εpk δ =
      ExtractedKEMContracts P εpk δ := rfl

theorem advantage_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advantage A =
      fullAdvantage P prm msg hasOPK kind cc A := rfl

theorem faultProb_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).faultProb A =
      (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal := rfl

theorem sessionKeyHitBound_unfold (β : AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).sessionKeyHitBound β =
      (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768 := rfl

theorem advSig_dh_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advSig_dh A =
      (sigRed .dh (dropReplays (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm msg hasOPK kind) kind A)).advantage.toReal := rfl

theorem advODH_auth_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advODH_auth A =
      genODHAdvantage codeGood (odhRed₅ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

theorem advODH_indist_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advODH_indist A =
      genODHAdvantage codeGood (odhRed₆ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

theorem advIntCtxt_auth_dh_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIntCtxt_auth_dh A =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

theorem advIntCtxt_indist_dh_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIntCtxt_indist_dh A =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

theorem advSig_kem_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advSig_kem A =
      (sigRed .pq (dropReplays (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps
        P.withCodeKeygen) P.aead prm msg hasOPK kind) kind A)).advantage.toReal := rfl

theorem advIndCCA_auth_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β :
    AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIndCCA_auth A β =
      genCCAAdvantage keyToSlice (ccaRed₅ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A) β) := rfl

theorem advIndCCA_indist_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β :
    AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIndCCA_indist A β =
      genCCAAdvantage keyToSlice (ccaRed₆ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A) β) := rfl

theorem advPRF_auth_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β :
    AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advPRF_auth A β =
      genPRFAdvantage codeGood keyToSlice (prfRed₅ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A) β) := rfl

theorem advPRF_indist_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β :
    AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advPRF_indist A β =
      genPRFAdvantage codeGood keyToSlice (prfRed₆ (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A) β) := rfl

theorem advPRF_hit_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β :
    AKE.UAKE.Budget) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advPRF_hit A β =
      genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A) β) := rfl

theorem advIntCtxt_auth_kem_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIntCtxt_auth_kem A =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

theorem advIntCtxt_indist_kem_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    (legacyCodeSetting P prm msg hasOPK kind cc).advIntCtxt_indist_kem A =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq (dropReplays (proto' :=
        Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm msg
        hasOPK kind) kind A)) := rfl

/-- The right-hand side of `uakeInitiator_secure_dh` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_dh_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind
    cc)) (β : AKE.UAKE.Budget) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A) =
    (let o := codeOps P.withCodeKeygen
     let A' : AKE.UAKE.Adversary
         (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
       dropReplays kind A;
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal) := by
  simp only [x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `uakeInitiator_secure_kem` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_kem_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind
    cc)) (β : AKE.UAKE.Budget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_kem A + β.kemCollisionTerm C.kind εpk
      + (β.numKemKeys C.kind : ℝ) *
          ((δ : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A
      + C.faultProb A) =
    (let o := codeOps P.withCodeKeygen
     let A' : AKE.UAKE.Adversary
         (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
       dropReplays kind A;
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal) := rfl

/-- The right-hand side of `uakeInitiator_secure_dh_total` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_dh_total_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK
    kind cc)) (β : AKE.UAKE.Budget) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A) =
    (let o := codeOps P.withCodeKeygen
     let A' : AKE.UAKE.Adversary
         (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
       dropReplays kind A;
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')) := by
  simp only [x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `uakeInitiator_secure_kem_total` on the assembled setting is the earlier
right-hand side. -/
theorem uakeInitiator_secure_kem_total_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK
    kind cc)) (β : AKE.UAKE.Budget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_kem A + β.kemCollisionTerm C.kind εpk
      + (β.numKemKeys C.kind : ℝ) *
          ((δ : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A) =
    (let o := codeOps P.withCodeKeygen
     let A' : AKE.UAKE.Adversary
         (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
       dropReplays kind A;
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')) := rfl

/-- The right-hand side of `pqxdh_secure_dh_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_secure_dh_extracted_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind
    cc)) (β : AKE.UAKE.Budget) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A) =
    (let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
         (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A;
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')) := by
  simp only [x25519PointBound, mul_one_div]
  rfl

/-- The right-hand side of `pqxdh_secure_kem_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_secure_kem_extracted_rhs_unfold (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK
    kind cc)) (β : AKE.UAKE.Budget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (C.advSig_kem A + β.kemCollisionTerm C.kind εpk
      + (β.numKemKeys C.kind : ℝ) *
          ((δ : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A) =
    (let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
         (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A;
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')) := rfl

/-- The right-hand side of `pqxdh_secure_dh_eps_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_secure_dh_eps_extracted_rhs_unfold (β : AKE.UAKE.Budget) (εsig εodh εaead : ℝ) :
    (εsig + (β.ch.steps : ℝ) * x25519PointBound + 2 * εodh + 2 * εaead) =
    (εsig + (β.ch.steps : ℝ) / 2 ^ 250 + 2 * εodh + 2 * εaead) := by
  simp only [x25519PointBound, mul_one_div]

/-- The right-hand side of `pqxdh_secure_kem_eps_extracted` on the assembled setting is the earlier
right-hand side. -/
theorem pqxdh_secure_kem_eps_extracted_rhs_unfold (β : AKE.UAKE.Budget) (εpk : ℝ) (δ : ℝ≥0)
    (εsig εkem εkdf εaead : ℝ) :
    let C := (legacyCodeSetting P prm msg hasOPK kind cc);
    (εsig + β.kemCollisionTerm C.kind εpk
      + (β.numKemKeys C.kind : ℝ) *
          ((δ : ℝ) + 2 * εkem + 3 * εkdf + C.sessionKeyHitBound β)
      + 2 * εaead) =
    (εsig + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ) + 2 * εkem + 3 * εkdf + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + 2 * εaead) := rfl

end Unfold

/-! The statements of the code UAKE headlines and of their earlier forms mention concrete
extracted types and functions (`codeTypes`, `codeOps`, `fullAdvantage`, `fullExp`, and the
contracts on them). These depend on opaque declarations of the extraction boundary, so
`#print axioms` on the conversions below lists them in addition to `propext`, `Classical.choice`,
and `Quot.sound`. The list holds neither `sorryAx` nor `RustAx.subtle`. -/

/-- The earlier statement of `uakeInitiator_secure_dh`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_dh_toLegacy (hNew : type_of% @uakeInitiator_secure_dh)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal :=
by
  have h := hNew (legacyCodeSetting P prm msg hasOPK kind cc) β
      ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hST, ⟨H, hH⟩,
    ⟨Dom, hRng, hSigRng, hCoins⟩, hPQ, hFresh⟩
      A hβ
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `uakeInitiator_secure_dh`, word for word, obtained from the headline.
-/
theorem uakeInitiator_secure_dh_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal :=
  uakeInitiator_secure_dh_toLegacy @uakeInitiator_secure_dh P prm msg hasOPK kind cc hX hXA hPkFrom
      hSkFrom hCtFrom hCtRef hEncL hDecL hST H hH Dom hRng hSigRng hCoins hPQ A β hβ hFresh

/-- The new statement of `uakeInitiator_secure_dh`, derived from the earlier one. -/
theorem uakeInitiator_secure_dh_fromLegacy (hLegacy : type_of% @uakeInitiator_secure_dh_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hFault : C.DHFaultContracts β)
    (A : C.Adversary) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A :=
by
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.hasOPK C.kind C.consts hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom
      hFault.skFrom hFault.ctFrom hFault.ctRef hFault.encapsTotal hFault.decapsTotal
      hFault.signTotal H hH Dom hRng hSigRng hCoins hFault.pqKeyShape A β hβ hFault.drawsFresh
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @uakeInitiator_secure_dh_toLegacy =
    (type_of% @uakeInitiator_secure_dh →
      type_of% @uakeInitiator_secure_dh_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_dh_fromLegacy =
    (type_of% @uakeInitiator_secure_dh_legacyForm →
      type_of% @uakeInitiator_secure_dh) := rfl

/-- The earlier statement of `uakeInitiator_secure_kem`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_kem_toLegacy (hNew : type_of% @uakeInitiator_secure_kem)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal :=
  hNew (legacyCodeSetting P prm msg hasOPK kind cc) β
      ⟨hX, hXA, hPkFrom, hCtRef, hCtRT, hEncL, hST, ⟨H, hH⟩,
    ⟨Dom, hRng, hSigRng, hCoins⟩, hPQ, hpk, hδ, hFresh⟩
      A hβ hβF

/-- The earlier statement of `uakeInitiator_secure_kem`, word for word, obtained from the headline.
-/
theorem uakeInitiator_secure_kem_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal :=
  uakeInitiator_secure_kem_toLegacy @uakeInitiator_secure_kem P prm msg hasOPK kind cc hX hXA
      hPkFrom hCtRef hCtRT hEncL hST H hH Dom hRng hSigRng hCoins hPQ εpk hpk δ hδ A β hβ hβF hFresh

/-- The new statement of `uakeInitiator_secure_kem`, derived from the earlier one. -/
theorem uakeInitiator_secure_kem_fromLegacy
    (hLegacy : type_of% @uakeInitiator_secure_kem_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hFault : C.KemFaultContracts β ε_kemPub δ_kem)
    (A : C.Adversary) (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A
      + C.faultProb A :=
by
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  exact @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.hasOPK
      C.kind C.consts hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom hFault.ctRef
      hFault.ctRoundTrip hFault.encapsTotal hFault.signTotal H hH Dom hRng hSigRng hCoins
      hFault.pqKeyShape ε_kemPub hFault.pkMaxProb δ_kem hFault.deltaCorrect A β hβ hβF
      hFault.drawsFresh

example : type_of% @uakeInitiator_secure_kem_toLegacy =
    (type_of% @uakeInitiator_secure_kem →
      type_of% @uakeInitiator_secure_kem_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_kem_fromLegacy =
    (type_of% @uakeInitiator_secure_kem_legacyForm →
      type_of% @uakeInitiator_secure_kem) := rfl

/-- The earlier statement of `uakeInitiator_secure_dh_total`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_dh_total_toLegacy (hNew : type_of% @uakeInitiator_secure_dh_total)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') :=
by
  have h := hNew (legacyCodeSetting P prm msg hasOPK kind cc) β
      ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hSha, ⟨H, hH⟩,
    hUuid, ⟨Dom, hRng, hSigRng, hCoins⟩, hFresh, hPQ, hAddr⟩
      A hA hβ
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `uakeInitiator_secure_dh_total`, word for word, obtained from the
headline. -/
theorem uakeInitiator_secure_dh_total_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') :=
  uakeInitiator_secure_dh_total_toLegacy @uakeInitiator_secure_dh_total P prm msg hasOPK kind cc hX
      hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid Dom hRng hSigRng hCoins hPQ
      hAddr A hA β hβ hFresh

/-- The new statement of `uakeInitiator_secure_dh_total`, derived from the earlier one. -/
theorem uakeInitiator_secure_dh_total_fromLegacy
    (hLegacy : type_of% @uakeInitiator_secure_dh_total_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A :=
by
  obtain ⟨H, hH⟩ := hExt.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hExt.rng
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.hasOPK C.kind C.consts hExt.x25519Secret hExt.x25519Agreement hExt.pkFrom hExt.skFrom
      hExt.ctFrom hExt.ctRef hExt.encapsTotal hExt.decapsTotal hExt.sha512 H hH hExt.uuid Dom hRng
      hSigRng hCoins hExt.pqKeyShape hExt.addrFits A hA β hβ hExt.drawsFresh
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @uakeInitiator_secure_dh_total_toLegacy =
    (type_of% @uakeInitiator_secure_dh_total →
      type_of% @uakeInitiator_secure_dh_total_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_dh_total_fromLegacy =
    (type_of% @uakeInitiator_secure_dh_total_legacyForm →
      type_of% @uakeInitiator_secure_dh_total) := rfl

/-- The earlier statement of `uakeInitiator_secure_kem_total`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem uakeInitiator_secure_kem_total_toLegacy (hNew : type_of% @uakeInitiator_secure_kem_total)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') :=
  hNew (legacyCodeSetting P prm msg hasOPK kind cc) β
      ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hSha, ⟨H, hH⟩,
    hUuid, ⟨Dom, hRng, hSigRng, hCoins⟩, hFresh, hPQ, hAddr⟩
      ⟨hCtRT, hpk, hδ⟩ A hA hβ hβF

/-- The earlier statement of `uakeInitiator_secure_kem_total`, word for word, obtained from the
headline. -/
theorem uakeInitiator_secure_kem_total_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') :=
  uakeInitiator_secure_kem_total_toLegacy @uakeInitiator_secure_kem_total P prm msg hasOPK kind cc
      hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hSha H hH hUuid Dom hRng hSigRng
      hCoins hPQ hAddr εpk hpk δ hδ A hA β hβ hβF hFresh

/-- The new statement of `uakeInitiator_secure_kem_total`, derived from the earlier one. -/
theorem uakeInitiator_secure_kem_total_fromLegacy
    (hLegacy : type_of% @uakeInitiator_secure_kem_total_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages)
    (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
by
  obtain ⟨H, hH⟩ := hExt.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hExt.rng
  exact @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.hasOPK
      C.kind C.consts hExt.x25519Secret hExt.x25519Agreement hExt.pkFrom hExt.skFrom hExt.ctFrom
      hExt.ctRef hKem.ctRoundTrip hExt.encapsTotal hExt.decapsTotal hExt.sha512 H hH hExt.uuid Dom
      hRng hSigRng hCoins hExt.pqKeyShape hExt.addrFits ε_kemPub hKem.pkMaxProb δ_kem
      hKem.deltaCorrect A hA β hβ hβF hExt.drawsFresh

example : type_of% @uakeInitiator_secure_kem_total_toLegacy =
    (type_of% @uakeInitiator_secure_kem_total →
      type_of% @uakeInitiator_secure_kem_total_legacyForm) := rfl

example : type_of% @uakeInitiator_secure_kem_total_fromLegacy =
    (type_of% @uakeInitiator_secure_kem_total_legacyForm →
      type_of% @uakeInitiator_secure_kem_total) := rfl

/-- The earlier statement of `pqxdh_secure_dh_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_secure_dh_extracted_toLegacy (hNew : type_of% @pqxdh_secure_dh_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') :=
by
  have h := hNew (legacyCodeSetting P prm msg hasOPK kind cc) β hC A hA hβ
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_secure_dh_extracted`, word for word, obtained from the headline.
-/
theorem pqxdh_secure_dh_extracted_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') :=
  pqxdh_secure_dh_extracted_toLegacy @pqxdh_secure_dh_extracted P prm msg hasOPK kind cc A hA β hβ
      hC

/-- The new statement of `pqxdh_secure_dh_extracted`, derived from the earlier one. -/
theorem pqxdh_secure_dh_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_secure_dh_extracted_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A :=
by
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.hasOPK C.kind C.consts A hA β hβ hExt
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_secure_dh_extracted_toLegacy =
    (type_of% @pqxdh_secure_dh_extracted →
      type_of% @pqxdh_secure_dh_extracted_legacyForm) := rfl

example : type_of% @pqxdh_secure_dh_extracted_fromLegacy =
    (type_of% @pqxdh_secure_dh_extracted_legacyForm →
      type_of% @pqxdh_secure_dh_extracted) := rfl

/-- The earlier statement of `pqxdh_secure_kem_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_secure_kem_extracted_toLegacy (hNew : type_of% @pqxdh_secure_kem_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') :=
  hNew (legacyCodeSetting P prm msg hasOPK kind cc) β hC hKem A hA hβ hβF

/-- The earlier statement of `pqxdh_secure_kem_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_secure_kem_extracted_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') :=
  pqxdh_secure_kem_extracted_toLegacy @pqxdh_secure_kem_extracted P prm msg hasOPK kind cc A hA β hβ
      hβF hC εpk δ hKem

/-- The new statement of `pqxdh_secure_kem_extracted`, derived from the earlier one. -/
theorem pqxdh_secure_kem_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_secure_kem_extracted_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages)
    (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      C.advSig_kem A + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + C.advIndCCA_auth A β + C.advIndCCA_indist A β
           + C.advPRF_auth A β + C.advPRF_indist A β
           + C.advPRF_hit A β + C.sessionKeyHitBound β)
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A :=
  @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.hasOPK C.kind
      C.consts A hA β hβ hβF hExt ε_kemPub δ_kem hKem

example : type_of% @pqxdh_secure_kem_extracted_toLegacy =
    (type_of% @pqxdh_secure_kem_extracted →
      type_of% @pqxdh_secure_kem_extracted_legacyForm) := rfl

example : type_of% @pqxdh_secure_kem_extracted_fromLegacy =
    (type_of% @pqxdh_secure_kem_extracted_legacyForm →
      type_of% @pqxdh_secure_kem_extracted) := rfl

/-- The earlier statement of `pqxdh_secure_dh_eps_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_secure_dh_eps_extracted_toLegacy (hNew : type_of% @pqxdh_secure_dh_eps_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εsig εodh εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenODHAdversary o, genODHAdvantage codeGood B ≤ εodh) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + (β.ch.steps : ℝ) / 2 ^ 250 + 2 * εodh + 2 * εaead :=
by
  intro o hsig hodh haead
  have h := hNew (legacyCodeSetting P prm msg hasOPK kind cc) β hC ⟨hsig, hodh, haead⟩ A hA hβ
  rw [x25519PointBound, mul_one_div] at h
  exact h

/-- The earlier statement of `pqxdh_secure_dh_eps_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_secure_dh_eps_extracted_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εsig εodh εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenODHAdversary o, genODHAdvantage codeGood B ≤ εodh) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + (β.ch.steps : ℝ) / 2 ^ 250 + 2 * εodh + 2 * εaead :=
  pqxdh_secure_dh_eps_extracted_toLegacy @pqxdh_secure_dh_eps_extracted P prm msg hasOPK kind cc A
      hA β hβ hC εsig εodh εaead

/-- The new statement of `pqxdh_secure_dh_eps_extracted`, derived from the earlier one. -/
theorem pqxdh_secure_dh_eps_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_secure_dh_eps_extracted_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    {ε_sig ε_odh ε_aead : ℝ} (hBounds : C.DHGameBounds ε_sig ε_odh ε_aead)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      ε_sig + (β.ch.steps : ℝ) * x25519PointBound + 2 * ε_odh + 2 * ε_aead :=
by
  have h := @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg
      C.hasOPK C.kind C.consts A hA β hβ hExt ε_sig ε_odh ε_aead hBounds.sig hBounds.odh
      hBounds.aead
  rw [x25519PointBound, mul_one_div]
  exact h

example : type_of% @pqxdh_secure_dh_eps_extracted_toLegacy =
    (type_of% @pqxdh_secure_dh_eps_extracted →
      type_of% @pqxdh_secure_dh_eps_extracted_legacyForm) := rfl

example : type_of% @pqxdh_secure_dh_eps_extracted_fromLegacy =
    (type_of% @pqxdh_secure_dh_eps_extracted_legacyForm →
      type_of% @pqxdh_secure_dh_eps_extracted) := rfl

/-- The earlier statement of `pqxdh_secure_kem_eps_extracted`, word for word, derived from the new
statement taken as the hypothesis `hNew`. -/
theorem pqxdh_secure_kem_eps_extracted_toLegacy (hNew : type_of% @pqxdh_secure_kem_eps_extracted)
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ)
    (εsig εkem εkdf εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenCCAAdversary o, genCCAAdvantage keyToSlice B ≤ εkem) →
    (∀ B : GenPRFAdversary o, genPRFAdvantage codeGood keyToSlice B ≤ εkdf) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ) + 2 * εkem + 3 * εkdf + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + 2 * εaead :=
by
  intro o hsig hkem hkdf haead
  exact hNew (legacyCodeSetting P prm msg hasOPK kind cc) β hC hKem ⟨hsig, hkem, hkdf, haead⟩ A hA
      hβ hβF

/-- The earlier statement of `pqxdh_secure_kem_eps_extracted`, word for word, obtained from the
headline. -/
theorem pqxdh_secure_kem_eps_extracted_legacyForm
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ)
    (εsig εkem εkdf εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenCCAAdversary o, genCCAAdvantage keyToSlice B ≤ εkem) →
    (∀ B : GenPRFAdversary o, genPRFAdvantage codeGood keyToSlice B ≤ εkdf) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ) + 2 * εkem + 3 * εkdf + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + 2 * εaead :=
  pqxdh_secure_kem_eps_extracted_toLegacy @pqxdh_secure_kem_eps_extracted P prm msg hasOPK kind cc A
      hA β hβ hβF hC εpk δ hKem εsig εkem εkdf εaead

/-- The new statement of `pqxdh_secure_kem_eps_extracted`, derived from the earlier one. -/
theorem pqxdh_secure_kem_eps_extracted_fromLegacy
    (hLegacy : type_of% @pqxdh_secure_kem_eps_extracted_legacyForm)
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    {ε_sig ε_cca ε_prf ε_aead : ℝ} (hBounds : C.KemGameBounds ε_sig ε_cca ε_prf ε_aead)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages)
    (hβ : A.Within β) (hβF : β.totalRespSteps + 1 < 2 ^ 768) :
    C.advantage A ≤
      ε_sig + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) *
          ((δ_kem : ℝ) + 2 * ε_cca + 3 * ε_prf + C.sessionKeyHitBound β)
      + 2 * ε_aead :=
  @hLegacy C.Rand C.Msg C.C C.IdC C.IdK C.decMsg C.decC C.params C.modelParams C.msg C.hasOPK C.kind
      C.consts A hA β hβ hβF hExt ε_kemPub δ_kem hKem ε_sig ε_cca ε_prf ε_aead hBounds.sig
      hBounds.cca hBounds.prf hBounds.aead

example : type_of% @pqxdh_secure_kem_eps_extracted_toLegacy =
    (type_of% @pqxdh_secure_kem_eps_extracted →
      type_of% @pqxdh_secure_kem_eps_extracted_legacyForm) := rfl

example : type_of% @pqxdh_secure_kem_eps_extracted_fromLegacy =
    (type_of% @pqxdh_secure_kem_eps_extracted_legacyForm →
      type_of% @pqxdh_secure_kem_eps_extracted) := rfl

end Protocols.PQXDH.Faithfulness

/-! ## Axiom guards -/

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_dh_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.UAKE.Faithfulness.uakeInitiator_secure_kem_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_dh_fromLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_toLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_toLegacy

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_legacyForm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_legacyForm

/--
info: 'Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_fromLegacy' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.Faithfulness.pqxdh_secure_kem_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_dh_total_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.uakeInitiator_secure_kem_total_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_dh_eps_extracted_fromLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_toLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_toLegacy

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_legacyForm' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_legacyForm

/--
info: 'Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_fromLegacy' depends on axioms:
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
#print axioms Protocols.PQXDH.Faithfulness.pqxdh_secure_kem_eps_extracted_fromLegacy

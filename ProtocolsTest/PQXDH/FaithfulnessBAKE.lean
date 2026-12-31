/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Security

/-!
# Faithfulness checks for the restated BAKE headlines

`pqxdh_bake_secure_dh` is stated over a setting record, an assumption record, and named bound
terms. This file checks that it says exactly what its earlier statement over explicit binders said:

* `<name>_toLegacy` derives the earlier statement, word for word, from the statement of `<name>`
  taken as a hypothesis; `<name>_fromLegacy` derives the statement of `<name>` from the statement of
  `<name>_legacyForm` taken as a hypothesis. Neither uses `<name>` itself, and `example`s check by
  `rfl` that their types are exactly `type_of% @<name> → type_of% @<name>_legacyForm` and the
  converse.
* `<name>_legacyForm` repeats the earlier signature word for word and is obtained by applying
  `<name>_toLegacy` to `<name>`.
* The `*_unfold` lemmas show by `rfl` that the adversary type, the budget terms, and each named
  bound term of the setting assembled from the earlier binders unfold to the earlier expressions;
  `<name>_rhs_unfold` does the same for the whole right-hand side. The assumption record is a
  structure with two fields, so `assumptions_iff` states a two-way implication instead.
* `#print axioms` guards: `<name>_toLegacy` and `<name>_fromLegacy` use only `propext`,
  `Classical.choice`, and `Quot.sound`, and `<name>_legacyForm` has exactly the axioms of `<name>`,
  whose own guard lives in `BAKEAxioms.lean`.
-/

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

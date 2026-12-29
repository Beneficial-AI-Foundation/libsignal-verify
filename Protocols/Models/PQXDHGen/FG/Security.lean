/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Reductions

/-!
# Fiedler–Günther key indistinguishability of the PQXDH model

This file states the two abstract-model key-indistinguishability theorems for PQXDH
following Fiedler and Günther (*Security Analysis of Signal's PQXDH Handshake*, PKC 2025,
Theorems 5.2 and 5.1), together with zero-`sorry` corollaries upgrading the binding term
from `LEAK-BIND-SS-{CT,PK}` to `LEAK+r-BIND-SS-{CT,PK}` whenever `o.pqKeys` is factored
through explicit key-generation randomness:

* `pqxdh_fg_secure_kem` (Theorem 5.2 shape): authentic-KEM key indistinguishability under
  `cleanPQXDHQ`, with no signature unforgeability term and no Diffie–Hellman hardness term.
* `pqxdh_fg_secure_classic` (Theorem 5.1 shape): classical key indistinguishability under
  `cleanPQXDH`, case-by-case over all six Fig. 9 cases (A–F) with hybrid `min` terms on
  Cases D and E.
* `pqxdh_fg_secure_kem_leakPlusR` and `pqxdh_fg_secure_classic_leakPlusR`: zero-`sorry`
  corollaries rewriting `genLeakBindAdvantage` to `KEMBinding.leakPlusRBindAdvantage` via
  `KEMBinding.leakBindAdvantage_eq_leakPlusR`.

**Stated scope and limits of both model theorems:**
* **Classical adversaries only.** Both bounds quantify over classical oracle computations
  (`OracleComp`). `pqxdh_fg_secure_kem` removes the signature and Diffie–Hellman terms to
  match the standard-model Theorem 5.2 shape for future quantum lifting, but makes no claim
  against quantum adversaries.
* **Initiator-only `Test`.** Both headlines specialise `AKE.FG.Exp` to
  `TestScope.initiatorOnly` (testing the full 96-byte `(root, chain, pqr)` key triple as
  soon as Alice sends, with no synthetic confirmation wrapper). Responder-side key
  indistinguishability and Bob's assurance about Alice are out of scope.
* **No `RevealRand`.** The experiment provides `Send`, `CorruptLTKey`, `CorruptSSKey`,
  `RevealSessKey`, and single-shot `Test` (`β.tests ≤ 1`), and omits `RevealRand`.
  Compromise of ephemeral session randomness or of the production one-time prekey store is
  not modelled.
* **Standard-model ODH on the real KDF.** Theorem 5.1 uses interactive standard-model ODH
  games (`GenODH2`, `GenSlotODH`, `UAKE.GenODH`), `JointAdversary` signatures, `GenINDCCA`,
  and `GenPRF` directly on `o.derive` rather than GapDH and a programmable random oracle.
* **Single identity key reuse.** Each user reuses one Curve25519 long-term key pair for
  both X25519 agreement and XEdDSA signing, reflected in `JointAdversary`,
  `GenSlotODH .dh2 true`, and `GenODH2 true`.
* **Binding term and normalisation.** The headlines state `n`-user `LEAK-BIND-SS-{CT,PK}`
  (padded to arity `max 2 N_KEM`) directly on `o.pqKeys`, matching the absence of
  `RevealRand`, with `*_leakPlusR` upgrades below. Partnering identifiers normalise
  Diffie–Hellman public keys modulo `dhNorm` while keeping raw KEM public keys and
  ciphertexts.
* **Average-case KEM correctness and coupled modes.** Under average-case `KemDeltaCorrect`,
  adaptive choice among `N_KEM` honest keys yields the factor `β.initSends * N_KEM * δ`.
  The experiment models coupled `full`/`reduced` modes with the responder delivery guard
  `w.oneId.isSome = s.opk.isSome` (an experiment restriction rather than a Rust check);
  decoupled four-mode prekey pools are handled in BAKE.
* **Collapsed rejections and query-only reductions.** Step failures are observable as
  `ExecStatus.rejected`, collapsing distinct error variants. The statements give
  query-bounded reduction inequalities with no running-time guarantee, and do not cover
  Double Ratchet, SPQR, wire parsing, or cryptographic deniability.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.FG

noncomputable section

/-- **FG Model Theorem 5.2 shape (authentic KEM keys, classical adversaries only).**

Under `FGThm52Reqs` (with explicit key space `κ`, injective good encoding
`enc : κ → t.Bytes`, normalised DH key unpredictability `ε_ecpk`, KEM public-key
unpredictability `ε_pk`, and finite average-case `KemDeltaCorrect o δ`), for every
classical adversary `A` within budget `β` satisfying `β.tests ≤ 1`, its initiator-side
`cleanPQXDHQ` key-indistinguishability advantage is bounded using only collisions,
average-case KEM correctness, multi-user `LEAK-BIND-SS-{CT,PK}`, `GenINDCCA`, `GenPRF`,
and the hit term `(β.respDelivers + β.initSends) / |κ|`, with no signature or
Diffie–Hellman hardness term. -/
theorem pqxdh_fg_secure_kem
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
           + ssHit) := by
  sorry

/-- **FG Model Theorem 5.1 shape (classical hybrid key indistinguishability, classical
adversaries only).**

Under `FGThm51Reqs` (extending `FGThm52Reqs` with `AliceAgreeUnpredictable o valid ε_dh`),
for every classical adversary `A` within budget `β` satisfying `β.tests ≤ 1`, its
initiator-side `cleanPQXDH` key-indistinguishability advantage is bounded case-by-case
over all six Fig. 9 cases (A–F), with hybrid `min` terms on Cases D and E. -/
theorem pqxdh_fg_secure_classic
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
               + ssHit)) := by
  sorry

/-- Zero-`sorry` upgrade of `pqxdh_fg_secure_kem` replacing `genLeakBindAdvantage` with
`KEMBinding.leakPlusRBindAdvantage` whenever `o.pqKeys = kgen <$> rDist`. -/
theorem pqxdh_fg_secure_kem_leakPlusR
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
           + ssHit) := by
  have h := pqxdh_fg_secure_kem o prm dhNorm valid shape good cipher enc ε_ecpk ε_pk δ hReqs A β
    hβ hTest
  dsimp only at h ⊢
  rw [genLeakBindAdvantage, hfac, KEMBinding.leakBindAdvantage_eq_leakPlusR] at h
  exact h

/-- Zero-`sorry` upgrade of `pqxdh_fg_secure_classic` replacing `genLeakBindAdvantage` with
`KEMBinding.leakPlusRBindAdvantage` whenever `o.pqKeys = kgen <$> rDist`. -/
theorem pqxdh_fg_secure_classic_leakPlusR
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
               + ssHit)) := by
  have h := pqxdh_fg_secure_classic o prm dhNorm valid shape good cipher enc ε_ecpk ε_pk ε_dh δ
    hReqs A β hβ hTest
  dsimp only at h ⊢
  rw [genLeakBindAdvantage, hfac, KEMBinding.leakBindAdvantage_eq_leakPlusR] at h
  exact h

end

end Protocols.Models.PQXDHGen.FG

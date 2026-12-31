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
the Theorem 5.2 shape and a standard-model analogue of the Theorem 5.1 shape). It also states
two corollaries that upgrade the binding term from the indexed `n`-user `LEAK-BIND-SS-{CT,PK}`
game (a local generalization; see `KEMBinding.leakBindExp`) to `LEAK+r-BIND-SS-{CT,PK}` whenever
`o.pqKeys` factors through explicit key-generation randomness (their proof bodies contain no
`sorry`, and they inherit `sorryAx` from the two model theorems):

* `pqxdh_fg_secure_kem` (Theorem 5.2 shape): authentic-KEM key indistinguishability under
  `cleanPQXDHQ`, partitioned into `cleanQCaseESS` and `cleanQCaseEE`, with no signature
  unforgeability term and no Diffie–Hellman hardness term.
* `pqxdh_fg_secure_classic` (standard-model analogue of Theorem 5.1): classical key
  indistinguishability under `cleanPQXDH`, decomposed across the pairwise-disjoint six-case
  partition (`cleanCaseA`–`cleanCaseF`) of the Fig. 9 cases with hybrid `min` terms on
  Cases D and E.
* `pqxdh_fg_secure_kem_leakPlusR` and `pqxdh_fg_secure_classic_leakPlusR`: corollaries that
  rewrite `genLeakBindAdvantage` to `KEMBinding.leakPlusRBindAdvantage` via
  `KEMBinding.leakBindAdvantage_eq_leakPlusR` (no `sorry` in their proof bodies; they inherit
  `sorryAx` from `pqxdh_fg_secure_kem` and `pqxdh_fg_secure_classic`).

**Stated scope and limits of both model theorems:**
* **Classical adversaries only.** Both bounds quantify over classical oracle computations
  (`OracleComp`). `pqxdh_fg_secure_kem` removes the signature and Diffie–Hellman terms to
  match the standard-model Theorem 5.2 shape for future quantum lifting, but makes no claim
  against quantum adversaries.
* **Initiator-only `Test`.** Both headlines specialise `AKE.FG.Exp` to
  `TestScope.initiatorOnly`, testing the full 96-byte `(root, chain, pqr)` key triple as
  soon as Alice sends, with no synthetic confirmation wrapper. Responder-side key
  indistinguishability and Bob's assurance about Alice are out of scope.
* **No `RevealRand`, and the one-time prekey deletion precondition.** The experiment provides
  `Send`, `CorruptLTKey`, `CorruptSSKey`, `RevealSessKey`, and single-shot `Test`
  (`β.tests ≤ 1`), and omits `RevealRand`. Compromise of ephemeral session randomness or of the
  production one-time prekey store is not modelled. A responder's one-time EC and one-time Kyber
  prekeys are fresh per session and no query returns them. Therefore `cleanQ_EE`, and Case F of
  the classical bound (which rests on the signed one-time Kyber prekey), give one-time
  post-quantum forward secrecy only on the premise that a used one-time Kyber prekey cannot be
  recovered. In production, this premise holds only if the application's `KyberPreKeyStore`
  deletes a used one-time Kyber prekey in `mark_kyber_pre_key_used`. The trait asks for that
  deletion but does not enforce it (`rust/protocol/src/storage/traits.rs:128-139`), and the
  reference backend `InMemKyberPreKeyStore` deletes no Kyber prekey
  (`rust/protocol/src/storage/inmem.rs:196-199, 247-264`). Used one-time EC prekeys are removed
  through `remove_pre_key` (`rust/protocol/src/session_management.rs:280-282`).
* **Signed-prekey versus identity-key compromise.** `CorruptSSKey` on Bob's signed EC prekey
  and `CorruptLTKey` on Bob's identity key are separate queries. The responder branch of
  `cleanLTSS` requires only the peer's identity key and Bob's signed prekey to stay uncorrupted.
  Compromise of Bob's identity key alone leaves `DH1 = DH(IK_A, SPK_B)` protected, while
  compromise of his signed prekey alone does not. Both headlines test initiator sessions only,
  so neither states or refutes a key-compromise impersonation property for Bob. In production,
  Bob's signed EC prekey is also his first Double Ratchet key
  (`rust/protocol/src/session.rs:182-183`), so compromise of that key alone lets an active
  adversary impersonate any sender to Bob through the handshake and the first ratchet step. The
  tested key is the 96-byte handshake output before the `WhisperRatchet` step, so that reuse is
  outside these statements.
* **Logical erasure only.** Corruption queries return only stored long-term and semi-static
  keys. Ephemeral keys, used one-time prekeys, and intermediate secrets (Diffie–Hellman outputs,
  the KDF input, and the KEM shared secret) count as erased once used. The Rust code does not
  zeroize these buffers (`rust/protocol/src/pqxdh.rs`, `rust/protocol/src/ratchet/keys.rs`,
  `rust/protocol/src/kem.rs`), so compromise of a running device's memory is outside these
  statements.
* **Standard-model analogue of Fiedler–Günther v2.1 Theorem 5.1.** Fiedler–Günther v2.1
  Theorem 5.1 assumes GapDH, a programmable random-oracle KDF, OW-CCA and
  `LEAK+r-BIND-SS-{CT,PK}` for the KEM, EUF-CMA signatures, and disjoint DH/KEM key
  representations, leaving joint Curve25519 signing/agreement key reuse to future work
  (footnote 12). By contrast, `pqxdh_fg_secure_classic` is a standard-model analogue directly
  on `o.derive`. Interactive one-sided and two-sided ODH games (`GenODH2`, `GenSlotODH`,
  `UAKE.GenODH`), `GenINDCCA`, and `GenPRF` replace GapDH, the programmable random oracle,
  and OW-CCA. The base theorems use the local indexed `n`-user `LEAK-BIND` game (with the
  paper's `LEAK+r` assumption recovered through `*_leakPlusR`). Single identity-key reuse
  (one Curve25519 pair for X25519 agreement and XEdDSA signing) is modelled explicitly through
  `JointAdversary`, `GenSlotODH .dh2 true`, and `GenODH2 true`.
* **Binding term and normalisation.** The headlines state the indexed `n`-user
  `LEAK-BIND-SS-{CT,PK}` advantage `genLeakBindAdvantage` (padded to arity `max 2 N_KEM`)
  directly on `o.pqKeys`, matching the absence of `RevealRand`. This indexed game is a local
  generalization, not the fixed-two-key `LEAK` game of Fiedler–Günther Fig. 5: the reduction
  chooses both key indices among the honest KEM keys and may use one index twice with distinct
  ciphertexts. No result here derives this term from a bound on the fixed-two-key game.
  The `*_leakPlusR` corollaries below replace it, by exact equality, with the `n`-user
  `LEAK+r-BIND-SS-{CT,PK}` game of Fig. 5 (left), which is the binding assumption of
  Fiedler–Günther Theorems 5.1 and 5.2. Partnering identifiers normalise Diffie–Hellman public
  keys modulo `dhNorm` while keeping raw KEM public keys and ciphertexts.
* **Average-case KEM correctness and coupled modes.** Under average-case `KemDeltaCorrect`,
  adaptive choice among `N_KEM` honest keys yields the factor `β.initSends * N_KEM * δ`.
  The experiment models coupled `full`/`reduced` modes with the responder delivery guard
  `w.oneId.isSome = s.opk.isSome` (an experiment restriction rather than a Rust check).
  Decoupled four-mode prekey pools appear in the BAKE model, which has no corruption query, so
  no statement gives the separate forward-secrecy guarantees of the four modes.
* **Collapsed rejections and query-only reductions.** Step failures are observable as
  `ExecStatus.rejected`, collapsing distinct error variants. The inequalities themselves state no
  query or running-time bound on the named reductions. Separate statements in `Reductions.lean`
  (the `*_within` lemmas, such as `fgCcaRed52_ESS_within` and `fgPrfRed52_EE_within`, with
  deferred proofs) bound the queries of the IND-CCA and PRF reductions under `A.Within β`. No
  statement gives a running-time guarantee, and none covers Double Ratchet, SPQR, wire parsing, or
  cryptographic deniability.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.FG

noncomputable section

/-! ## Bound terms of the FG key-indistinguishability bounds

The definitions below name the quantities of the local classical adaptations of Fiedler–Günther
Theorems 5.2 and 5.1, for a setting `S`, an adversary `A`, and a budget `β`. In the authentic-KEM
bound, the adaptation differs from the paper's displayed Theorem 5.2 bound in several respects:
* the binding term is the indexed `n`-user `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys
  rather than `LEAK+r` (recovered by `pqxdh_fg_secure_kem_leakPlusR`);
* KEM public-key collisions use the quadratic bound `N_KEM² · ε_kemPub` instead of the paper's
  `γ_coll(n_p · n_ss + n_s)`;
* KEM decapsulation error scales as `q_init · N_KEM · δ_kem` under average-case correctness instead
  of `n_s · δ_corr`;
* the semi-static multiplicity `n_p · n_ep · q_init` guesses the responder party as well as the
  batch and initiator session, and the ephemeral multiplicity splits the session budget as
  `q_init · q_resp`;
* each KEM case adds `sharedSecretHitBound` (`p_hit`) for unrelated derivations hitting the shared
  secret. -/

section BoundTerms

attribute [local instance] FGSetting.decPub FGSetting.decPK FGSetting.decCT FGSetting.decBytes
  FGSetting.decKey FGSetting.decDHNorm FGSetting.sampleKey FGSetting.sampleKeySpace
  FGSetting.fintypeKeySpace

/-- Upper bound, under budget `β`, on the number of honest Diffie–Hellman public keys (`N_DH`):
`n_p + n_p · n_ep + β.initSends + β.respCreates`. -/
def FGSetting.numDHKeys (S : FGSetting) (β : AKE.FG.Budget) : ℕ :=
  fgNumDH S.numParties S.numEpochs β

/-- Upper bound, under budget `β`, on the number of honest KEM public keys (`N_KEM`):
`n_p · n_ep + β.respCreates`. -/
def FGSetting.numKemKeys (S : FGSetting) (β : AKE.FG.Budget) : ℕ :=
  fgNumKEM S.numParties S.numEpochs β

/-- Upper bound on the probability that an unrelated key derivation hits a uniform KEM shared
secret (`p_hit`): `(β.respDelivers + β.initSends) / |S.KeySpace|`, which may exceed `1`. -/
def FGSetting.sharedSecretHitBound (S : FGSetting) (β : AKE.FG.Budget) : ℝ :=
  (β.respDelivers + β.initSends : ℝ) / (Fintype.card S.KeySpace : ℝ)

/-- Initiator-only key-indistinguishability advantage of `A` when the tested session's KEM
prekey is honest (`cleanPQXDHQ`). -/
def FGSetting.kemAdvantage (S : FGSetting) (A : S.Adversary) : ℝ :=
  AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHQ
    (fgModelScheme S.ops S.params S.dhNorm S.numEpochs) A

/-- Indexed `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` honest KEM keys (`Adv_bind`), a
local generalization of the fixed-two-key game. -/
def FGSetting.advKemBind (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  genLeakBindAdvantage S.ops (max 2 (S.numKemKeys β)) (fgBindRed52 S.ops S.params S.dhNorm A β)

/-- KEM IND-CCA advantage for a tested session with a semi-static KEM key (`Adv_cca,semi`). -/
def FGSetting.advIndCCA_semiStatic (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genCCAAdvantage S.encodeSS (fgCcaRed52_ESS S.ops S.params S.dhNorm A β)

/-- KDF PRF advantage for a tested session with a semi-static KEM key (`Adv_prf,semi`). -/
def FGSetting.advPRF_semiStatic (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genPRFAdvantage S.goodBytes S.encodeSS (fgPrfRed52_ESS S.ops S.params S.dhNorm A β)

/-- KEM IND-CCA advantage for a tested session with a one-time KEM key (`Adv_cca,eph`). -/
def FGSetting.advIndCCA_ephemeral (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genCCAAdvantage S.encodeSS (fgCcaRed52_EE S.ops S.params S.dhNorm A β)

/-- KDF PRF advantage for a tested session with a one-time KEM key (`Adv_prf,eph`). -/
def FGSetting.advPRF_ephemeral (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genPRFAdvantage S.goodBytes S.encodeSS (fgPrfRed52_EE S.ops S.params S.dhNorm A β)

end BoundTerms

/-- Initiator key-indistinguishability bound (`|Pr[Exp = true] - 1/2|`) with an honest KEM
prekey in the abstract model (classical adversaries only; Fiedler–Günther, Theorem 5.2 shape):
  `Adv(A) ≤ N_DH² · ε_dhPub + N_KEM² · ε_kemPub + q_init · N_KEM · δ_kem + Adv_bind`
          `+ n_p · n_ep · q_init · (Adv_cca,semi + Adv_prf,semi + p_hit)`
          `+ q_init · q_resp · (Adv_cca,eph + Adv_prf,eph + p_hit)`
Here `n_p` and `n_ep` count parties and semi-static batches, `q_init = β.initSends`,
`q_resp = β.respCreates`, `N_DH` and `N_KEM` bound honest keys under `β`, `δ_kem` upper-bounds
average KEM error, `p_hit = (β.respDelivers + q_init) / |S.KeySpace|`, and `Adv_bind` is
indexed `max 2 N_KEM`-key `LEAK-BIND-SS-{CT,PK}`. Each `Adv_*` is an explicit reduction from `A`
with no query or running-time bound in this theorem; see the module docstring for all limits. -/
theorem pqxdh_fg_secure_kem
    (S : FGSetting) {ε_dhPub ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGKemAssumptions S ε_dhPub ε_kemPub δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.kemAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBind A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β) := by
  sorry

/-- **FG Model Theorem 5.1 analogue (classical hybrid key indistinguishability, classical
adversaries only).**

Under `FGThm51Reqs` (extending `FGThm52Reqs` with `AliceAgreeUnpredictable o valid ε_dh`),
for every classical adversary `A` within budget `β` satisfying `β.tests ≤ 1`, its
initiator-side `cleanPQXDH` key-indistinguishability advantage is bounded across the
pairwise-disjoint six-case partition (`cleanCaseA`–`cleanCaseF`) of the Fig. 9 clean
predicates, with hybrid `min` terms on Cases D and E, using standard-model ODH,
`GenINDCCA`, `GenPRF`, and joint-signing-key assumptions rather than GapDH, a programmable
random oracle, and OW-CCA. The binding term is the indexed `n`-user `LEAK-BIND-SS-{CT,PK}`
advantage `genLeakBindAdvantage`, a local generalization of the fixed-two-key game. -/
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

/-- Upgrade of `pqxdh_fg_secure_kem` (proof body without `sorry`; inherits `sorryAx` from
`pqxdh_fg_secure_kem`) replacing `genLeakBindAdvantage` with `KEMBinding.leakPlusRBindAdvantage`
whenever `o.pqKeys = kgen <$> rDist`. -/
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
  have h := pqxdh_fg_secure_kem
    { t := t, DHNorm := DHNorm, KeySpace := κ, numParties := n_p, numEpochs := n_ss, ops := o,
      params := prm, dhNorm := dhNorm, validEC := valid, validPQ := shape, goodBytes := good,
      validCT := cipher, encodeSS := enc } hReqs A β hβ hTest
  dsimp only [FGSetting.advKemBind, FGSetting.numKemKeys] at h
  rw [genLeakBindAdvantage, hfac, KEMBinding.leakBindAdvantage_eq_leakPlusR] at h
  exact h

/-- Upgrade of `pqxdh_fg_secure_classic` (proof body without `sorry`; inherits `sorryAx` from
`pqxdh_fg_secure_classic`) replacing `genLeakBindAdvantage` with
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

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

All four are stated over an `FGSetting` `S`, with the assumption records `FGKemAssumptions` and
`FGHybridAssumptions`, named bound terms on `S` (defined below), and, for the two corollaries, a
`KemKeygenFactor S` that records the factorisation `S.ops.pqKeys = keygen <$> dist`.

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

/-- `LEAK+r-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys for the authentic-KEM bound
(`Adv_bind+r`), under randomness factorisation `F`. -/
def FGSetting.advKemBindLeakPlusR (S : FGSetting) (F : KemKeygenFactor S)
    (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  KEMBinding.leakPlusRBindAdvantage F.dist F.keygen
    (fun sk ct => (S.ops.decaps sk ct).toOption) (max 2 (S.numKemKeys β))
    (KEMBinding.leakPlusROfLeak (max 2 (S.numKemKeys β))
      (fgBindRed52 S.ops S.params S.dhNorm A β))

/-! ### Bound terms of the classical hybrid bound

The classical hybrid bound splits the tested session into six disjoint cases, named after the
key pair that protects it: the long-term and semi-static keys (`ltSemiStatic`, `DH1`), the
ephemeral and long-term keys (`ephLT`, `DH2`), the ephemeral and semi-static keys in full and in
reduced mode (`ephSemiStaticFull`, `ephSemiStaticReduced`, `DH3`), a partnered ephemeral pair
(`ephPeer`, `DH4` or the one-time KEM key), and a signed one-time KEM key (`ephSigned`). -/

/-- Initiator-only key-indistinguishability advantage of `A` when the tested session meets the
classical clean predicate `cleanPQXDH`. -/
def FGSetting.hybridAdvantage (S : FGSetting) (A : S.Adversary) : ℝ :=
  AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
    (fgModelScheme S.ops S.params S.dhNorm S.numEpochs) A

/-- Upper bound on the probability that an unrelated key derivation hits the tested
Diffie–Hellman agreement value (`p_dh`): `(β.respDelivers + β.initSends) · ε_dhAgree`, which may
exceed `1`. -/
def FGSetting.dhAgreeHitBound (_S : FGSetting) (β : AKE.FG.Budget) (ε_dhAgree : ℝ) : ℝ :=
  (β.respDelivers + β.initSends : ℝ) * ε_dhAgree

/-- Indexed `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys for the classical-hybrid
bound (`Adv_bind`). -/
def FGSetting.advKemBind_hybrid (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  genLeakBindAdvantage S.ops (max 2 (S.numKemKeys β)) (fgBindRed51 S.ops S.params S.dhNorm A β)

/-- `LEAK+r-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys for the classical-hybrid bound
(`Adv_bind+r`), under randomness factorisation `F`. -/
def FGSetting.advKemBindLeakPlusR_hybrid (S : FGSetting) (F : KemKeygenFactor S)
    (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  KEMBinding.leakPlusRBindAdvantage F.dist F.keygen
    (fun sk ct => (S.ops.decaps sk ct).toOption) (max 2 (S.numKemKeys β))
    (KEMBinding.leakPlusROfLeak (max 2 (S.numKemKeys β))
      (fgBindRed51 S.ops S.params S.dhNorm A β))

/-- Joint signature unforgeability advantage, long-term and semi-static case
(`Adv_sig,LTSS`). -/
def FGSetting.advSig_ltSemiStatic (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  (fgSigRed_LTSS S.ops S.params S.dhNorm A β).advantage.toReal

/-- Two-sided oracle Diffie–Hellman advantage on `DH1`, long-term and semi-static case
(`Adv_odh2,LTSS`). -/
def FGSetting.advODH2_ltSemiStatic (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  genODH2Advantage true S.goodBytes (fgOdh2Red_LTSS S.ops S.params S.dhNorm A β)

/-- One-sided oracle Diffie–Hellman advantage on `DH2` with a signing oracle, ephemeral and
long-term case (`Adv_odh,ELT`). -/
def FGSetting.advSlotODH_ephLT (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  genSlotODHAdvantage .dh2 true S.goodBytes (fgOdhRed_ELT S.ops S.params S.dhNorm A β)

/-- Joint signature unforgeability advantage, ephemeral and semi-static case in full mode
(`Adv_sig,ESS-f`). -/
def FGSetting.advSig_ephSemiStaticFull (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  (fgSigRed_ESS_full S.ops S.params S.dhNorm A β).advantage.toReal

/-- Oracle Diffie–Hellman advantage on `DH3`, ephemeral and semi-static case in full mode
(`Adv_odh,ESS-f`). -/
def FGSetting.advODH_ephSemiStaticFull (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  UAKE.genODHAdvantage S.goodBytes (fgOdhRed_ESS_full S.ops S.params S.dhNorm A β)

/-- Joint signature unforgeability advantage, ephemeral and semi-static case in reduced mode
(`Adv_sig,ESS-r`). -/
def FGSetting.advSig_ephSemiStaticReduced (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  (fgSigRed_ESS_red S.ops S.params S.dhNorm A β).advantage.toReal

/-- Oracle Diffie–Hellman advantage on `DH3`, ephemeral and semi-static case in reduced mode
(`Adv_odh,ESS-r`). -/
def FGSetting.advODH_ephSemiStaticReduced (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  UAKE.genODHAdvantage S.goodBytes (fgOdhRed_ESS_red S.ops S.params S.dhNorm A β)

/-- KEM IND-CCA advantage on the semi-static KEM key, ephemeral and semi-static case in reduced
mode (`Adv_cca,ESS-r`). -/
def FGSetting.advIndCCA_semiStaticReduced (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  UAKE.genCCAAdvantage S.encodeSS (fgCcaRed_ESS_red S.ops S.params S.dhNorm A β)

/-- KDF PRF advantage on the semi-static KEM key, ephemeral and semi-static case in reduced mode
(`Adv_prf,ESS-r`). -/
def FGSetting.advPRF_semiStaticReduced (S : FGSetting) (A : S.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  UAKE.genPRFAdvantage S.goodBytes S.encodeSS (fgPrfRed_ESS_red S.ops S.params S.dhNorm A β)

/-- One-sided oracle Diffie–Hellman advantage on `DH4`, partnered ephemeral case
(`Adv_odh,EE-p`). -/
def FGSetting.advSlotODH_ephPeer (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  genSlotODHAdvantage .dh4 false S.goodBytes (fgOdhRed_EE_peer S.ops S.params S.dhNorm A β)

/-- KEM IND-CCA advantage on the one-time KEM key, partnered ephemeral case (`Adv_cca,EE-p`). -/
def FGSetting.advIndCCA_ephPeer (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genCCAAdvantage S.encodeSS (fgCcaRed_EE_peer S.ops S.params S.dhNorm A β)

/-- KDF PRF advantage on the one-time KEM key, partnered ephemeral case (`Adv_prf,EE-p`). -/
def FGSetting.advPRF_ephPeer (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genPRFAdvantage S.goodBytes S.encodeSS (fgPrfRed_EE_peer S.ops S.params S.dhNorm A β)

/-- Joint signature unforgeability advantage, signed one-time KEM key case (`Adv_sig,EE-s`). -/
def FGSetting.advSig_ephSigned (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  (fgSigRed_EE_sig S.ops S.params S.dhNorm A β).advantage.toReal

/-- KEM IND-CCA advantage, signed one-time KEM key case (`Adv_cca,EE-s`). -/
def FGSetting.advIndCCA_ephSigned (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genCCAAdvantage S.encodeSS (fgCcaRed_EE_sig S.ops S.params S.dhNorm A β)

/-- KDF PRF advantage, signed one-time KEM key case (`Adv_prf,EE-s`). -/
def FGSetting.advPRF_ephSigned (S : FGSetting) (A : S.Adversary) (β : AKE.FG.Budget) : ℝ :=
  UAKE.genPRFAdvantage S.goodBytes S.encodeSS (fgPrfRed_EE_sig S.ops S.params S.dhNorm A β)

end BoundTerms

/-- Initiator key-indistinguishability bound (`|Pr[Exp = true] - 1/2|`) with an honest KEM
prekey in the abstract model (classical adversaries only; Fiedler–Günther, Theorem 5.2 shape):
  `Adv(A) ≤ N_DH²·ε_dhPub + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind`
  `  + n_p·n_ep·q_i·(Adv_cca,semi+Adv_prf,semi+p_hit) + q_i·q_r·(Adv_cca,eph+Adv_prf,eph+p_hit)`
Here `n_p`, `n_ep` count parties and batches, `q_i = β.initSends`, `q_r = β.respCreates`,
`N_DH`/`N_KEM` cap honest keys, `ε_dhPub`/`ε_kemPub` bound public-key collisions, `δ_kem < ∞` (by
`h`) upper-bounds average KEM error, `p_hit = (β.respDelivers + q_i) / |S.KeySpace|`, and
`Adv_bind` is `max(2, N_KEM)`-key `LEAK-BIND-SS-{CT,PK}`. Explicit reductions from `A` (no query
or runtime bound here); single `Test`, no `RevealRand`, see the module docstring for all limits. -/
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

/-- DH/KEM-hybrid initiator key-indistinguishability bound (`|Pr[Exp = true] - 1/2|`) in the
abstract model across six clean cases (classical adversaries only; Fiedler–Günther, Thm. 5.1):
  `Adv(A) ≤ N_DH²·ε_dhPub + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind + n_p·(Sig₁+n_p·c_s·DH₁)`
  `+n_p·q_i·DH₂+n_p·(Sig₃+c_s·DH₃)+n_p·(Sig₄+c_s·min(DH₃',K_r))+c_e·min(DH₄,K_e)+n_p·(Sig₆+c_e·K_s)`
Here `n_p`, `n_ep`, `q_i = β.initSends`, `q_r = β.respCreates`, `c_s = n_ep·q_i`, `c_e = q_i·q_r`,
`N_DH`, `N_KEM` give counts; `DH₁`–`DH₄` add 2-sided `ODH2`, 1-sided `SlotODH`, or `ODH` to
`p_dh = (β.respDelivers + q_i)·ε_dhAgree`; `K_r`, `K_e`, `K_s` are `CCA + PRF + p_hit`
(`p_hit = (β.respDelivers + q_i)/|S.KeySpace|`); `δ_kem < ∞` by `h`, `Adv_bind` is `max(2, N_KEM)`-
key `LEAK-BIND`. Standard-model reductions from `A` (no query or runtime bound here); single `Test`,
no `RevealRand`, see the module docstring for all scope limits. -/
theorem pqxdh_fg_secure_classic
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
               + S.sharedSecretHitBound β)) := by
  sorry

/-- Same bound as `pqxdh_fg_secure_kem` (honest KEM prekey, `|Pr[Exp = true] - 1/2|`, classical
adversaries only; Fiedler–Günther, Thm. 5.2 shape), replacing `Adv_bind` with `Adv_bind+r`:
  `Adv(A) ≤ N_DH²·ε_dhPub + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind+r`
  `  + n_p·n_ep·q_i·(Adv_cca,semi+Adv_prf,semi+p_hit) + q_i·q_r·(Adv_cca,eph+Adv_prf,eph+p_hit)`
Here `F` factors `S.ops.pqKeys` as deterministic `F.keygen` over coins from `F.dist`, so
`Adv_bind+r` gives the `max(2, N_KEM)`-key `LEAK+r-BIND-SS-{CT,PK}` binding adversary the keygen
coins (a stronger binding assumption). Counts `n_p`, `n_ep`, `q_i = β.initSends`,
`q_r = β.respCreates`, `N_DH`, `N_KEM`, `δ_kem < ∞` (by `h`), and `p_hit = (β.respDelivers + q_i)`
`/ |S.KeySpace|` match `pqxdh_fg_secure_kem`. Single `Test`, no `RevealRand`, no query or runtime
bound in this theorem; see the module docstring for all scope limits. -/
theorem pqxdh_fg_secure_kem_leakPlusR
    (S : FGSetting) (F : KemKeygenFactor S) {ε_dhPub ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : FGKemAssumptions S ε_dhPub ε_kemPub δ_kem)
    (A : S.Adversary) (β : AKE.FG.Budget) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    S.kemAdvantage A ≤
      (S.numDHKeys β : ℝ) ^ 2 * ε_dhPub + (S.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * S.numKemKeys β : ℝ) * δ_kem.toReal + S.advKemBindLeakPlusR F A β
      + (S.numParties * S.numEpochs * β.initSends : ℝ) *
          (S.advIndCCA_semiStatic A β + S.advPRF_semiStatic A β + S.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (S.advIndCCA_ephemeral A β + S.advPRF_ephemeral A β + S.sharedSecretHitBound β) := by
  have hk := pqxdh_fg_secure_kem S h A β hβ hTest
  let _ := S.decPK
  let _ := S.decCT
  let _ := S.decBytes
  dsimp only [FGSetting.advKemBind, FGSetting.numKemKeys] at hk
  rw [genLeakBindAdvantage, F.factors, KEMBinding.leakBindAdvantage_eq_leakPlusR] at hk
  exact hk

/-- Same DH/KEM-hybrid bound as `pqxdh_fg_secure_classic` (`|Pr[Exp = true] - 1/2|`, classical
adversaries only; Fiedler–Günther, Thm. 5.1 shape), replacing `Adv_bind` with `Adv_bind+r`:
  `Adv(A) ≤ N_DH²·ε_dhPub + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind+r + n_p·(Sig₁+n_p·c_s·DH₁)`
  `+n_p·q_i·DH₂+n_p·(Sig₃+c_s·DH₃)+n_p·(Sig₄+c_s·min(DH₃',K_r))+c_e·min(DH₄,K_e)+n_p·(Sig₆+c_e·K_s)`
Here `F` factors `S.ops.pqKeys` as deterministic `F.keygen` over coins from `F.dist`, giving the
`max(2, N_KEM)`-key `LEAK+r-BIND-SS-{CT,PK}` adversary the keygen coins (stronger binding).
Counts `n_p`, `n_ep`, `q_i = β.initSends`, `q_r = β.respCreates`, `c_s = n_ep·q_i`, `c_e = q_i·q_r`,
`N_DH`, `N_KEM`, `p_dh = (β.respDelivers + q_i)·ε_dhAgree`, `p_hit = (β.respDelivers + q_i) /`
`|S.KeySpace|`, `δ_kem < ∞` (by `h`), and the six case terms match `pqxdh_fg_secure_classic`.
Single `Test`, no `RevealRand`, no query or runtime bound here; see module docstring for limits. -/
theorem pqxdh_fg_secure_classic_leakPlusR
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
               + S.sharedSecretHitBound β)) := by
  have hc := pqxdh_fg_secure_classic S h A β hβ hTest
  let _ := S.decPK
  let _ := S.decCT
  let _ := S.decBytes
  dsimp only [FGSetting.advKemBind_hybrid, FGSetting.numKemKeys] at hc
  rw [genLeakBindAdvantage, F.factors, KEMBinding.leakBindAdvantage_eq_leakPlusR] at hc
  exact hc

end

end Protocols.Models.PQXDHGen.FG

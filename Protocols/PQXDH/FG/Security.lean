/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Security
import Protocols.PQXDH.FG.Bridge
import Protocols.PQXDH.FG.GenFresh

/-!
# Code-side Fiedler–Günther key-indistinguishability corollaries for extracted PQXDH

This file assembles the four code-side key-indistinguishability corollaries, following Fiedler
and Günther (*Security Analysis of Signal's PQXDH Handshake*, PKC 2025), for the extracted PQXDH
caller steps `Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep`
at `EntryPoints.extracted`. The proof bodies in this file contain no `sorry`; they inherit
`sorryAx` from the deferred model-side FG theorems and the code-side bridge and no-lost-mass
lemmas:

* `pqxdh_fg_secure_kem_code` (Theorem 5.2 shape, fault form): bounds `fgCodeAdvantage` under
  `cleanPQXDHQ` with an additive fault probability `(rustRuntime.prFail (fgCodeExp ...)).toReal`,
  requiring only `FGFaultContracts` (which omits `SignatureContracts`, `UuidTryParseTotal`, and
  `AddressFitsInMemory`) and `FGExtractedKEMContracts`.
* `pqxdh_fg_secure_kem_extracted` (Theorem 5.2 shape, no-fault form): drops the `Pr[⊥]` term
  using `fgCodeExp_noLostMass` under `FGExtractedContracts`, `FGExtractedKEMContracts`, and
  `A.SendsFittingFGMessages`. It is stated over an `FGCodeSetting` `C`. The named bound terms
  `C.numDHKeys`, `C.numKemKeys`, `C.advKemBind`, `C.advIndCCA_*`, and `C.advPRF_*` delegate to
  the model-side terms on `C.toModelSetting`. `C.sharedSecretHitBound` divides by `2 ^ 256`
  directly, which equals the model term on `C.toModelSetting` because `Fintype.card Key = 2 ^ 256`.
* `pqxdh_fg_secure_classic_code` (Theorem 5.1 shape, fault form): bounds `fgCodeAdvantage`
  under `cleanPQXDH` over all six Fig. 9 cases (A–F) with hybrid `min` terms on Cases D and E,
  retaining `+ Pr[⊥]`.
* `pqxdh_fg_secure_classic_extracted` (Theorem 5.1 shape, no-fault form): drops the `Pr[⊥]`
  term using `fgCodeExp_noLostMass`.

## Scope and limits

* **Classical adversaries only.** All four corollaries quantify over classical oracle
  computations (`OracleComp`). The Theorem 5.2 shape (`*_kem_*`) drops signature and
  Diffie–Hellman terms to match the standard-model structure for future quantum lifting, but
  makes no claim against quantum adversaries or quantum oracles.
* **Initiator-only `Test` and no AEAD wrapper.** The experiment tests the full 96-byte
  handshake triple `(root, chain, pqr)` upon Alice's send (`TestScope.initiatorOnly`) with no
  synthetic confirmation wrapper. Responder-side key indistinguishability is out of scope.
* **No `RevealRand`, and the one-time prekey deletion precondition.** The oracle interface
  provides `Send`, `CorruptLTKey`, `CorruptSSKey`, `RevealSessKey`, and single-shot `Test`
  (`β.tests ≤ 1`), omitting `RevealRand` and compromise of ephemeral randomness or the
  production one-time prekey store. The one-time post-quantum guarantee of `cleanQ_EE` applies
  to production only when the application's `KyberPreKeyStore` deletes a used one-time Kyber
  prekey in `mark_kyber_pre_key_used`. The trait does not enforce this, and
  `InMemKyberPreKeyStore` deletes no Kyber prekey.
* **Signed-prekey versus identity-key compromise.** `CorruptSSKey` on Bob's signed EC prekey
  and `CorruptLTKey` on his identity key are separate queries, and `cleanLTSS` treats them
  differently (see `Protocols/Models/PQXDHGen/FG/Security.lean`). No corollary states a
  key-compromise impersonation property for Bob: tests are initiator-only, and production's
  reuse of Bob's signed EC prekey as his first Double Ratchet key
  (`rust/protocol/src/session.rs:182-183`) occurs after the tested handshake output.
* **Coupled modes and experiment guard.** `fgSim` enforces `w.oneId.isSome = s.opk.isSome` on
  responder delivery (an experiment restriction rather than a Rust check) so `full` and
  `reduced` modes stay coupled. Decoupled four-mode prekey pools appear in the BAKE model,
  which has no corruption query, so no statement gives the separate forward-secrecy guarantees
  of the four modes.
* **Extraction-boundary contracts and idealised generator.** The corollaries rely on
  extraction-boundary contracts: on outside crates (`x25519-dalek`, `libcrux-ml-kem`, and on
  `_extracted`, `UuidTryParseTotal`) and on the opaque libsignal adapters (`Sha512PartsTotal` on
  `curve25519::sha512_parts` over `sha2`, and total HKDF on `crypto::hkdf_sha256` over `hkdf`),
  together with the idealised OS generator contract
  `CoinsDrawsFresh P.toParams (max 1 β.initSends)` and the idealised KEM key generator
  `P.pqKeygen`. XEdDSA totality is discharged through `Protocols/PQXDH/XEdDSA.lean`.
* **Input-domain premises.** The `_extracted` corollaries require `AddressFitsInMemory` for
  every user address and `A.SendsFittingFGMessages` (submitted Kyber public keys below
  `Usize.max` bytes to leave room for the 1-byte serialization tag; this does not model Rust's
  stricter `isize::MAX` allocation limit, while production Kyber decoding enforces fixed key
  lengths).
* **Indexed binding term.** All four bounds carry `genLeakBindAdvantage`, the indexed `n`-user
  `LEAK-BIND-SS-{CT,PK}` advantage on the code KEM key generator. This game is a local
  generalization of the fixed-two-key `LEAK` game of Fiedler–Günther Fig. 5 in which the
  adversary chooses both key indices, possibly equal; see `KEMBinding.leakBindExp`.
* **No running-time claims or outer protocol coverage.** The bounds are query-bounded
  reduction inequalities whose computational advantage terms are unquantified. Double Ratchet,
  SPQR, wire parsing, timing side channels, error distinctions beyond `.accepted`/`.rejected`,
  and deniability are out of scope.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops)
open Protocols.Models.PQXDHGen.FG (FGModelParams FGEnv FGSession FGAdversary fgModelScheme
  cleanPQXDH cleanPQXDHQ
  fgNumDH fgNumKEM genLeakBindAdvantage genSlotODHAdvantage genODH2Advantage
  fgBindRed52 fgCcaRed52_ESS fgPrfRed52_ESS fgCcaRed52_EE fgPrfRed52_EE
  fgBindRed51 fgSigRed_LTSS fgOdh2Red_LTSS fgOdhRed_ELT fgSigRed_ESS_full fgOdhRed_ESS_full
  fgSigRed_ESS_red fgOdhRed_ESS_red fgCcaRed_ESS_red fgPrfRed_ESS_red
  fgOdhRed_EE_peer fgCcaRed_EE_peer fgPrfRed_EE_peer
  fgSigRed_EE_sig fgCcaRed_EE_sig fgPrfRed_EE_sig
  pqxdh_fg_secure_kem pqxdh_fg_secure_classic)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Helper combining `fgCodeExp_refines_threaded`, `fgThreadedStoreExp_eq_dropReplays`,
`fgGenRed_eq_threaded`, `fgGenRed_eq_fresh`, and `fgGenFreshAdvantage_eq_zero` to reduce
`fgCodeAdvantage` to the abstract model advantage plus `Pr[⊥]`. -/
private theorem fgCodeAdvantage_le_model {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p) (scope : AKE.FG.TestScope)
    (clean : ∀ {η : Type},
      AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss η)
        (FGSession codeTypes (Option (Slice U8)) n_p n_ss η))
    (hClean : CleanObsOnly clean)
    (A : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β)
    (hC : FGFaultContracts P (max 1 β.initSends)) :
    fgCodeAdvantage P prm cc scope clean A ≤
      AKE.FG.advantage ProbCompRuntime.probComp scope clean
        (fgModelScheme (codeOps P.toParams.withCodeKeygen) prm codeDHNorm n_ss)
        (fgDropReplays A)
      + (rustRuntime.prFail (fgCodeExp P prm cc scope clean A)).toReal := by
  have h₀ := refines_abs_sub_half _ _
    (fgCodeExp_refines_threaded P prm cc scope clean hClean hC.x25519Secret hC.pqKeyShape A)
  rw [fgThreadedStoreExp_eq_dropReplays P prm scope clean hClean A] at h₀
  let A' := fgDropReplays A
  have h_thr := fgGenRed_eq_threaded P prm scope clean A'
  have h_fr := fgGenRed_eq_fresh P prm scope clean A'
  let pe := AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift scope clean
    (fgModelScheme (codeOps P.toParams.withCodeKeygen) prm codeDHNorm n_ss) A'
  have h₁ : |(Pr{let b ← fgThreadedExp P prm scope clean A'}[b = true]).toReal - 1 / 2| ≤
      |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| +
        genFreshAdvantage P.toParams (fgGenRed P prm scope clean A') := by
    rw [h_thr, h_fr, genFreshAdvantage]
    let g := fgGenRed P prm scope clean A'
    have htri := abs_sub_abs_le_abs_sub
      ((Pr{let b ← GenFreshExp P.toParams g true}[b = true]).toReal - 1 / 2)
      ((Pr{let b ← GenFreshExp P.toParams g false}[b = true]).toReal - 1 / 2)
    have heq :
        ((Pr{let b ← GenFreshExp P.toParams g true}[b = true]).toReal - 1 / 2) -
        ((Pr{let b ← GenFreshExp P.toParams g false}[b = true]).toReal - 1 / 2) =
        (Pr{let b ← GenFreshExp P.toParams g true}[b = true]).toReal -
        (Pr{let b ← GenFreshExp P.toParams g false}[b = true]).toReal := by
      ring
    rw [heq] at htri
    linarith
  have hg0 := fgGenFreshAdvantage_eq_zero P prm scope clean
    hC.x25519Secret hC.pkFrom hC.encapsTotal hC.ctRef A' β
    (fgDropReplays_within A β hβ) hC.drawsFresh
  rw [hg0, add_zero] at h₁
  have hpe : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| =
      AKE.FG.advantage ProbCompRuntime.probComp scope clean
        (fgModelScheme (codeOps P.toParams.withCodeKeygen) prm codeDHNorm n_ss) A' := by
    unfold AKE.FG.advantage
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  have h₀' : fgCodeAdvantage P prm cc scope clean A ≤
      |(Pr{let b ← fgThreadedExp P prm scope clean A'}[b = true]).toReal - 1 / 2| +
        (rustRuntime.prFail (fgCodeExp P prm cc scope clean A)).toReal := h₀
  rw [hpe] at h₁
  linarith

/-! ## The abstract model setting of the extracted code -/

/-- The abstract `FGSetting` matching a code-side setting: `codeTypes`, the code operations
`codeOps C.params.toParams.withCodeKeygen`, `codeDHNorm`, the code predicates, and the
shared-secret encoding `keyToSlice` on `Key`. -/
def FGCodeSetting.toModelSetting (C : FGCodeSetting) : Protocols.Models.PQXDHGen.FG.FGSetting where
  t := codeTypes
  DHNorm := Option (Slice U8)
  KeySpace := Key
  numParties := C.numParties
  numEpochs := C.numEpochs
  ops := codeOps C.params.toParams.withCodeKeygen
  params := C.modelParams
  dhNorm := codeDHNorm
  validEC := codeValid
  validPQ := codeShape
  goodBytes := codeGood
  validCT := codeCipher
  encodeSS := keyToSlice

/-- **Code-side FG Theorem 5.2 shape with fault term (authentic KEM keys, classical
adversaries only).**

Combines `fgCodeExp_refines_threaded`, `fgThreadedStoreExp_eq_dropReplays`, `fgGenRed_*`,
`code_fgThm52Reqs`, and `pqxdh_fg_secure_kem` at `codeOps P.toParams.withCodeKeygen`,
retaining the additive fault term `Pr[⊥]`. -/
theorem pqxdh_fg_secure_kem_code {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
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
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDHQ A)).toReal := by
  intro o A' N_DH N_KEM ssHit
  have hred := fgCodeAdvantage_le_model P prm cc .initiatorOnly
    (fun {η} => cleanPQXDHQ (η := η)) cleanPQXDHQ_obsOnly A β hβ hC
  let C : FGCodeSetting :=
    { Rand := Rand, params := P, numParties := n_p, numEpochs := n_ss, modelParams := prm,
      consts := cc }
  have hmod := pqxdh_fg_secure_kem C.toModelSetting (ε_dhPub := 1 / 2 ^ 250)
    (code_fgThm52Reqs P (le_max_left 1 _) hC hK) A' β (fgDropReplays_within A β hβ) hTest
  open Protocols.Models.PQXDHGen.FG in
  dsimp only [FGSetting.sharedSecretHitBound, FGCodeSetting.toModelSetting, C] at hmod
  rw [card_key, ENNReal.coe_toReal, mul_one_div] at hmod
  have hpow : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [hpow] at hmod
  dsimp only [o, A', N_DH, N_KEM, ssHit] at hred hmod ⊢
  exact hred.trans (add_le_add hmod le_rfl)

/-! ## Bound terms of the extracted authentic-KEM bound -/

/-- Initiator-only key-indistinguishability advantage of `A` in the extracted-code experiment
when the tested session's KEM prekey is honest (`cleanPQXDHQ`). -/
def FGCodeSetting.kemAdvantage (C : FGCodeSetting) (A : C.Adversary) : ℝ :=
  fgCodeAdvantage C.params C.modelParams C.consts .initiatorOnly cleanPQXDHQ A

/-- Upper bound, under budget `β`, on the number of honest Diffie–Hellman public keys (`N_DH`). -/
def FGCodeSetting.numDHKeys (C : FGCodeSetting) (β : AKE.FG.Budget) : ℕ :=
  C.toModelSetting.numDHKeys β

/-- Upper bound, under budget `β`, on the number of honest KEM public keys (`N_KEM`). -/
def FGCodeSetting.numKemKeys (C : FGCodeSetting) (β : AKE.FG.Budget) : ℕ :=
  C.toModelSetting.numKemKeys β

/-- Upper bound on the probability that an unrelated key derivation hits a uniform 256-bit KEM
shared secret (`p_hit`): `(β.respDelivers + β.initSends) / 2 ^ 256`, which may exceed `1`. -/
def FGCodeSetting.sharedSecretHitBound (_C : FGCodeSetting) (β : AKE.FG.Budget) : ℝ :=
  (β.respDelivers + β.initSends : ℝ) / 2 ^ 256

/-- Indexed `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys (`Adv_bind`) of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advKemBind (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advKemBind (fgDropReplays A) β

/-- KEM IND-CCA advantage for a semi-static KEM key (`Adv_cca,semi`) on `fgDropReplays A`. -/
def FGCodeSetting.advIndCCA_semiStatic (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_semiStatic (fgDropReplays A) β

/-- KDF PRF advantage for a semi-static KEM key (`Adv_prf,semi`) on `fgDropReplays A`. -/
def FGCodeSetting.advPRF_semiStatic (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advPRF_semiStatic (fgDropReplays A) β

/-- KEM IND-CCA advantage for a one-time KEM key (`Adv_cca,eph`) on `fgDropReplays A`. -/
def FGCodeSetting.advIndCCA_ephemeral (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_ephemeral (fgDropReplays A) β

/-- KDF PRF advantage for a one-time KEM key (`Adv_prf,eph`) on `fgDropReplays A`. -/
def FGCodeSetting.advPRF_ephemeral (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advPRF_ephemeral (fgDropReplays A) β

/-- Key indistinguishability of an initiator session with an honest KEM prekey in the extracted
code, with no fault term (classical adversaries only; Fiedler–Günther, Theorem 5.2 shape). Under
`hExt`, `hKem`, `hA`, the budget `A.Within β`, and at most one `Test` query:
  `Adv(A) ≤ N_DH² / 2^250 + N_KEM² · ε_kemPub + q_init · N_KEM · δ_kem + Adv_bind`
          `+ n_p · n_ep · q_init · (Adv_cca,semi + Adv_prf,semi + p_hit)`
          `+ q_init · q_resp · (Adv_cca,eph + Adv_prf,eph + p_hit)`
Here `n_p` and `n_ep` count parties and semi-static key batches, `q_init = β.initSends`,
`q_resp = β.respCreates`, `N_DH` and `N_KEM` bound the honest DH and KEM public keys under `β`,
`1 / 2^250` bounds X25519 public-key collisions, `p_hit = (β.respDelivers + q_init) / 2^256`, and
`Adv_bind` is the `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys. `hExt` assumes the
extraction-boundary contracts for `max 1 q_init` generator draws, `hKem` assumes the KEM round-trip,
public-key collision (`ε_kemPub`), and average `δ_kem`-correctness contracts, and `hA` keeps every
submitted Kyber key below `Usize.max` bytes. Under `hExt` and `hA` the code never faults, so no
`Pr[⊥]` term appears. Each `Adv_*` is the advantage of an explicit reduction built from
`fgDropReplays A`, with no query or running-time bound. The experiment has no `RevealRand` and
erases only logically; see the module docstring for all limits, including one-time Kyber prekey
deletion. -/
theorem pqxdh_fg_secure_kem_extracted
    (C : FGCodeSetting) (β : AKE.FG.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0}
    (hExt : C.ExtractedContracts β) (hKem : C.KemContracts ε_kemPub δ_kem)
    (A : C.Adversary) (hA : A.SendsFittingFGMessages) (hβ : A.Within β) (hTest : β.tests ≤ 1) :
    C.kemAdvantage A ≤
      (C.numDHKeys β : ℝ) ^ 2 / 2 ^ 250 + (C.numKemKeys β : ℝ) ^ 2 * ε_kemPub
      + (β.initSends * C.numKemKeys β : ℝ) * (δ_kem : ℝ) + C.advKemBind A β
      + (C.numParties * C.numEpochs * β.initSends : ℝ) *
          (C.advIndCCA_semiStatic A β + C.advPRF_semiStatic A β + C.sharedSecretHitBound β)
      + (β.initSends * β.respCreates : ℝ) *
          (C.advIndCCA_ephemeral A β + C.advPRF_ephemeral A β + C.sharedSecretHitBound β) := by
  have h := pqxdh_fg_secure_kem_code C.params C.modelParams C.consts A β hβ hTest
    hExt.toFGFaultContracts hKem
  have hfail := fgCodeExp_noLostMass C.params C.modelParams C.consts .initiatorOnly cleanPQXDHQ
    hExt A hA
  dsimp only at h
  rw [hfail, ENNReal.toReal_zero, add_zero] at h
  exact h

/-- **Code-side FG Theorem 5.1 shape with fault term (classical hybrid, classical adversaries
only).**

Combines `fgCodeExp_refines_threaded`, `fgThreadedStoreExp_eq_dropReplays`, `fgGenRed_*`,
`code_fgThm51Reqs`, and `pqxdh_fg_secure_classic` at `codeOps P.toParams.withCodeKeygen`,
retaining the additive fault term `Pr[⊥]`. -/
theorem pqxdh_fg_secure_classic_code {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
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
      + (rustRuntime.prFail (fgCodeExp P prm cc .initiatorOnly cleanPQXDH A)).toReal := by
  intro o A' N_DH N_KEM dhHit ssHit
  have hred := fgCodeAdvantage_le_model P prm cc .initiatorOnly
    (fun {η} => cleanPQXDH (η := η)) cleanPQXDH_obsOnly A β hβ hC
  have hmod := pqxdh_fg_secure_classic o prm codeDHNorm codeValid codeShape codeGood codeCipher
    keyToSlice (1 / 2 ^ 250) ε_pk (1 / 2 ^ 250) (δ : ℝ≥0∞)
    (code_fgThm51Reqs P (le_max_left 1 _) hC hK) A' β (fgDropReplays_within A β hβ) hTest
  dsimp only at hmod
  rw [card_key, ENNReal.coe_toReal] at hmod
  have hpow : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  simp only [mul_one_div, hpow] at hmod
  dsimp only [o, A', N_DH, N_KEM, dhHit, ssHit] at hred hmod ⊢
  exact hred.trans (add_le_add hmod le_rfl)

/-- **Code-side FG Theorem 5.1 shape without fault term (classical hybrid, classical
adversaries only).**

Combines `pqxdh_fg_secure_classic_code` with `fgCodeExp_noLostMass` under `FGExtractedContracts`
and `A.SendsFittingFGMessages` to drop `Pr[⊥]`. -/
theorem pqxdh_fg_secure_classic_extracted {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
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
               + ssHit)) := by
  have h := pqxdh_fg_secure_classic_code P prm cc A β hβ hTest hExt.toFGFaultContracts hK
  have hfail := fgCodeExp_noLostMass P prm cc .initiatorOnly cleanPQXDH hExt A hA
  dsimp only at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

end

end Protocols.PQXDH.FG

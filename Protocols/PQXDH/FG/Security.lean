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

* `pqxdh_fg_secure_kem_code` (Theorem 5.2 shape, fault form): bounds `C.kemAdvantage A` (the
  code advantage `fgCodeAdvantage` under `cleanPQXDHQ`) with the additive fault probability
  `C.kemFaultProb A` (`Pr[⊥]`), requiring only `C.FaultContracts β` (`FGFaultContracts`, which
  omits `SignatureContracts`, `UuidTryParseTotal`, and `AddressFitsInMemory`) and
  `C.KemContracts` (`FGExtractedKEMContracts`).
* `pqxdh_fg_secure_kem_extracted` (Theorem 5.2 shape, no-fault form): drops the `Pr[⊥]` term
  using `fgCodeExp_noLostMass` under `C.ExtractedContracts β` (`FGExtractedContracts`),
  `C.KemContracts`, and `A.SendsFittingFGMessages`.
* `pqxdh_fg_secure_classic_code` (Theorem 5.1 shape, fault form): bounds `C.hybridAdvantage A`
  (under `cleanPQXDH`) over all six Fig. 9 cases (A–F) with hybrid `min` terms on Cases D and E,
  retaining `+ C.hybridFaultProb A`.
* `pqxdh_fg_secure_classic_extracted` (Theorem 5.1 shape, no-fault form): drops the `Pr[⊥]`
  term using `fgCodeExp_noLostMass`.

All four are stated over an `FGCodeSetting` `C`. The named bound terms (`C.numDHKeys`,
`C.numKemKeys`, `C.advKemBind`, `C.advKemBind_hybrid`, and the `C.adv*` reduction advantages)
delegate to the model-side terms on `C.toModelSetting` at `fgDropReplays A`.
`C.sharedSecretHitBound` divides by `2 ^ 256` directly, which equals the model term on
`C.toModelSetting` because `Fintype.card Key = 2 ^ 256`. The Diffie–Hellman collision term and
`C.dhAgreeHitBound` multiply by `x25519PointBound = 1 / 2 ^ 250`.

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
* **No running-time claims or outer protocol coverage.** The inequalities state no query or
  running-time bound on the named reductions, and their computational advantage terms are
  unquantified. Separate statements with deferred proofs bound the queries of the model IND-CCA
  and PRF reductions under `A.Within β` (the `*_within` lemmas of
  `Protocols/Models/PQXDHGen/FG/Reductions.lean`) and the budget of `fgDropReplays A`
  (`fgDropReplays_within`). Double Ratchet, SPQR, wire parsing, timing side channels, error
  distinctions beyond `.accepted`/`.rejected`, and deniability are out of scope.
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

/-! ## Bound terms of the extracted FG bounds -/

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

/-- Probability that the extracted-code experiment for `cleanPQXDHQ` panics or does not
terminate (`Pr[⊥]`). -/
def FGCodeSetting.kemFaultProb (C : FGCodeSetting) (A : C.Adversary) : ℝ :=
  (rustRuntime.prFail
    (fgCodeExp C.params C.modelParams C.consts .initiatorOnly cleanPQXDHQ A)).toReal

/-- Initiator-only key-indistinguishability advantage of `A` in the extracted-code experiment
when the tested session meets the classical clean predicate `cleanPQXDH`. -/
def FGCodeSetting.hybridAdvantage (C : FGCodeSetting) (A : C.Adversary) : ℝ :=
  fgCodeAdvantage C.params C.modelParams C.consts .initiatorOnly cleanPQXDH A

/-- Probability that the extracted-code experiment for `cleanPQXDH` panics or does not
terminate (`Pr[⊥]`). -/
def FGCodeSetting.hybridFaultProb (C : FGCodeSetting) (A : C.Adversary) : ℝ :=
  (rustRuntime.prFail
    (fgCodeExp C.params C.modelParams C.consts .initiatorOnly cleanPQXDH A)).toReal

/-- Upper bound on the probability that an unrelated key derivation hits the tested X25519
agreement value (`p_dh`): `(β.respDelivers + β.initSends) · x25519PointBound`, which may
exceed `1`. -/
def FGCodeSetting.dhAgreeHitBound (_C : FGCodeSetting) (β : AKE.FG.Budget) : ℝ :=
  (β.respDelivers + β.initSends : ℝ) * x25519PointBound

/-- Indexed `LEAK-BIND-SS-{CT,PK}` advantage on `max 2 N_KEM` keys for the classical-hybrid bound
(`Adv_bind`), of the model reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advKemBind_hybrid (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advKemBind_hybrid (fgDropReplays A) β

/-- Joint signature advantage for long-term + semi-static DH (`DH1`, `Adv_sig,LTSS`), of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advSig_ltSemiStatic (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSig_ltSemiStatic (fgDropReplays A) β

/-- Two-sided ODH advantage for long-term + semi-static DH (`DH1`, `Adv_odh2,LTSS`), of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advODH2_ltSemiStatic (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advODH2_ltSemiStatic (fgDropReplays A) β

/-- One-sided ODH advantage for ephemeral + long-term DH (`DH2`, `Adv_odh,ELT`), of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advSlotODH_ephLT (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSlotODH_ephLT (fgDropReplays A) β

/-- Joint signature advantage for full-mode ephemeral + semi-static DH (`Adv_sig,ESS-f`), of the
model reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advSig_ephSemiStaticFull (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSig_ephSemiStaticFull (fgDropReplays A) β

/-- ODH advantage for full-mode ephemeral + semi-static DH (`DH3`, `Adv_odh,ESS-f`), of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advODH_ephSemiStaticFull (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advODH_ephSemiStaticFull (fgDropReplays A) β

/-- Joint signature advantage for reduced-mode ephemeral + semi-static keys (`Adv_sig,ESS-r`), of
the model reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advSig_ephSemiStaticReduced (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSig_ephSemiStaticReduced (fgDropReplays A) β

/-- ODH advantage for reduced-mode ephemeral + semi-static DH (`Adv_odh,ESS-r`), of the model
reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advODH_ephSemiStaticReduced (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advODH_ephSemiStaticReduced (fgDropReplays A) β

/-- KEM IND-CCA advantage for reduced-mode semi-static KEM (`Adv_cca,ESS-r`), of the model reduction
built from `fgDropReplays A`. -/
def FGCodeSetting.advIndCCA_semiStaticReduced (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_semiStaticReduced (fgDropReplays A) β

/-- KDF PRF advantage for reduced-mode semi-static KEM (`Adv_prf,ESS-r`), of the model reduction
built from `fgDropReplays A`. -/
def FGCodeSetting.advPRF_semiStaticReduced (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advPRF_semiStaticReduced (fgDropReplays A) β

/-- One-sided ODH advantage for partnered ephemeral one-time DH (`DH4`, `Adv_odh,EE-p`), of the
model reduction built from `fgDropReplays A`. -/
def FGCodeSetting.advSlotODH_ephPeer (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSlotODH_ephPeer (fgDropReplays A) β

/-- KEM IND-CCA advantage for partnered one-time KEM (`Adv_cca,EE-p`), of the model reduction built
from `fgDropReplays A`. -/
def FGCodeSetting.advIndCCA_ephPeer (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_ephPeer (fgDropReplays A) β

/-- KDF PRF advantage for partnered one-time KEM (`Adv_prf,EE-p`), of the model reduction built from
`fgDropReplays A`. -/
def FGCodeSetting.advPRF_ephPeer (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advPRF_ephPeer (fgDropReplays A) β

/-- Joint signature advantage for a signed one-time KEM key (`Adv_sig,EE-s`), of the model reduction
built from `fgDropReplays A`. -/
def FGCodeSetting.advSig_ephSigned (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advSig_ephSigned (fgDropReplays A) β

/-- KEM IND-CCA advantage for a signed one-time KEM key (`Adv_cca,EE-s`), of the model reduction
built from `fgDropReplays A`. -/
def FGCodeSetting.advIndCCA_ephSigned (C : FGCodeSetting) (A : C.Adversary)
    (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_ephSigned (fgDropReplays A) β

/-- KDF PRF advantage for a signed one-time KEM key (`Adv_prf,EE-s`), of the model reduction built
from `fgDropReplays A`. -/
def FGCodeSetting.advPRF_ephSigned (C : FGCodeSetting) (A : C.Adversary) (β : AKE.FG.Budget) : ℝ :=
  C.toModelSetting.advPRF_ephSigned (fgDropReplays A) β

/-- Initiator key-indistinguishability bound (`|Pr[fgCodeExp = true] - 1/2|`) on code extracted
from libsignal's Rust PQXDH with honest KEM prekey and fault mass `Pr[⊥]` (classical adversaries):
  `Adv(A) ≤ N_DH²/2^250 + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind + Pr[⊥]`
  `  + n_p·n_ep·q_i·(Adv_cca,semi+Adv_prf,semi+p_hit) + q_i·q_r·(Adv_cca,eph+Adv_prf,eph+p_hit)`
Here `n_p`, `n_ep`, `q_i = β.initSends`, `q_r = β.respCreates`, `N_DH`, `N_KEM` count parties,
batches, sends, and keys; `x25519PointBound = 2⁻²⁵⁰`, `p_hit = (β.respDelivers + q_i) / 2^256`,
`Adv_bind` is `max(2, N_KEM)`-key `LEAK-BIND`, and `Pr[⊥]` is panic or divergence mass. `hFault`
assumes outside-crate and RNG contracts (leaving `Pr[⊥]` unbounded); `hKem` bounds KEM collisions
(`ε_kemPub`) and error (`δ_kem`). Each `Adv_*` wraps `A` in `fgDropReplays` (no query or runtime
bound here); single `Test`, no `RevealRand`, see the module docstring for all scope limits. -/
theorem pqxdh_fg_secure_kem_code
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
      + C.kemFaultProb A := by
  have hred := fgCodeAdvantage_le_model C.params C.modelParams C.consts .initiatorOnly
    (fun {η} => cleanPQXDHQ (η := η)) cleanPQXDHQ_obsOnly A β hβ hFault
  have hmod := pqxdh_fg_secure_kem C.toModelSetting (ε_dhPub := 1 / 2 ^ 250)
    (code_fgThm52Reqs C.params (le_max_left 1 _) hFault hKem) (fgDropReplays A) β
    (fgDropReplays_within A β hβ) hTest
  open Protocols.Models.PQXDHGen.FG in
  dsimp only [FGSetting.sharedSecretHitBound, FGCodeSetting.toModelSetting] at hmod
  rw [card_key, ENNReal.coe_toReal] at hmod
  have hpow : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  rw [hpow, mul_one_div] at hmod
  exact hred.trans (add_le_add hmod le_rfl)

/-- Initiator key-indistinguishability bound (`|Pr[fgCodeExp = true] - 1/2|`) on code extracted
from libsignal's Rust PQXDH with honest KEM prekey and `Pr[⊥] = 0` (classical adversaries only):
  `Adv(A) ≤ N_DH²/2^250 + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind`
  `  + n_p·n_ep·q_i·(Adv_cca,semi+Adv_prf,semi+p_hit) + q_i·q_r·(Adv_cca,eph+Adv_prf,eph+p_hit)`
Same bound as `pqxdh_fg_secure_kem_code` without `Pr[⊥]`: `n_p`, `n_ep`, `q_i = β.initSends`,
`q_r = β.respCreates`, `N_DH`, `N_KEM` count parties, batches, sends, and keys; `x25519PointBound`
`= 2⁻²⁵⁰`, `p_hit = (β.respDelivers + q_i) / 2^256`, and `Adv_bind` is `max(2, N_KEM)`-key
`LEAK-BIND`. `hExt` adds UUID and address bounds so, for adversaries sending fitting messages
(`hA`), `Pr[⊥] = 0`; `hKem` supplies `ε_kemPub` and `δ_kem`. Each `Adv_*` wraps `A` in
`fgDropReplays` (no query or runtime bound here); single `Test`, see the module docstring. -/
theorem pqxdh_fg_secure_kem_extracted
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
  have h := pqxdh_fg_secure_kem_code C β hExt.toFGFaultContracts hKem A hβ hTest
  have hfail : C.kemFaultProb A = 0 := by
    rw [FGCodeSetting.kemFaultProb, fgCodeExp_noLostMass C.params C.modelParams C.consts
      .initiatorOnly cleanPQXDHQ hExt A hA, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

/-- DH/KEM-hybrid initiator key-indistinguishability bound (`|Pr[fgCodeExp = true] - 1/2|`) on code
extracted from libsignal's Rust PQXDH, retaining `Pr[⊥]` (classical adversaries; Fiedler–Günther):
  `Adv(A) ≤ N_DH²/2^250+N_KEM²·ε_kemPub+q_i·N_KEM·δ_kem+Adv_bind+Pr[⊥]+n_p·(Sig₁+n_p·c_s·DH₁)`
  `+n_p·q_i·DH₂+n_p·(Sig₃+c_s·DH₃)+n_p·(Sig₄+c_s·min(DH₃',K_r))+c_e·min(DH₄,K_e)+n_p·(Sig₆+c_e·K_s)`
Six case terms and counts (`n_p`, `n_ep`, `q_i = β.initSends`, `q_r = β.respCreates`,
`c_s = n_ep·q_i`, `c_e = q_i·q_r`, `N_DH`, `N_KEM`) match `pqxdh_fg_secure_classic` at
`x25519PointBound = 2⁻²⁵⁰`, `p_dh = (β.respDelivers + q_i)/2^250`,
`p_hit = (β.respDelivers + q_i)/2^256`, `max(2, N_KEM)`-key `Adv_bind`, and fault mass `Pr[⊥]`.
`hFault` assumes crate/RNG contracts (leaving `Pr[⊥]` unbounded); `hKem` bounds `ε_kemPub`, `δ_kem`.
Each `Adv_*` wraps `A` in `fgDropReplays` (no query or runtime bound here); see module docstring. -/
theorem pqxdh_fg_secure_classic_code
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
      + C.hybridFaultProb A := by
  have hred := fgCodeAdvantage_le_model C.params C.modelParams C.consts .initiatorOnly
    (fun {η} => cleanPQXDH (η := η)) cleanPQXDH_obsOnly A β hβ hFault
  have hmod := pqxdh_fg_secure_classic C.toModelSetting (ε_dhPub := 1 / 2 ^ 250)
    (ε_dhAgree := 1 / 2 ^ 250)
    (code_fgThm51Reqs C.params (le_max_left 1 _) hFault hKem) (fgDropReplays A) β
    (fgDropReplays_within A β hβ) hTest
  open Protocols.Models.PQXDHGen.FG in
  dsimp only [FGSetting.sharedSecretHitBound, FGSetting.dhAgreeHitBound,
    FGSetting.advKemBind_hybrid, FGSetting.advSig_ltSemiStatic, FGSetting.advODH2_ltSemiStatic,
    FGSetting.advSlotODH_ephLT, FGSetting.advSig_ephSemiStaticFull,
    FGSetting.advODH_ephSemiStaticFull, FGSetting.advSig_ephSemiStaticReduced,
    FGSetting.advODH_ephSemiStaticReduced, FGSetting.advIndCCA_semiStaticReduced,
    FGSetting.advPRF_semiStaticReduced, FGSetting.advSlotODH_ephPeer, FGSetting.advIndCCA_ephPeer,
    FGSetting.advPRF_ephPeer, FGSetting.advSig_ephSigned, FGSetting.advIndCCA_ephSigned,
    FGSetting.advPRF_ephSigned, FGCodeSetting.toModelSetting] at hmod
  rw [card_key, ENNReal.coe_toReal] at hmod
  have hpow : ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 := by norm_num
  simp only [mul_one_div, hpow] at hmod
  exact hred.trans (add_le_add hmod le_rfl)

/-- DH/KEM-hybrid initiator key-indistinguishability bound (`|Pr[fgCodeExp = true] - 1/2|`) on code
extracted from libsignal's Rust PQXDH with `Pr[⊥] = 0` (classical adversaries; Fiedler–Günther):
  `Adv(A) ≤ N_DH²/2^250 + N_KEM²·ε_kemPub + q_i·N_KEM·δ_kem + Adv_bind + n_p·(Sig₁+n_p·c_s·DH₁)`
  `+n_p·q_i·DH₂+n_p·(Sig₃+c_s·DH₃)+n_p·(Sig₄+c_s·min(DH₃',K_r))+c_e·min(DH₄,K_e)+n_p·(Sig₆+c_e·K_s)`
Same bound as `pqxdh_fg_secure_classic_code` with `Pr[⊥] = 0`: counts (`n_p`, `n_ep`, `q_i`, `q_r`,
`c_s = n_ep·q_i`, `c_e = q_i·q_r`, `N_DH`, `N_KEM`) and six case terms match
`pqxdh_fg_secure_classic` at `x25519PointBound = 2⁻²⁵⁰`, `p_dh = (β.respDelivers + q_i)/2^250`,
`p_hit = (β.respDelivers + q_i)/2^256`, and `max(2, N_KEM)`-key `Adv_bind`. `hExt` adds UUID and
address bounds so, for adversaries sending fitting messages (`hA`), `Pr[⊥] = 0`; `hKem` bounds
`ε_kemPub`, `δ_kem`. Each `Adv_*` wraps `A` in `fgDropReplays` (no query or runtime bound here). -/
theorem pqxdh_fg_secure_classic_extracted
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
               + C.sharedSecretHitBound β)) := by
  have h := pqxdh_fg_secure_classic_code C β hExt.toFGFaultContracts hKem A hβ hTest
  have hfail : C.hybridFaultProb A = 0 := by
    rw [FGCodeSetting.hybridFaultProb, fgCodeExp_noLostMass C.params C.modelParams C.consts
      .initiatorOnly cleanPQXDH hExt A hA, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

end

end Protocols.PQXDH.FG

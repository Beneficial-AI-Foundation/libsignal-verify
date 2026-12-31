/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Defs
import Protocols.PQXDH.Security.Bridge
import Protocols.PQXDH.Security.GenFreshZero
import Protocols.PQXDH.XEdDSA
import Protocols.Models.PQXDHGen.Security
import Protocols.PQXDH.Security.Premises

/-!
# Code-side UAKE security bounds: fault forms, no-lost-mass, and total corollaries

This file defines `fullExp` and `fullAdvantage` as abbreviations for the code-side experiment
`codeExp` and its advantage `codeAdvantage` over `uakeCode`. It states the five security theorems
that back the two headline theorems of `Protocols/PQXDH/Security.lean`:

* `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem` assemble the Diffie-Hellman and
  KEM-based advantage bounds for classical adversaries from the frozen model theorems
  `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_kem` at
  `codeOps P.withCodeKeygen`. They add the fault probability
  `Pr[⊥] = rustRuntime.prFail (fullExp …)`. Alice's threaded generator adds no term: under the
  generator contract
  `CoinsDrawsFresh P (max 1 β.ch.challenges)`, the generator game of the reduction `genRed` has
  advantage `0` (`genFreshAdvantage_genRed_eq_zero`).
* `fullExp_noLostMass` states that `Pr[⊥] = 0` when the fault form's contracts hold together with
  `SignatureContracts` (supplying `VerifyTotal`), all six `libcrux` contracts,
  `UuidTryParseTotal`, the address-length premise `AddressFitsInMemory`, and the input-size
  premise `A.SendsFittingCodeMessages`. Its proof is deferred.
* `uakeInitiator_secure_dh_total` and `uakeInitiator_secure_kem_total` combine the fault forms with
  `fullExp_noLostMass` (discharging `SignatureContracts` from `X25519SecretContract` and
  `Sha512PartsTotal` via `signatureContracts_of_contracts`) to drop the `Pr[⊥]` term, taking their
  premises in `UakeCodeSetting.ExtractedContracts` (`ExtractedContracts`) and
  `UakeCodeSetting.KemContracts` (`ExtractedKEMContracts`). `pqxdh_secure_dh_extracted` and
  `pqxdh_secure_kem_extracted` in `Protocols/PQXDH/Security.lean` restate them with the same
  bundles, and `UakeCodeSetting.DHGameBounds` / `.KemGameBounds` are used only by the two ε-form
  corollaries (`pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`) in that file.

Here `Pr[⊥]` is the probability that the experiment, run against the adversary, panics or does not
terminate, from any cause. Both fault forms cover `PrekeyKind.oneTime` and `PrekeyKind.lastResort`
for classical adversaries only. The module docstring of `Protocols/PQXDH/Security.lean` records all
scope limits and input-domain premises.

**Premise summary of the restated bounds.** Unlike an earlier formulation that used
`PartialContracts` (with partial HKDF and no generator totality on the fault bounds) and
`Adversary.SendsFittingMessages`, the restated bounds `uakeInitiator_secure_dh`,
`uakeInitiator_secure_kem`, `fullExp_noLostMass`, and the two `_total` corollaries take narrow
extraction-boundary contracts (on crates outside libsignal — `x25519-dalek`, `libcrux-ml-kem`,
and on `_total`/`_extracted` `uuid` — and on the opaque libsignal adapters
`curve25519::sha512_parts` over `sha2` and `crypto::hkdf_sha256` over `hkdf`):

* Both fault forms (`UakeCodeSetting.DHFaultContracts` and `.KemFaultContracts`) bundle total HKDF
  (`HkdfSha256Contract`), both generator totality views (`RngTotal` on
  `P.cryptoRngInst.RngCoreInst` and on `P.rngInst.rand_core_1RngCoreInst`),
  `X25519SecretContract`, `X25519AgreementContract`, `SignTotal`, `pqKeyShape`, and the generator
  contract `CoinsDrawsFresh P (max 1 β.ch.challenges)`.
  The Diffie-Hellman form also takes all six `libcrux` contracts (`LibcruxPublicKeyTryFrom`,
  `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`,
  `LibcruxKyberEncapsTotal`, and `LibcruxKyberDecapsTotal`), because the decapsulation step needs
  `LibcruxKyberDecapsTotal`. The KEM-based form omits the three decapsulation contracts
  (`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, and `LibcruxKyberDecapsTotal`). Instead,
  it bundles `LibcruxCiphertextRoundTrip` and `LibcruxKyberDeltaCorrect` (with error upper bound
  `δ_kem`), together with `pkMaxProb` (upper bound `ε_kemPub` on the probability of any single
  public key from `P.pqKeygen`) and the budget bound `hβF`.
* `fullExp_noLostMass` also takes `SignatureContracts` (supplying `SignTotal` and `VerifyTotal`),
  `UuidTryParseTotal`, `AddressFitsInMemory` for both addresses, and `A.SendsFittingCodeMessages`.
  The `_total` corollaries and `_extracted` headlines replace `SignatureContracts` with the
  extraction-boundary contract `Sha512PartsTotal` on the opaque libsignal-core adapter
  `curve25519::sha512_parts` (over `sha2`), discharging `SignatureContracts` via the own-code
  theorems of `Protocols/PQXDH/XEdDSA.lean`. The KEM-based headline adds the three decapsulation
  contracts omitted by its fault form.
* The restated fault forms do not use `PartialContracts`. The frozen model theorems require total
  HKDF and total key-generation operations, so the restated forms cannot weaken those premises to
  fault-or-value forms.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering DHReqs PQReqs ModelReqs mult collTerm GIn goodIn
  sigRed odhRed₅ odhRed₆ ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆
  genODHAdvantage genCCAAdvantage genPRFAdvantage)

namespace Protocols.PQXDH

noncomputable section

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The code-side partnered UAKE experiment `codeExp` over `uakeCode`, running the extracted
caller steps `Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`
with Bob's sessions using Kyber prekeys of kind `kind`. -/
abbrev fullExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    RustOracleComp unifSpec Bool :=
  codeExp P prm msg hasOPK kind cc A

/-- The advantage of `A` against the code-side experiment `fullExp`: the distance of its winning
probability from `1 / 2`. -/
abbrev fullAdvantage [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) : ℝ :=
  codeAdvantage P prm msg hasOPK kind cc A

/-! ## Code-side UAKE setting, contract bundles, game bounds, and named bound terms -/

/-- Code-side setting of the extracted fixed-kind UAKE bounds: caller parameters, two-party
protocol parameters, initiator plaintext, OPK flag, fixed Kyber prekey kind, and prekey metadata
constants. -/
structure UakeCodeSetting where
  /-- Caller random-number-generator state type. -/
  Rand : Type
  /-- Plaintext type of the synthetic confirmation wrapper. -/
  Msg : Type
  /-- Ciphertext type of the synthetic confirmation wrapper. -/
  C : Type
  /-- Curve prekey ID type of `Params`. -/
  IdC : Type
  /-- Kyber prekey ID type of `Params`. -/
  IdK : Type
  [decMsg : DecidableEq Msg]
  [decC : DecidableEq C]
  /-- Caller generator, KEM key generator, and synthetic AEAD parameters. -/
  params : Params Rand Msg C IdC IdK
  /-- Two-party protocol parameters over `codeTypes`. -/
  modelParams : UParams codeTypes
  /-- Fixed initiator plaintext sent inside the synthetic wrapper. -/
  msg : Msg
  /-- Whether Bob includes a one-time EC prekey. -/
  hasOPK : Bool
  /-- Fixed Kyber prekey kind (`.oneTime` or `.lastResort`). -/
  kind : PrekeyKind
  /-- Caller-supplied prekey timestamps and bundle metadata. -/
  consts : CodeConsts

/-- Adversary type of a `UakeCodeSetting`. -/
abbrev UakeCodeSetting.Adversary (C : UakeCodeSetting) :=
  letI := C.decMsg
  AKE.UAKE.Adversary (uakeCode C.params C.modelParams C.msg C.hasOPK C.kind C.consts)

/-- Extraction-boundary contracts for the fault-form code-side UAKE Diffie–Hellman bound (takes
`SignTotal`, omits `UuidTryParseTotal` and `AddressFitsInMemory`, since `Pr[⊥]` is retained). -/
structure UakeCodeSetting.DHFaultContracts (C : UakeCodeSetting) (β : AKE.UAKE.Budget) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  pkFrom : LibcruxPublicKeyTryFrom
  skFrom : LibcruxPrivateKeyTryFrom
  ctFrom : LibcruxCiphertextTryFrom
  ctRef : LibcruxCiphertextAsRef
  encapsTotal : LibcruxKyberEncapsTotal
  decapsTotal : LibcruxKyberDecapsTotal
  signTotal : SignTotal
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  rng : ∃ Dom : C.Rand → Prop,
    RngTotal C.params.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal C.params.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support C.params.coins, Dom r
  pqKeyShape : ∀ kp ∈ support C.params.pqKeygen, PQKeyPairShape kp
  drawsFresh : CoinsDrawsFresh C.params (max 1 β.ch.challenges)

/-- Extraction-boundary and KEM contracts for the fault-form code-side UAKE KEM bound (takes
`SignTotal`, omits `skFrom`, `ctFrom`, `decapsTotal`, `UuidTryParseTotal`, and
`AddressFitsInMemory`). -/
structure UakeCodeSetting.KemFaultContracts (C : UakeCodeSetting) (β : AKE.UAKE.Budget)
    (ε_kemPub : ℝ) (δ_kem : ℝ≥0) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  pkFrom : LibcruxPublicKeyTryFrom
  ctRef : LibcruxCiphertextAsRef
  ctRoundTrip : LibcruxCiphertextRoundTrip
  encapsTotal : LibcruxKyberEncapsTotal
  signTotal : SignTotal
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  rng : ∃ Dom : C.Rand → Prop,
    RngTotal C.params.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal C.params.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support C.params.coins, Dom r
  pqKeyShape : ∀ kp ∈ support C.params.pqKeygen, PQKeyPairShape kp
  pkMaxProb : ∀ pk : PQPub,
    (Pr{let y ← (·.public_key) <$> C.params.pqKeygen}[y = pk]).toReal ≤ ε_kemPub
  deltaCorrect : LibcruxKyberDeltaCorrect C.params δ_kem
  drawsFresh : CoinsDrawsFresh C.params (max 1 β.ch.challenges)

/-- Extraction-boundary and address contracts for the no-fault code-side UAKE bounds
(`ExtractedContracts` for `max 1 β.ch.challenges` generator draws). -/
abbrev UakeCodeSetting.ExtractedContracts (C : UakeCodeSetting) (β : AKE.UAKE.Budget) : Prop :=
  Protocols.PQXDH.ExtractedContracts C.params C.modelParams (max 1 β.ch.challenges)

/-- Code-side KEM contracts: ciphertext round trip, KEM public-key point-mass upper bound
`ε_kemPub`, and decapsulation-error upper bound `δ_kem` (`ExtractedKEMContracts`). -/
abbrev UakeCodeSetting.KemContracts (C : UakeCodeSetting) (ε_kemPub : ℝ) (δ_kem : ℝ≥0) : Prop :=
  ExtractedKEMContracts C.params ε_kemPub δ_kem

section CodeBoundTerms

attribute [local instance] UakeCodeSetting.decMsg UakeCodeSetting.decC

/-- Universal game-advantage caps (`∀ B`, with no running-time bound) for the Diffie–Hellman
ε-form corollary `pqxdh_secure_dh_eps_extracted`. -/
structure UakeCodeSetting.DHGameBounds (C : UakeCodeSetting) (ε_sig ε_odh ε_aead : ℝ) : Prop where
  sig : ∀ B : SignatureAlg.JointAdversary
      (Protocols.Models.PQXDHGen.UAKE.sigOf (codeOps C.params.withCodeKeygen))
      (codeOps C.params.withCodeKeygen).agree,
    B.advantage.toReal ≤ ε_sig
  odh : ∀ B : Protocols.Models.PQXDHGen.UAKE.GenODHAdversary (codeOps C.params.withCodeKeygen),
    genODHAdvantage codeGood B ≤ ε_odh
  aead : ∀ B : AEAD.INT_CTXT_D_Adversary C.params.aead,
    AEAD.INT_CTXT_D_Advantage B ≤ ε_aead

/-- Universal game-advantage caps (`∀ B`, with no running-time bound) for the KEM ε-form corollary
`pqxdh_secure_kem_eps_extracted`. -/
structure UakeCodeSetting.KemGameBounds (C : UakeCodeSetting)
    (ε_sig ε_cca ε_prf ε_aead : ℝ) : Prop where
  sig : ∀ B : SignatureAlg.JointAdversary
      (Protocols.Models.PQXDHGen.UAKE.sigOf (codeOps C.params.withCodeKeygen))
      (codeOps C.params.withCodeKeygen).agree,
    B.advantage.toReal ≤ ε_sig
  cca : ∀ B : Protocols.Models.PQXDHGen.UAKE.GenCCAAdversary (codeOps C.params.withCodeKeygen),
    genCCAAdvantage keyToSlice B ≤ ε_cca
  prf : ∀ B : Protocols.Models.PQXDHGen.UAKE.GenPRFAdversary (codeOps C.params.withCodeKeygen),
    genPRFAdvantage codeGood keyToSlice B ≤ ε_prf
  aead : ∀ B : AEAD.INT_CTXT_D_Adversary C.params.aead,
    AEAD.INT_CTXT_D_Advantage B ≤ ε_aead

/-- The abstract `UakeSetting` matching a code-side setting: `codeTypes`,
`codeOps C.params.withCodeKeygen`, `C.params.aead`, and the code predicates. -/
def UakeCodeSetting.toModelSetting (C : UakeCodeSetting) :
    Protocols.Models.PQXDHGen.UAKE.UakeSetting where
  t := codeTypes
  Msg := C.Msg
  C := C.C
  ops := codeOps C.params.withCodeKeygen
  aead := C.params.aead
  params := C.modelParams
  msg := C.msg
  hasOPK := C.hasOPK
  kind := C.kind
  validEC := codeValid
  validPQ := codeShape
  goodBytes := codeGood
  validCT := codeCipher

/-- The abstract `UakeKemSpace` matching a code-side setting (`Key`, `keyToSlice`,
`codeFreshIn`). -/
def UakeCodeSetting.toModelKemSpace (C : UakeCodeSetting) :
    Protocols.Models.PQXDHGen.UAKE.UakeKemSpace C.toModelSetting where
  fintypeKey := inferInstanceAs (Fintype Key)
  KeySpace := Key
  encodeSS := keyToSlice
  freshIn := codeFreshIn

/-- Code-side partnered UAKE experiment advantage `|Pr[fullExp = true] - 1/2|` (`Adv(A)`). -/
def UakeCodeSetting.advantage (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  fullAdvantage C.params C.modelParams C.msg C.hasOPK C.kind C.consts A

/-- Probability that the code-side UAKE experiment panics or does not terminate (`Pr[⊥]`). -/
def UakeCodeSetting.faultProb (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  (rustRuntime.prFail (fullExp C.params C.modelParams C.msg C.hasOPK C.kind C.consts A)).toReal

/-- Upper bound on the probability that a random 768-bit session-key triple collides with a logged
derivation (`p_key`): `(β.ch.steps + β.po.steps) / 2 ^ 768`, which may exceed `1`. -/
def UakeCodeSetting.sessionKeyHitBound (_C : UakeCodeSetting) (β : AKE.UAKE.Budget) : ℝ :=
  (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768

/-- Joint signature unforgeability advantage of the DH route (`Adv_sig`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advSig_dh (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advSig_dh (dropReplays C.kind A)

/-- Challenge-stage (authentication) ODH advantage (`Adv_odh,auth`) on `dropReplays C.kind A`. -/
def UakeCodeSetting.advODH_auth (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advODH_auth (dropReplays C.kind A)

/-- Two-stage (key-indistinguishability) ODH advantage (`Adv_odh,ind`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advODH_indist (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advODH_indist (dropReplays C.kind A)

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage, DH route
(`Adv_intctxt,auth`) on `dropReplays C.kind A`. -/
def UakeCodeSetting.advIntCtxt_auth_dh (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_auth_dh (dropReplays C.kind A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage, DH route
(`Adv_intctxt,ind`) on `dropReplays C.kind A`. -/
def UakeCodeSetting.advIntCtxt_indist_dh (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_indist_dh (dropReplays C.kind A)

/-- Joint signature unforgeability advantage of the KEM route (`Adv_sig`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advSig_kem (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advSig_kem (dropReplays C.kind A)

/-- Challenge-stage (authentication) KEM IND-CCA advantage (`Adv_cca,auth`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advIndCCA_auth (C : UakeCodeSetting) (A : C.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_auth C.toModelKemSpace (dropReplays C.kind A) β

/-- Two-stage (key-indistinguishability) KEM IND-CCA advantage (`Adv_cca,ind`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advIndCCA_indist (C : UakeCodeSetting) (A : C.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  C.toModelSetting.advIndCCA_indist C.toModelKemSpace (dropReplays C.kind A) β

/-- Challenge-stage (authentication) KDF PRF advantage (`Adv_prf,auth`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advPRF_auth (C : UakeCodeSetting) (A : C.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  C.toModelSetting.advPRF_auth C.toModelKemSpace (dropReplays C.kind A) β

/-- Two-stage (key-indistinguishability) KDF PRF advantage (`Adv_prf,ind`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advPRF_indist (C : UakeCodeSetting) (A : C.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  C.toModelSetting.advPRF_indist C.toModelKemSpace (dropReplays C.kind A) β

/-- Fresh-input KDF PRF collision-detection advantage (`Adv_prf,hit`) on
`dropReplays C.kind A`. -/
def UakeCodeSetting.advPRF_hit (C : UakeCodeSetting) (A : C.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  C.toModelSetting.advPRF_hit C.toModelKemSpace (dropReplays C.kind A) β

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage, KEM route
(`Adv_intctxt,auth`) on `dropReplays C.kind A`. -/
def UakeCodeSetting.advIntCtxt_auth_kem (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_auth_kem (dropReplays C.kind A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage, KEM route
(`Adv_intctxt,ind`) on `dropReplays C.kind A`. -/
def UakeCodeSetting.advIntCtxt_indist_kem (C : UakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_indist_kem (dropReplays C.kind A)

end CodeBoundTerms

/-- Code-side partnered UAKE bound (`|Pr[fullExp = true] - 1/2|`) on the DH route, retaining
unbounded fault mass `Pr[⊥]` (fault form of `uakeInitiator_secure_dh_total`; classical only):
  `Adv(A) ≤ Adv_sig + q_step / 2^250`
          `+ Adv_odh,auth + Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind + Pr[⊥]`
Here `q_step = β.ch.steps`, `x25519PointBound = 2⁻²⁵⁰` bounds ephemeral X25519 agreement hits,
and `Pr[⊥]` is panic or divergence mass (discharged in `uakeInitiator_secure_dh_total`). `hFault`
assumes outside-crate, signing-totality (`SignTotal`), and RNG contracts. Unpartnered accept wins;
revealed partner scores by fair coin. Each `Adv_*` wraps `A` in `dropReplays` (no runtime claim);
one tested session, fixed `C.kind`, no corruption, synthetic wrapper (`Security.lean`). -/
theorem uakeInitiator_secure_dh
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hFault : C.DHFaultContracts β)
    (A : C.Adversary) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A := by
  let _ := C.decMsg
  let _ := C.decC
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  let o := codeOps C.params.withCodeKeygen
  let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o C.params.aead
      C.modelParams C.msg C.hasOPK C.kind) := dropReplays C.kind A
  have h₀ := refines_abs_sub_half _ _ (codeExp_refines_threaded C.params C.modelParams C.msg
    C.hasOPK C.kind C.consts hFault.x25519Secret hFault.pqKeyShape A)
  rw [threadedStoreExp_eq_dropReplays C.params C.modelParams C.msg C.hasOPK C.kind C.consts A] at h₀
  have h_thr := genRed_eq_threaded C.params C.modelParams C.msg C.hasOPK C.kind A'
  have h_fr := genRed_eq_fresh C.params C.modelParams C.msg C.hasOPK C.kind A'
  let pe := AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift
    (genPartnering o C.params.aead C.modelParams C.msg C.hasOPK C.kind) A'
  have h₁ :
      |(Pr{let b ← threadedExp C.params C.modelParams C.msg C.hasOPK C.kind A'}[b = true]).toReal
        - 1 / 2| ≤
      |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| +
        genFreshAdvantage C.params (genRed C.params C.modelParams C.msg C.hasOPK C.kind A') := by
    rw [h_thr, h_fr, genFreshAdvantage]
    let g := genRed C.params C.modelParams C.msg C.hasOPK C.kind A'
    have htri := abs_sub_abs_le_abs_sub
      ((Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal - 1 / 2)
      ((Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal - 1 / 2)
    have heq :
        ((Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal - 1 / 2) -
        ((Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal - 1 / 2) =
        (Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal -
        (Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal := by
      ring
    rw [heq] at htri
    linarith
  have hg0 := genFreshAdvantage_genRed_eq_zero C.params C.modelParams C.msg C.hasOPK C.kind
    hFault.x25519Secret hFault.pkFrom hFault.encapsTotal hFault.ctRef A' β
    (dropReplays_within C.params C.modelParams C.msg C.hasOPK C.kind C.consts A β hβ)
    hFault.drawsFresh
  rw [hg0, add_zero] at h₁
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_dh C.toModelSetting (ε_dhAgree := 1 / 2 ^ 250)
    (code_dhReqs C.params hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom hFault.skFrom
      hFault.ctFrom hFault.ctRef hFault.encapsTotal hFault.decapsTotal hFault.signTotal H hH
      Dom hRng hSigRng hCoins (coinsDrawsUniform_of_fresh (le_max_left 1 _) hFault.drawsFresh)
      hFault.pqKeyShape)
    A' β (dropReplays_within C.params C.modelParams C.msg C.hasOPK C.kind C.consts A β hβ)
  dsimp only [Protocols.Models.PQXDHGen.UAKE.UakeSetting.advantage,
    UakeCodeSetting.toModelSetting] at h₂
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : C.advantage A ≤
      |(Pr{let b ← threadedExp C.params C.modelParams C.msg C.hasOPK C.kind A'}[b = true]).toReal
        - 1 / 2| + C.faultProb A := h₀
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage codeGood (odhRed₅ A') + C.advIntCtxt_auth_dh A
      + genODHAdvantage codeGood (odhRed₆ A') + C.advIntCtxt_indist_dh A := h₂
  simp only [mul_one_div] at h₂'
  change C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A + C.faultProb A
  linarith

/-- Code-side partnered UAKE bound (`|Pr[fullExp = true] - 1/2|`) on the KEM route, retaining
unbounded fault mass `Pr[⊥]` (fault form of `uakeInitiator_secure_kem_total`; classical only):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind + Pr[⊥]`
For `.oneTime`, `N_KEM = β.ch.opens` and `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`; for
`.lastResort`, `N_KEM = 1` and `coll_KEM = 0`. `Adv_prf,hit` tests fresh-input PRF hits, `p_key =`
`(β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`), and `hβF` ensures a fresh input outside
`totalRespSteps`. `hFault` bundles crate, `SignTotal`, RNG, `ε_kemPub`, and `δ_kem` contracts
(leaving `Pr[⊥]` unbounded). Unpartnered accept wins; revealed partner scores by fair coin; one
tested session, fixed `C.kind`, no corruption, synthetic wrapper (`Security.lean`). -/
theorem uakeInitiator_secure_kem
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
      + C.faultProb A := by
  let _ := C.decMsg
  let _ := C.decC
  obtain ⟨H, hH⟩ := hFault.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hFault.rng
  let o := codeOps C.params.withCodeKeygen
  let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o C.params.aead
      C.modelParams C.msg C.hasOPK C.kind) := dropReplays C.kind A
  have h₀ := refines_abs_sub_half _ _ (codeExp_refines_threaded C.params C.modelParams C.msg
    C.hasOPK C.kind C.consts hFault.x25519Secret hFault.pqKeyShape A)
  rw [threadedStoreExp_eq_dropReplays C.params C.modelParams C.msg C.hasOPK C.kind C.consts A] at h₀
  have h_thr := genRed_eq_threaded C.params C.modelParams C.msg C.hasOPK C.kind A'
  have h_fr := genRed_eq_fresh C.params C.modelParams C.msg C.hasOPK C.kind A'
  let pe := AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift
    (genPartnering o C.params.aead C.modelParams C.msg C.hasOPK C.kind) A'
  have h₁ :
      |(Pr{let b ← threadedExp C.params C.modelParams C.msg C.hasOPK C.kind A'}[b = true]).toReal
        - 1 / 2| ≤
      |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| +
        genFreshAdvantage C.params (genRed C.params C.modelParams C.msg C.hasOPK C.kind A') := by
    rw [h_thr, h_fr, genFreshAdvantage]
    let g := genRed C.params C.modelParams C.msg C.hasOPK C.kind A'
    have htri := abs_sub_abs_le_abs_sub
      ((Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal - 1 / 2)
      ((Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal - 1 / 2)
    have heq :
        ((Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal - 1 / 2) -
        ((Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal - 1 / 2) =
        (Pr{let b ← GenFreshExp C.params g true}[b = true]).toReal -
        (Pr{let b ← GenFreshExp C.params g false}[b = true]).toReal := by
      ring
    rw [heq] at htri
    linarith
  have hg0 := genFreshAdvantage_genRed_eq_zero C.params C.modelParams C.msg C.hasOPK C.kind
    hFault.x25519Secret hFault.pkFrom hFault.encapsTotal hFault.ctRef A' β
    (dropReplays_within C.params C.modelParams C.msg C.hasOPK C.kind C.consts A β hβ)
    hFault.drawsFresh
  rw [hg0, add_zero] at h₁
  have h₂ := Protocols.Models.PQXDHGen.pqxdh_secure_kem C.toModelSetting C.toModelKemSpace β
    (ε_kemPub := ε_kemPub) (δ_kem := (δ_kem : ℝ≥0∞))
    (code_pqReqs C.params hFault.x25519Secret hFault.x25519Agreement hFault.pkFrom hFault.ctRef
      hFault.ctRoundTrip hFault.encapsTotal hFault.signTotal H hH Dom hRng hSigRng hCoins
      (coinsDrawsUniform_of_fresh (le_max_left 1 _) hFault.drawsFresh) hFault.pqKeyShape
      ε_kemPub hFault.pkMaxProb δ_kem hFault.deltaCorrect β hβF)
    A' (dropReplays_within C.params C.modelParams C.msg C.hasOPK C.kind C.consts A β hβ)
  dsimp only [Protocols.Models.PQXDHGen.UAKE.UakeSetting.advantage,
    Protocols.Models.PQXDHGen.UAKE.UakeSetting.sessionKeyHitBound,
    UakeCodeSetting.toModelSetting, UakeCodeSetting.toModelKemSpace] at h₂
  unfold AKE.UAKE.partneredAdvantage at h₂
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton] at h₂
  have h₀' : C.advantage A ≤
      |(Pr{let b ← threadedExp C.params C.modelParams C.msg C.hasOPK C.kind A'}[b = true]).toReal
        - 1 / 2| + C.faultProb A := h₀
  have hcard : (Fintype.card codeTypes.Key : ℝ) ^ 3 = 2 ^ 768 := by
    have hc : Fintype.card codeTypes.Key = 2 ^ 256 := card_key
    rw [hc, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [ENNReal.coe_toReal] at h₂
  have h₂' : |(Pr{let b ← pe}[b = true]).toReal - 1 / 2| ≤
      C.advSig_kem A + β.kemCollisionTerm C.kind ε_kemPub
      + (β.numKemKeys C.kind : ℝ) * (δ_kem : ℝ)
      + (β.numKemKeys C.kind : ℝ) * (C.advIndCCA_auth A β + C.advPRF_auth A β)
      + C.advIntCtxt_auth_kem A
      + (β.numKemKeys C.kind : ℝ) *
          (C.advIndCCA_indist A β + C.advPRF_indist A β
           + C.advPRF_hit A β
           + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card codeTypes.Key : ℝ) ^ 3)
      + C.advIntCtxt_indist_kem A := h₂
  dsimp only [UakeCodeSetting.sessionKeyHitBound]
  rw [← hcard]
  linarith

/-- The code-side experiment loses no probability mass (`Pr[⊥] = 0`).

Under the curve, `libcrux`, signature (`SignatureContracts`), HKDF, and UUID totality contracts,
`fullExp` panics or diverges with probability `0` when `P.pqKeygen` produces Kyber1024-shaped
pairs, both generator views are total on a domain `Dom` containing `support P.coins`, both
addresses `prm.a` and `prm.b` fit in memory (`AddressFitsInMemory`), and `A` sends only fitting
messages (`A.SendsFittingCodeMessages`). The proof is deferred. -/
theorem fullExp_noLostMass [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages) :
    rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A) = 0 := by
  sorry

/-- No-fault corollary of `uakeInitiator_secure_dh`, restated as `pqxdh_secure_dh_extracted`
(`|Pr[fullExp = true] - 1/2|`, DH route, `Pr[⊥] = 0`, classical adversaries only):
  `Adv(A) ≤ Adv_sig + q_step / 2^250`
          `+ Adv_odh,auth + Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind`
Here `q_step = β.ch.steps` and `x25519PointBound = 2⁻²⁵⁰` bounds ephemeral X25519 agreement hits.
`hExt` assumes crate, RNG, and address contracts (no KEM hardness assumed) so, for adversaries
sending fitting messages (`hA`), `Pr[⊥] = 0`. Unpartnered accept wins directly; revealed partner
scores by fair coin. Each `Adv_*` wraps `A` in `dropReplays` (replays filtered for `.lastResort`,
no runtime claim); one tested session, fixed `C.kind`, no corruption (`Security.lean`). -/
theorem uakeInitiator_secure_dh_total
    (C : UakeCodeSetting) (β : AKE.UAKE.Budget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingCodeMessages) (hβ : A.Within β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A + C.advODH_indist A
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A := by
  let _ := C.decMsg
  let hS := signatureContracts_of_contracts hExt.x25519Secret hExt.sha512
  have hFault : C.DHFaultContracts β :=
    { x25519Secret := hExt.x25519Secret
      x25519Agreement := hExt.x25519Agreement
      pkFrom := hExt.pkFrom
      skFrom := hExt.skFrom
      ctFrom := hExt.ctFrom
      ctRef := hExt.ctRef
      encapsTotal := hExt.encapsTotal
      decapsTotal := hExt.decapsTotal
      signTotal := hS.signTotal
      hkdf := hExt.hkdf
      rng := hExt.rng
      pqKeyShape := hExt.pqKeyShape
      drawsFresh := hExt.drawsFresh }
  have h := uakeInitiator_secure_dh C β hFault A hβ
  obtain ⟨H, hH⟩ := hExt.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hExt.rng
  have hfail : C.faultProb A = 0 := by
    rw [UakeCodeSetting.faultProb, fullExp_noLostMass C.params C.modelParams C.msg C.hasOPK C.kind
      C.consts hExt.x25519Secret hExt.x25519Agreement hExt.pkFrom hExt.skFrom hExt.ctFrom
      hExt.ctRef hExt.encapsTotal hExt.decapsTotal hS H hH hExt.uuid Dom hRng hSigRng hCoins
      hExt.pqKeyShape hExt.addrFits A hA, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

/-- No-fault corollary of `uakeInitiator_secure_kem`, restated as `pqxdh_secure_kem_extracted`
(`|Pr[fullExp = true] - 1/2|`, KEM route, `Pr[⊥] = 0`, classical adversaries only):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind`
For `.oneTime`, `N_KEM = β.ch.opens` and `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`; for
`.lastResort`, `N_KEM = 1` and `coll_KEM = 0`. `Adv_prf,hit` tests fresh-input PRF hits, `p_key =`
`(β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`), and `hβF` ensures a fresh input outside
`totalRespSteps`. `hKem` gives KEM upper bounds `ε_kemPub`, `δ_kem`; `hExt` and fitting-message `hA`
imply `Pr[⊥] = 0`. Unpartnered accept wins; revealed partner scores by fair coin; one tested
session, fixed `C.kind`, no corruption, no `RevealRand`, synthetic wrapper (`Security.lean`). -/
theorem uakeInitiator_secure_kem_total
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
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A := by
  let _ := C.decMsg
  let hS := signatureContracts_of_contracts hExt.x25519Secret hExt.sha512
  have hFault : C.KemFaultContracts β ε_kemPub δ_kem :=
    { x25519Secret := hExt.x25519Secret
      x25519Agreement := hExt.x25519Agreement
      pkFrom := hExt.pkFrom
      ctRef := hExt.ctRef
      ctRoundTrip := hKem.ctRoundTrip
      encapsTotal := hExt.encapsTotal
      signTotal := hS.signTotal
      hkdf := hExt.hkdf
      rng := hExt.rng
      pqKeyShape := hExt.pqKeyShape
      pkMaxProb := hKem.pkMaxProb
      deltaCorrect := hKem.deltaCorrect
      drawsFresh := hExt.drawsFresh }
  have h := uakeInitiator_secure_kem C β hFault A hβ hβF
  obtain ⟨H, hH⟩ := hExt.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hExt.rng
  have hfail : C.faultProb A = 0 := by
    rw [UakeCodeSetting.faultProb, fullExp_noLostMass C.params C.modelParams C.msg C.hasOPK C.kind
      C.consts hExt.x25519Secret hExt.x25519Agreement hExt.pkFrom hExt.skFrom hExt.ctFrom
      hExt.ctRef hExt.encapsTotal hExt.decapsTotal hS H hH hExt.uuid Dom hRng hSigRng hCoins
      hExt.pqKeyShape hExt.addrFits A hA, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

end

end Protocols.PQXDH

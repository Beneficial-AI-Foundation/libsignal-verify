/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.BAKE.Experiment
import Protocols.PQXDH.Security.Premises
import Protocols.Models.PQXDHGen.BAKE.Security

/-!
# Code-side BAKE advantage bounds, fixed-kind recovery, and replay uniqueness

This file states the code-side local BAKE advantage bounds over `bakeCodeScheme` (which runs
unmodified `Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`
against the persistent store `BakeCodeStore`). Like the model layer, it adapts the mixed-prekey
and epoch-rotation setting of Hashimoto, Katsumata, and Wiggers (ePrint 2025/040) to a local
experiment (`bakeCodeExp`) with a direct early authentication win before key distinguishing, local
partnering with post-stage queries, and absolute bias `|Pr[bakeCodeExp = true] - 1/2|`:

* `pqxdh_bake_secure_dh_fault` and `pqxdh_bake_secure_kem_fault`: fault-term bounds for
  classical adversaries with mixed prekeys and signed-prekey epoch rotation, using `A.reindex`
  (no separate replay wrapper, because `bakeInitiator` already embeds `ReceiverPrekeyStore`),
  `codeIdAlloc.HasRoom β`, extraction-boundary contracts on outside crates (`x25519-dalek`,
  `libcrux-ml-kem`) and opaque libsignal adapters (`Sha512PartsTotal` on
  `curve25519::sha512_parts` in place of `SignTotal`, and total HKDF on `crypto::hkdf_sha256`),
  and `+ (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal`.
* `bakeCodeExp_noLostMass`: states `Pr[⊥] = 0` under `ExtractedContracts`,
  `A.SendsFittingBakeCodeMessages`, `A.Within β`, and `codeIdAlloc.HasRoom β`.
* `pqxdh_bake_secure_dh_extracted` and `pqxdh_bake_secure_kem_extracted`: no-fault bounds
  combining the fault forms with `bakeCodeExp_noLostMass` over `ExtractedContracts` and
  `ExtractedKEMContracts` (proof bodies without `sorry`; they inherit `sorryAx` from the deferred
  fault forms and `bakeCodeExp_noLostMass`).
* `bakeCodeExp_replay_installs_at_most_once`: unconditional transcript-based replay uniqueness
  across both stages, together with uniqueness of consumed one-time Kyber and EC prekey IDs.
* `pqxdh_bake_recovers_fixed_dh_extracted`, `pqxdh_bake_recovers_fixed_kem_oneTime_extracted`,
  and `pqxdh_bake_recovers_fixed_kem_lastResort_extracted`: fixed-kind recovery at zero rotations
  (`BakeBudget.ofUAKE β`), recovering epoch multiplier `1` for DH and exact `UAKE.mult` /
  `UAKE.collTerm` for `.oneTime` and `.lastResort`.

All seven advantage bounds are stated over a `BakeCodeSetting` `C`, with contract bundles
(`C.DHFaultContracts`, `C.KemFaultContracts`, `C.ExtractedContracts`, `C.KemContracts`), dotted
budget helpers on `BakeBudget` and `AKE.UAKE.Budget`, `x25519PointBound = 1 / 2 ^ 250`, and named
reduction advantage terms delegating to `C.toModelSetting` at `A.reindex`. The advantage
`C.advantage A` is `|Pr[bakeCodeExp = true] - 1/2|`.

## Scope limits

* **Classical adversaries only.** Every bound retains the classical joint signature reduction
  `bakeSigRed` and models no quantum adversaries or quantum oracles.
* **No corruption and no randomness reveal.** Long-term and semi-static corruption queries and
  `RevealRand` are excluded, and `AliceLT` is given to the adversary. The `revealT` oracle returns
  the key of any completed responder session (including partners of the challenge) and marks it
  revealed. If a revealed session partners the challenge (under the local partnering predicate
  rather than BAKE's `safe` predicate), the key-distinguishing stage replaces the guess with a
  fresh random bit. An early authentication win (no accepted partner) is scored before, and
  independently of, that check.
* **Three-message synthetic confirmation wrapper and initiator direction.** Alice accepts on
  Bob's confirmation rather than on send, and the wrapper supplies `(IK_A, IK_B, PK_B)` as
  associated data to `P.aead`. Production puts no public key, prekey ID, or Kyber ciphertext
  into the handshake KDF input. Its message MAC covers the serialized identity keys `IK_A` and
  `IK_B`, but not `PK_B`, a prekey ID, or the Kyber ciphertext, so this wrapper adds context that
  production lacks. The KEM-route bound has no KEM binding term. With no corruption query this
  matches the model, but the bound does not extend to KEM key corruption, where production relies
  on the binding of the KEM shared secret to its public key and ciphertext.
* **Adversary query budget only.** The advantage inequalities assume `A.Within β` on the
  adversary (the proofs of the fault forms and `bakeCodeExp_noLostMass` are deferred). Lean
  states no `IsQueryBoundP` query bounds or running-time bounds on the ten reductions.
* **Single tested session.** The experiment has one challenge initiator session and tests one
  key. No bound for several tested sessions is stated; a hybrid argument would multiply each
  bound by the number of tested sessions.
* **Atomic check-and-mark policy vs. production Rust.** The persistent store models one atomic
  check-and-mark step rather than extracting `message_decrypt_prekey`'s sequential async writes
  (`save_identity`, then conditionally `mark_kyber_pre_key_used` and `remove_pre_key`, then
  `store_session`) or concurrent storage backends. The `KyberPreKeyStore` trait does not
  distinguish one-time from last-resort keys and enforces no policy. Its
  `mark_kyber_pre_key_used` doc comment asks backends to delete a used one-time prekey and to
  keep a last-resort prekey while rejecting a repeated `(kyber_id, signed_id, base_key)` triple.
  When a key is marked used, the in-memory backend `InMemKyberPreKeyStore` deletes no Kyber
  record and rejects a repeated triple for every Kyber ID. A later save under the same ID
  replaces the record via `HashMap::insert` without clearing `base_keys_seen`
  (`Protocols/CONTRACTS.md`, section 25). Prekey IDs are allocated by the client, not by
  libsignal. The model instead marks used one-time keys consumed, logs accepted triples for both
  kinds, and allocates IDs injectively with finite capacity. It also omits 40-state
  `SessionRecord` archive promotion, post-`save_identity` replay checking, and independent
  last-resort rotation outside signed-prekey epochs.
* **Paper differences.** Unlike BAKE's `PreKeyBundleGen` (which resets `D_prek` and `D_{ρ⊥}` per
  epoch and tracks full incoming messages in `D_{ρ⊥}`), `BakeCodeStore` retains prior epochs live,
  allocates per-epoch last-resort keys lazily, and tracks `(kyber_id, signed_id, base_key)`
  triples.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT)
open Protocols.Models.PQXDHGen.BAKE (IdAlloc ReceiverPrekeyStore BakeBudget BakeAdversary
  bakeInitiator bakeEpochMult bakeSpkCollTerm bakeMult bakeCollTerm bakeSigRed bakeOdhRed₅
  bakeOdhRed₆ bakeCcaRed₅ bakeCcaRed₆ bakePrfRed₅ bakePrfRed₆ bakePrfHitRed bakeAeRed₅ bakeAeRed₆
  completedSessionTriples completedOneTimeKyberIds completedOneTimeECIds)

namespace Protocols.PQXDH.BAKE

noncomputable section

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The code-side BAKE experiment loses no probability mass (`Pr[⊥] = 0`) under
`ExtractedContracts`, fitting adversary messages, budget `β`, and ID-allocator capacity
`codeIdAlloc.HasRoom β`. -/
theorem bakeCodeExp_noLostMass [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc))
    (hA : A.SendsFittingBakeCodeMessages)
    (β : BakeBudget) (hβ : A.Within β) (hId : codeIdAlloc.HasRoom β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    rustRuntime.prFail (bakeCodeExp P prm msg cc A) = 0 := by
  sorry

/-! ## Code-side setting, contract bundles, and named bound terms -/

/-- Code-side setting of the extracted BAKE bounds: caller generator and AEAD parameters,
two-party protocol parameters, fixed initiator plaintext, and prekey metadata constants. -/
structure BakeCodeSetting where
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
  /-- Caller-supplied prekey timestamps and bundle metadata. -/
  consts : CodeConsts

/-- Adversary type of a `BakeCodeSetting`. -/
abbrev BakeCodeSetting.Adversary (C : BakeCodeSetting) :=
  letI := C.decMsg
  BakeAdversary (bakeCodeScheme C.params C.modelParams C.msg C.consts)

/-- Extraction-boundary contracts for the fault-form code-side BAKE Diffie–Hellman bound (omits
`UuidTryParseTotal` and `AddressFitsInMemory`, since `Pr[⊥]` is retained). -/
structure BakeCodeSetting.DHFaultContracts (C : BakeCodeSetting) (β : BakeBudget) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  pkFrom : LibcruxPublicKeyTryFrom
  skFrom : LibcruxPrivateKeyTryFrom
  ctFrom : LibcruxCiphertextTryFrom
  ctRef : LibcruxCiphertextAsRef
  encapsTotal : LibcruxKyberEncapsTotal
  decapsTotal : LibcruxKyberDecapsTotal
  sha512 : Sha512PartsTotal
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  rng : ∃ Dom : C.Rand → Prop,
    RngTotal C.params.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal C.params.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support C.params.coins, Dom r
  pqKeyShape : ∀ kp ∈ support C.params.pqKeygen, PQKeyPairShape kp
  drawsFresh : CoinsDrawsFresh C.params (max 1 β.ch.challenges)

/-- Extraction-boundary and KEM contracts for the fault-form code-side BAKE KEM bound (omits
`skFrom`, `ctFrom`, `decapsTotal`, `UuidTryParseTotal`, and `AddressFitsInMemory`). -/
structure BakeCodeSetting.KemFaultContracts (C : BakeCodeSetting) (β : BakeBudget)
    (ε_kemPub : ℝ) (δ_kem : ℝ≥0) : Prop where
  x25519Secret : X25519SecretContract
  x25519Agreement : X25519AgreementContract
  pkFrom : LibcruxPublicKeyTryFrom
  ctRef : LibcruxCiphertextAsRef
  ctRoundTrip : LibcruxCiphertextRoundTrip
  encapsTotal : LibcruxKyberEncapsTotal
  sha512 : Sha512PartsTotal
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

/-- Extraction-boundary and address contracts for the no-fault code-side BAKE bounds
(`ExtractedContracts` for `max 1 β.ch.challenges` generator draws). -/
abbrev BakeCodeSetting.ExtractedContracts (C : BakeCodeSetting) (β : BakeBudget) : Prop :=
  Protocols.PQXDH.ExtractedContracts C.params C.modelParams (max 1 β.ch.challenges)

/-- Code-side KEM contracts: ciphertext round trip, KEM public-key point-mass upper bound
`ε_kemPub`, and decapsulation-error upper bound `δ_kem` (`ExtractedKEMContracts`). -/
abbrev BakeCodeSetting.KemContracts (C : BakeCodeSetting) (ε_kemPub : ℝ) (δ_kem : ℝ≥0) : Prop :=
  ExtractedKEMContracts C.params ε_kemPub δ_kem

section CodeBoundTerms

attribute [local instance] BakeCodeSetting.decMsg BakeCodeSetting.decC

/-- The abstract `BakeSetting` matching a code-side setting: `codeTypes`,
`codeOps C.params.withCodeKeygen`, `C.params.aead`, `codeIdAlloc`, and the code predicates. -/
def BakeCodeSetting.toModelSetting (C : BakeCodeSetting) :
    Protocols.Models.PQXDHGen.BAKE.BakeSetting where
  t := codeTypes
  Msg := C.Msg
  C := C.C
  ops := codeOps C.params.withCodeKeygen
  aead := C.params.aead
  params := C.modelParams
  alloc := codeIdAlloc
  msg := C.msg
  validEC := codeValid
  validPQ := codeShape
  goodBytes := codeGood
  validCT := codeCipher

/-- The abstract `BakeKemSpace` matching a code-side setting (`Key`, `keyToSlice`,
`codeFreshIn`). -/
def BakeCodeSetting.toModelKemSpace (C : BakeCodeSetting) :
    Protocols.Models.PQXDHGen.BAKE.BakeKemSpace C.toModelSetting where
  fintypeKey := inferInstanceAs (Fintype Key)
  KeySpace := Key
  encodeSS := keyToSlice
  freshIn := codeFreshIn

/-- Code-side BAKE experiment advantage `|Pr[bakeCodeExp = true] - 1/2|` (`Adv(A)`). -/
def BakeCodeSetting.advantage (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  bakeCodeAdvantage C.params C.modelParams C.msg C.consts A

/-- Probability that the code-side BAKE experiment panics or does not terminate (`Pr[⊥]`). -/
def BakeCodeSetting.faultProb (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  (rustRuntime.prFail (bakeCodeExp C.params C.modelParams C.msg C.consts A)).toReal

/-- Upper bound on the probability that a random 768-bit session-key triple collides with a logged
derivation (`p_key`): `(β.ch.steps + β.po.steps) / 2 ^ 768`, which may exceed `1`. -/
def BakeCodeSetting.sessionKeyHitBound (_C : BakeCodeSetting) (β : AKE.UAKE.Budget) : ℝ :=
  (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768

/-- Joint signature unforgeability advantage of the Diffie–Hellman route (`Adv_sig`) on
`A.reindex`. -/
def BakeCodeSetting.advSig_dh (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advSig_dh A.reindex

/-- Challenge-stage (authentication) ODH advantage (`Adv_odh,auth`) on `A.reindex`. -/
def BakeCodeSetting.advODH_auth (C : BakeCodeSetting) (A : C.Adversary) (β : BakeBudget) : ℝ :=
  C.toModelSetting.advODH_auth A.reindex β

/-- Two-stage (key-indistinguishability) ODH advantage (`Adv_odh,ind`) on `A.reindex`. -/
def BakeCodeSetting.advODH_indist (C : BakeCodeSetting) (A : C.Adversary) (β : BakeBudget) : ℝ :=
  C.toModelSetting.advODH_indist A.reindex β

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage of the DH route
(`Adv_intctxt,auth`) on `A.reindex`. -/
def BakeCodeSetting.advIntCtxt_auth_dh (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_auth_dh A.reindex

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage of the DH route
(`Adv_intctxt,ind`) on `A.reindex`. -/
def BakeCodeSetting.advIntCtxt_indist_dh (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_indist_dh A.reindex

/-- Joint signature unforgeability advantage of the KEM route (`Adv_sig`) on `A.reindex`. -/
def BakeCodeSetting.advSig_kem (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advSig_kem A.reindex

/-- Challenge-stage (authentication) KEM IND-CCA advantage (`Adv_cca,auth`) on `A.reindex`,
guessing among `n` challenge-stage KEM keys. -/
def BakeCodeSetting.advIndCCA_auth (C : BakeCodeSetting) (A : C.Adversary) (n : ℕ) : ℝ :=
  C.toModelSetting.advIndCCA_auth C.toModelKemSpace A.reindex n

/-- Two-stage (key-indistinguishability) KEM IND-CCA advantage (`Adv_cca,ind`) on `A.reindex`,
guessing among `n` challenge-stage KEM keys. -/
def BakeCodeSetting.advIndCCA_indist (C : BakeCodeSetting) (A : C.Adversary) (n : ℕ) : ℝ :=
  C.toModelSetting.advIndCCA_indist C.toModelKemSpace A.reindex n

/-- Challenge-stage (authentication) KDF PRF advantage (`Adv_prf,auth`) on `A.reindex`, guessing
among `n` challenge-stage KEM keys. -/
def BakeCodeSetting.advPRF_auth (C : BakeCodeSetting) (A : C.Adversary) (n : ℕ) : ℝ :=
  C.toModelSetting.advPRF_auth C.toModelKemSpace A.reindex n

/-- Two-stage (key-indistinguishability) KDF PRF advantage (`Adv_prf,ind`) on `A.reindex`,
guessing among `n` challenge-stage KEM keys. -/
def BakeCodeSetting.advPRF_indist (C : BakeCodeSetting) (A : C.Adversary) (n : ℕ) : ℝ :=
  C.toModelSetting.advPRF_indist C.toModelKemSpace A.reindex n

/-- Fresh-input KDF PRF collision-detection advantage (`Adv_prf,hit`) on `A.reindex`, guessing
among `n` challenge-stage KEM keys. -/
def BakeCodeSetting.advPRF_hit (C : BakeCodeSetting) (A : C.Adversary) (n : ℕ) : ℝ :=
  C.toModelSetting.advPRF_hit C.toModelKemSpace A.reindex n

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage of the KEM route
(`Adv_intctxt,auth`) on `A.reindex`. -/
def BakeCodeSetting.advIntCtxt_auth_kem (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_auth_kem A.reindex

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage of the KEM route
(`Adv_intctxt,ind`) on `A.reindex`. -/
def BakeCodeSetting.advIntCtxt_indist_kem (C : BakeCodeSetting) (A : C.Adversary) : ℝ :=
  C.toModelSetting.advIntCtxt_indist_kem A.reindex

end CodeBoundTerms

/-- Code-side local BAKE advantage bound (`|Pr[bakeCodeExp = true] - 1/2|`) on the DH route,
retaining fault mass `Pr[⊥]` (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + q_step / 2^250 + coll_SPK`
          `+ E_ch · Adv_odh,auth + E_ch · Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind + Pr[⊥]`
Here `q_step = β.ch.steps`, `E_ch = 1 + β.ch.rotates`, `x25519PointBound = 2⁻²⁵⁰`,
`coll_SPK = (E_ch · β.ch.rotates + β.po.rotates) / 2^250`, and `Pr[⊥]` is panic or divergence
mass. `hFault` assumes outside-crate and RNG contracts (leaving `Pr[⊥]` unbounded); `hRoom` grants
`codeIdAlloc` room. Unpartnered accept wins; revealed partner scores by fair coin. Each `Adv_*`
runs on `A.reindex` (no query or runtime bound); one tested session, no corruption (module doc). -/
theorem pqxdh_bake_secure_dh_fault
    (C : BakeCodeSetting) (β : BakeBudget) (hFault : C.DHFaultContracts β)
    (A : C.Adversary) (hβ : A.Within β) (hRoom : codeIdAlloc.HasRoom β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A
      + C.faultProb A := by
  sorry

/-- Code-side local BAKE advantage bound (`|Pr[bakeCodeExp = true] - 1/2|`) on the KEM route,
retaining fault mass `Pr[⊥]` (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind + Pr[⊥]`
Here `N_KEM = β.ch.opens`, `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`, `Adv_prf,hit` tests
fresh-input PRF hits against logged derivations, `p_key = (β.ch.steps + β.po.steps) / 2^768`
(`2^768 = |Key|³` for three 256-bit keys), and `Pr[⊥]` is panic/divergence mass. `hFault` bundles
crate/RNG contracts with `ε_kemPub` and `δ_kem` (leaving `Pr[⊥]` unbounded); `hβF` ensures a fresh
input outside `totalRespSteps = β.ch.steps + β.po.steps`. Unpartnered accept wins; revealed partner
scores by fair coin; no query or runtime bound, one tested session, no corruption (module doc). -/
theorem pqxdh_bake_secure_kem_fault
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
      + C.faultProb A := by
  sorry

/-- Code-side local BAKE advantage bound (`|Pr[bakeCodeExp = true] - 1/2|`) on the DH route with
`Pr[⊥] = 0` (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + q_step / 2^250 + coll_SPK`
          `+ E_ch · Adv_odh,auth + E_ch · Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind`
Same bound as `pqxdh_bake_secure_dh_fault` with `Pr[⊥] = 0`: `q_step = β.ch.steps`,
`E_ch = 1 + β.ch.rotates`, `x25519PointBound = 2⁻²⁵⁰`, and `coll_SPK = (E_ch · β.ch.rotates +`
`β.po.rotates) / 2^250`. `hExt` adds UUID and address bounds so, for adversaries sending fitting
messages (`hA`), `Pr[⊥] = 0`; `hRoom` grants allocator room. Unpartnered accept wins; revealed
partner scores by fair coin; no query or runtime bound, one test session (see module docstring). -/
theorem pqxdh_bake_secure_dh_extracted
    (C : BakeCodeSetting) (β : BakeBudget) (hExt : C.ExtractedContracts β)
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within β) (hRoom : codeIdAlloc.HasRoom β) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound + β.spkCollisionTerm x25519PointBound
      + (β.numChallengeEpochs : ℝ) * C.advODH_auth A β
      + (β.numChallengeEpochs : ℝ) * C.advODH_indist A β
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A := by
  have hFault : C.DHFaultContracts β :=
    { x25519Secret := hExt.x25519Secret
      x25519Agreement := hExt.x25519Agreement
      pkFrom := hExt.pkFrom
      skFrom := hExt.skFrom
      ctFrom := hExt.ctFrom
      ctRef := hExt.ctRef
      encapsTotal := hExt.encapsTotal
      decapsTotal := hExt.decapsTotal
      sha512 := hExt.sha512
      hkdf := hExt.hkdf
      rng := hExt.rng
      pqKeyShape := hExt.pqKeyShape
      drawsFresh := hExt.drawsFresh }
  have h := pqxdh_bake_secure_dh_fault C β hFault A hβ hRoom
  have hfail : C.faultProb A = 0 := by
    let _ := C.decMsg
    rw [BakeCodeSetting.faultProb, bakeCodeExp_noLostMass C.params C.modelParams C.msg C.consts A
      hA β hβ hRoom hExt, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

/-- Code-side local BAKE advantage bound (`|Pr[bakeCodeExp = true] - 1/2|`) on the KEM route with
`Pr[⊥] = 0` (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind`
Same bound as `pqxdh_bake_secure_kem_fault` with `Pr[⊥] = 0`: `N_KEM = β.ch.opens`, `coll_KEM =`
`(β.ch.opens² + β.po.opens) · ε_kemPub`, `Adv_prf,hit` tests fresh-input PRF hits, and `p_key =`
`(β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`). `hKem` supplies `ε_kemPub` and `δ_kem`;
`hExt` and fitting-message adversary restriction `hA` imply `Pr[⊥] = 0`; `hβF` ensures a fresh
input outside `totalRespSteps = β.ch.steps + β.po.steps`. Unpartnered accept wins; revealed
partner scores by fair coin; no query or runtime bound, one test session (see module docstring). -/
theorem pqxdh_bake_secure_kem_extracted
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
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A := by
  have hFault : C.KemFaultContracts β ε_kemPub δ_kem :=
    { x25519Secret := hExt.x25519Secret
      x25519Agreement := hExt.x25519Agreement
      pkFrom := hExt.pkFrom
      ctRef := hExt.ctRef
      ctRoundTrip := hKem.ctRoundTrip
      encapsTotal := hExt.encapsTotal
      sha512 := hExt.sha512
      hkdf := hExt.hkdf
      rng := hExt.rng
      pqKeyShape := hExt.pqKeyShape
      pkMaxProb := hKem.pkMaxProb
      deltaCorrect := hKem.deltaCorrect
      drawsFresh := hExt.drawsFresh }
  have h := pqxdh_bake_secure_kem_fault C β hFault A hβ hRoom hβF
  have hfail : C.faultProb A = 0 := by
    let _ := C.decMsg
    rw [BakeCodeSetting.faultProb, bakeCodeExp_noLostMass C.params C.modelParams C.msg C.consts A
      hA β hβ hRoom hExt, ENNReal.toReal_zero]
  rw [hfail, add_zero] at h
  exact h

/-- **Global atomic check-and-mark replay uniqueness (code-side, unconditional):**
across every reachable execution of `bakeCodeExpWithEnv` (both stages, including early
authentication wins), every completed responder session installs a distinct
`(kyber_id, signed_id, base_key)` replay triple (`completedSessionTriples.Nodup`), no completed
session lacks a replay triple, and consumed one-time Kyber and EC prekey IDs are each
duplicate-free. -/
theorem bakeCodeExp_replay_installs_at_most_once [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (cc : CodeConsts)
    (A : BakeAdversary (bakeCodeScheme P prm msg cc)) :
    ∀ z ∈ support (bakeCodeExpWithEnv P prm msg cc A),
      (completedSessionTriples z.2).Nodup ∧
      (completedSessionTriples z.2).length =
        (z.2.tSessions.filter fun ts => ts.key.isSome).length ∧
      (completedOneTimeKyberIds z.2.store.store z.2).Nodup ∧
      (completedOneTimeECIds z.2).Nodup := by
  sorry

/-- Zero-rotation code-side local BAKE bound (`|Pr[bakeCodeExp = true] - 1/2|`) on the DH route,
specializing `pqxdh_bake_secure_dh_extracted` at `BakeBudget.ofUAKE β` (classical adversaries):
  `Adv(A) ≤ Adv_sig + q_step / 2^250`
          `+ Adv_odh,auth + Adv_odh,ind + Adv_intctxt,auth + Adv_intctxt,ind`
Here `q_step = β.ch.steps` and `x25519PointBound = 2⁻²⁵⁰`; zero rotations reduce `E_ch` to `1` and
`coll_SPK` to `0`. `hExt` and fitting-message adversary restriction `hA` imply `Pr[⊥] = 0`; `hRoom`
grants allocator room. Proved directly from `pqxdh_bake_secure_dh_extracted` (no new `sorry`).
Unpartnered accept wins; revealed partner scores by fair coin; no query or runtime bound, one
tested session, no corruption, no `RevealRand`, synthetic wrapper (see the module docstring). -/
theorem pqxdh_bake_recovers_fixed_dh_extracted
    (C : BakeCodeSetting) (β : AKE.UAKE.Budget)
    (hExt : C.ExtractedContracts (BakeBudget.ofUAKE β))
    (A : C.Adversary) (hA : A.SendsFittingBakeCodeMessages)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (hRoom : codeIdAlloc.HasRoom (BakeBudget.ofUAKE β)) :
    C.advantage A ≤
      C.advSig_dh A + (β.ch.steps : ℝ) * x25519PointBound
      + C.advODH_auth A (BakeBudget.ofUAKE β) + C.advODH_indist A (BakeBudget.ofUAKE β)
      + C.advIntCtxt_auth_dh A + C.advIntCtxt_indist_dh A := by
  have hmain := pqxdh_bake_secure_dh_extracted C (BakeBudget.ofUAKE β) hExt A hA hβ hRoom
  dsimp only [BakeBudget.numChallengeEpochs, BakeBudget.spkCollisionTerm] at hmain
  simpa [bakeEpochMult, bakeSpkCollTerm, BakeBudget.ofUAKE] using hmain

/-- Zero-rotation one-time-prekey code-side local BAKE bound (`|Pr[bakeCodeExp = true] - 1/2|`) on
the KEM route, specializing `pqxdh_bake_secure_kem_extracted` (classical adversaries only):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth`
          `+ Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,auth + Adv_intctxt,ind`
Same shape as `pqxdh_bake_secure_kem_extracted` for zero-rotation `.oneTime` budgets:
`N_KEM = β.ch.opens`, `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`, `Adv_prf,hit` tests
fresh-input PRF hits, `p_key = (β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`). `hKem`
supplies `ε_kemPub`, `δ_kem`; `hExt` and fitting-message `hA` imply `Pr[⊥] = 0`; `hβF` ensures a
fresh input outside `totalRespSteps`. `_hKind` is kept for `.lastResort` symmetry (unused in proof
from `pqxdh_bake_secure_kem_extracted`). One tested session, no corruption (module docstring). -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted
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
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A := by
  exact pqxdh_bake_secure_kem_extracted C (BakeBudget.ofUAKE β) hExt hKem A hA hβ hRoom hβF

/-- Zero-rotation last-resort-prekey code-side local BAKE bound (`|Pr[bakeCodeExp = true] - 1/2|`)
on the KEM route, collapsing `N_KEM` to `1` and `coll_KEM` to `0` (classical adversaries only):
  `Adv(A) ≤ Adv_sig + δ_kem + Adv_cca,auth + Adv_cca,ind + Adv_prf,auth + Adv_prf,ind`
          `+ Adv_prf,hit + p_key + Adv_intctxt,auth + Adv_intctxt,ind`
Lean keeps `.lastResort`-indexed defs (`N_KEM = 1`, `coll_KEM = 0`) for uniform UAKE recovery.
Here `hKem` supplies `ε_kemPub` and `δ_kem`, `Adv_prf,hit` tests fresh-input PRF hits, `p_key =`
`(β.ch.steps + β.po.steps) / 2^768` (`2^768 = |Key|³`), `hExt` and fitting-message `hA` imply
`Pr[⊥] = 0`, `hKind` fixes `.lastResort` (at most one generation across both stages), and `hβF`
ensures a fresh input outside `totalRespSteps`. Unpartnered accept wins; revealed partner scores
by fair coin; no query or runtime bound, one tested session, no corruption (module docstring). -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted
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
      + C.advIntCtxt_auth_kem A + C.advIntCtxt_indist_kem A := by
  sorry

end

end Protocols.PQXDH.BAKE

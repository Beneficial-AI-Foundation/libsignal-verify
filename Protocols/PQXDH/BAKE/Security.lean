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

This file states the code-side BAKE advantage bounds over `bakeCodeScheme` (which runs unmodified
`Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted` against the
persistent store `BakeCodeStore`):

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

/-- **Code-side BAKE advantage bound with fault term: Diffie-Hellman route, classical adversaries
only.**

  `Adv(A) ≤ ε_sig + q_B / 2^250 + ((1 + r_ch) · r_ch + r_po) / 2^250`
          `+ (1 + r_ch) · ε_odh,5 + (1 + r_ch) · ε_odh,6`
          `+ ε_ae,5 + ε_ae,6 + Pr[⊥]`.

Covers mixed one-time/last-resort prekeys, optional one-time EC prekeys, and signed-prekey epoch
rotation under `A.Within β` and `codeIdAlloc.HasRoom β`, using `A.reindex` and external curve,
`libcrux`, SHA-512, HKDF, and generator contracts. No corruption, no `RevealRand`, synthetic
three-message confirmation wrapper, and query budget `β` on `A` only (no `IsQueryBoundP` query
bounds or running-time bounds are stated on the ten reductions). -/
theorem pqxdh_bake_secure_dh_fault [DecidableEq Msg] [DecidableEq C]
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
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal := by
  sorry

/-- **Code-side BAKE advantage bound with fault term: KEM route, classical adversaries only.**

  `Adv(A) ≤ ε_sig + coll`
          `+ N · (δ + ε_cca,5 + ε_cca,6 + ε_prf,5 + ε_prf,6 + ε_hit + s / 2^768)`
          `+ ε_ae,5 + ε_ae,6 + Pr[⊥]`

with `N = bakeMult β = β.ch.opens` and `coll = bakeCollTerm β εpk`. Covers mixed prekeys,
optional one-time EC prekeys, and epoch rotation under `A.Within β`, `codeIdAlloc.HasRoom β`,
and `β.ch.steps + β.po.steps + 1 < 2 ^ 768`. Classical adversaries only (`bakeSigRed` is
classical); no corruption, no `RevealRand`, synthetic confirmation wrapper, and query budget `β`
on `A` only (no `IsQueryBoundP` query bounds or running-time bounds are stated on the ten
reductions). -/
theorem pqxdh_bake_secure_kem_fault [DecidableEq Msg] [DecidableEq C]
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
      + (rustRuntime.prFail (bakeCodeExp P prm msg cc A)).toReal := by
  sorry

/-- **Code-side BAKE advantage bound (no fault term): Diffie-Hellman route, classical adversaries
only.**

Combines `pqxdh_bake_secure_dh_fault` with `bakeCodeExp_noLostMass` over
`ExtractedContracts P prm (max 1 β.ch.challenges)` to eliminate the `Pr[⊥]` term (proof body
without `sorry`; inherits `sorryAx` from `pqxdh_bake_secure_dh_fault` and
`bakeCodeExp_noLostMass`). -/
theorem pqxdh_bake_secure_dh_extracted [DecidableEq Msg] [DecidableEq C]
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') := by
  obtain ⟨H, hH⟩ := hC.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  have h := pqxdh_bake_secure_dh_fault P prm msg cc
    hC.x25519Secret hC.x25519Agreement hC.pkFrom hC.skFrom hC.ctFrom hC.ctRef
    hC.encapsTotal hC.decapsTotal hC.sha512 H hH
    Dom hRng hSigRng hCoins hC.pqKeyShape A β hβ hId hC.drawsFresh
  have hfail := bakeCodeExp_noLostMass P prm msg cc A hA β hβ hId hC
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

/-- **Code-side BAKE advantage bound (no fault term): KEM route, classical adversaries only.**

Combines `pqxdh_bake_secure_kem_fault` with `bakeCodeExp_noLostMass` over
`ExtractedContracts P prm (max 1 β.ch.challenges)` and `ExtractedKEMContracts P εpk δ` to
eliminate the `Pr[⊥]` term (proof body without `sorry`; inherits `sorryAx` from
`pqxdh_bake_secure_kem_fault` and `bakeCodeExp_noLostMass`). -/
theorem pqxdh_bake_secure_kem_extracted [DecidableEq Msg] [DecidableEq C]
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') := by
  obtain ⟨H, hH⟩ := hC.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  have h := pqxdh_bake_secure_kem_fault P prm msg cc
    hC.x25519Secret hC.x25519Agreement hC.pkFrom hC.ctRef
    hKem.ctRoundTrip hC.encapsTotal hC.sha512 H hH
    Dom hRng hSigRng hCoins hC.pqKeyShape εpk hKem.pkMaxProb δ hKem.deltaCorrect
    A β hβ hId hβF hC.drawsFresh
  have hfail := bakeCodeExp_noLostMass P prm msg cc A hA β hβ hId hC
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hfail, ENNReal.toReal_zero, add_zero] at h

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

/-- **Code-side fixed-kind recovery (DH route, zero rotations):** specializes
`pqxdh_bake_secure_dh_extracted` at `BakeBudget.ofUAKE β`, recovering epoch multiplier `1` (proof
body without `sorry`; inherits `sorryAx` from `pqxdh_bake_secure_dh_extracted`). -/
theorem pqxdh_bake_recovers_fixed_dh_extracted [DecidableEq Msg] [DecidableEq C]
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A') := by
  have hmain := pqxdh_bake_secure_dh_extracted P prm msg cc A hA (BakeBudget.ofUAKE β) hβ hId hC
  simpa [bakeEpochMult, bakeSpkCollTerm, BakeBudget.ofUAKE] using hmain

/-- **Code-side fixed-kind recovery (KEM route, `.oneTime`, zero rotations):** specializes
`pqxdh_bake_secure_kem_extracted` at `BakeBudget.ofUAKE β`, recovering
`UAKE.mult .oneTime β` and `UAKE.collTerm .oneTime β εpk` identically (proof body without `sorry`;
inherits `sorryAx` from `pqxdh_bake_secure_kem_extracted`). -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime_extracted [DecidableEq Msg] [DecidableEq C]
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') := by
  exact pqxdh_bake_secure_kem_extracted P prm msg cc A hA (BakeBudget.ofUAKE β) hβ hId hβF hC
    εpk δ hKem

/-- **Code-side fixed-kind recovery (KEM route, `.lastResort`, zero rotations):** separate
lifetime at-most-one-generation theorem recovering exact `UAKE.mult .lastResort β = 1` and
`UAKE.collTerm .lastResort β εpk = 0` (even when the single last-resort generation happens in the
post-challenge stage). -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort_extracted [DecidableEq Msg] [DecidableEq C]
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A') := by
  sorry

end

end Protocols.PQXDH.BAKE

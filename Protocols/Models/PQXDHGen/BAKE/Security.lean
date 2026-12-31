/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Reductions

/-!
# Model-side BAKE security bounds, fixed-kind recovery, and replay uniqueness

This file states the model-level mixed-prekey and epoch-rotation security bounds for
`bakeInitiator`, their fixed-kind recovery corollaries, and the global atomic check-and-mark
replay and store-validity invariants. It is a local BAKE adaptation citing Hashimoto, Katsumata,
and Wiggers (*Bundled Authenticated Key Exchange: A Concrete Treatment of (Post-Quantum) Signal's
Handshake Protocol*, ePrint 2025/040) for the mixed-prekey and epoch-rotation setting; unlike the
paper's Algorithm 1 and `safePQXDH` predicate, `BakeExp` grants a direct early authentication win
before key distinguishing, uses local partnering with post-stage queries, and measures absolute
guess bias `|Pr[BakeExp = true] - 1/2|`:

* `pqxdh_bake_secure_dh`: Diffie-Hellman bound with epoch guessing factor
  `bakeEpochMult β = 1 + β.ch.rotates`, cross-epoch signed-prekey collision term
  `bakeSpkCollTerm β εecpk = ((1 + β.ch.rotates) * β.ch.rotates + β.po.rotates) * εecpk`
  under `EcSpkUnpredictable o εecpk`, and unified query budget `β`. It uses a `BakeSetting` `S`,
  `BakeDHAssumptions`, the budget terms `β.numChallengeEpochs` and `β.spkCollisionTerm`, and the
  named terms `S.advSig_dh`, `S.advODH_auth`, `S.advODH_indist`, `S.advIntCtxt_auth_dh`, and
  `S.advIntCtxt_indist_dh`. The advantage `S.advantage A` is `|Pr[BakeExp = true] - 1/2|`.
* `pqxdh_bake_secure_kem`: KEM-route bound over `BakeSetting`, `BakeKemSpace`, and
  `BakeKemAssumptions` with unified Kyber guessing factor `β.numKemKeys = bakeMult β = β.ch.opens`
  and collision term `β.kemCollisionTerm ε_kemPub = (β.ch.opens ^ 2 + β.po.opens) * ε_kemPub`
  (lazy per-epoch last-resort allocation guarantees at most one fresh Kyber generation per
  `openT`).
* `pqxdh_bake_recovers_fixed_dh` and `pqxdh_bake_recovers_fixed_kem_oneTime`: direct
  specializations at `BakeBudget.ofUAKE β` (`rotates = 0`) with proof bodies without `sorry`,
  derived directly from the unified bounds (inheriting `sorryAx` from `pqxdh_bake_secure_dh` /
  `pqxdh_bake_secure_kem`; `bakeEpochMult = 1`, `bakeMult = UAKE.mult .oneTime β`,
  `bakeCollTerm = UAKE.collTerm .oneTime β εpk`).
* `pqxdh_bake_recovers_fixed_kem_lastResort`: separate last-resort recovery theorem using the
  lifetime at-most-one-generation invariant across both stages to recover exact
  `UAKE.mult .lastResort β = 1` and `UAKE.collTerm .lastResort β εpk = 0`.
* `bakeExp_replay_installs_at_most_once`: unconditional transcript-based replay uniqueness across
  both stages, together with uniqueness of consumed one-time Kyber and EC prekey IDs.
* `bakeExp_store_valid`: global store-validity invariant under `A.Within β` and `alloc.HasRoom β`,
  together with `Perm` agreement between `completedSessionTriples` and `store.usedReplays`.

## Scope limits

* **Classical adversaries only.** Both bounds keep the classical joint signature reduction
  `bakeSigRed` on the right-hand side and model no quantum adversaries or quantum oracles.
* **No corruption and no randomness reveal.** Long-term and semi-static corruption queries are
  excluded from this model, and `AliceLT` is handed to the adversary as in the UAKE experiment.
  The `revealT` oracle returns the key of any completed responder session (including partners of
  the challenge) and marks it revealed. If a revealed session partners the challenge (under the
  local `π.partner` predicate rather than BAKE's `safe` predicate), the key-distinguishing stage
  replaces the guess with a fresh random bit. An early authentication win (no accepted partner)
  is scored before, and independently of, that check.
* **Three-message synthetic confirmation wrapper.** Alice accepts on Bob's confirmation rather
  than asynchronously on send, and the wrapper passes `(IK_A, IK_B, PK_B)` as associated data.
  Production's handshake KDF input contains none of these keys and not the Kyber ciphertext. Its
  message MAC (`compute_mac` in `rust/protocol/src/protocol.rs`) covers the serialized identity
  keys `IK_A` and `IK_B` but neither `PK_B` nor the Kyber ciphertext. The KEM-route bound has no
  KEM binding term and does not extend to KEM key corruption.
* **Adversary query budget only.** The bounds assume `A.Within β` on the BAKE adversary. Lean
  states no `IsQueryBoundP` query bounds or running-time bounds for the ten named reductions.
* **Single tested session.** The experiment has one challenge initiator session and tests one
  key. No bound for several tested sessions is stated; a hybrid argument would multiply each
  bound by the number of tested sessions.
* **Paper differences.** Unlike BAKE's `PreKeyBundleGen` (which resets `D_prek` and `D_{ρ⊥}` per
  epoch and tracks full incoming messages in `D_{ρ⊥}`), this store retains prior epochs live,
  generates per-epoch last-resort keys lazily, and tracks libsignal's `(kyber_id, signed_id,
  base_key)` replay triple.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.BAKE

noncomputable section

/-- Point-mass bound on signed EC prekey public keys drawn by `o.ecKeys`. -/
def EcSpkUnpredictable {t : Types} (o : Ops t) (εecpk : ℝ) : Prop :=
  ∀ Y : t.Pub, (Pr{let y ← (Prod.fst <$> o.ecKeys)}[y = Y]).toReal ≤ εecpk

/-- Epoch guessing factor for the BAKE Diffie-Hellman route (`1` when `rotates = 0`). -/
def bakeEpochMult (β : BakeBudget) : ℕ := 1 + β.ch.rotates

/-- Cross-epoch signed EC prekey public-key collision term for the BAKE Diffie-Hellman route:
bounds distinct-epoch SPK public-key collisions across challenge-stage rotations and post-challenge
rotations hitting Alice's accepted SPK. Equals `0` whenever `β.ch.rotates = 0` and
`β.po.rotates = 0`. -/
def bakeSpkCollTerm (β : BakeBudget) (εecpk : ℝ) : ℝ :=
  ((bakeEpochMult β : ℝ) * (β.ch.rotates : ℝ) + (β.po.rotates : ℝ)) * εecpk

/-- Unified Kyber guessing factor for the BAKE KEM route: under lazy per-epoch last-resort
allocation, each `openT` generates at most one new Kyber key, so total challenge-stage Kyber
generations are at most `β.ch.opens`. -/
def bakeMult (β : BakeBudget) : ℕ := β.ch.opens

/-- Unified Kyber public-key collision term across challenge and post-challenge stages. -/
def bakeCollTerm (β : BakeBudget) (εpk : ℝ) : ℝ :=
  ((β.ch.opens : ℝ) ^ 2 + (β.po.opens : ℝ)) * εpk

@[simp] theorem bakeEpochMult_ofUAKE (β : AKE.UAKE.Budget) :
    bakeEpochMult (BakeBudget.ofUAKE β) = 1 := rfl

@[simp] theorem bakeSpkCollTerm_ofUAKE (β : AKE.UAKE.Budget) (εecpk : ℝ) :
    bakeSpkCollTerm (BakeBudget.ofUAKE β) εecpk = 0 := by
  simp [bakeSpkCollTerm, BakeBudget.ofUAKE]

@[simp] theorem bakeMult_ofUAKE (β : AKE.UAKE.Budget) :
    bakeMult (BakeBudget.ofUAKE β) = UAKE.mult .oneTime β := rfl

@[simp] theorem bakeCollTerm_ofUAKE (β : AKE.UAKE.Budget) (εpk : ℝ) :
    bakeCollTerm (BakeBudget.ofUAKE β) εpk = UAKE.collTerm .oneTime β εpk := rfl

/-- Model-side setting of the BAKE mixed-prekey and epoch-rotation bounds: carrier types,
plaintext and ciphertext types of the synthetic wrapper, decidability and sampling instances,
primitive operations, synthetic AEAD, protocol parameters, prekey-ID allocator, initiator
plaintext, and primitive domain predicates. -/
structure BakeSetting where
  /-- Carrier types of the PQXDH model. -/
  t : Types
  /-- Plaintext type of the synthetic confirmation wrapper. -/
  Msg : Type
  /-- Ciphertext type of the synthetic confirmation wrapper. -/
  C : Type
  [decId : DecidableEq t.Id]
  [decPub : DecidableEq t.Pub]
  [decPK : DecidableEq t.PK]
  [decCT : DecidableEq t.CT]
  [decBytes : DecidableEq t.Bytes]
  [decMsg : DecidableEq Msg]
  [decC : DecidableEq C]
  [sampleKey : SampleableType t.Key]
  /-- Fallible primitive operations. -/
  ops : Ops t
  /-- Synthetic AEAD used by the three-message confirmation wrapper. -/
  aead : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C
  /-- Two-party protocol parameters. -/
  params : UAKE.UParams t
  /-- Finite-capacity injective prekey-ID allocator. -/
  alloc : IdAlloc t
  /-- Fixed initiator plaintext sent inside the synthetic wrapper. -/
  msg : Msg
  /-- Validity predicate on Curve25519 key pairs. -/
  validEC : EC t → Prop
  /-- Shape predicate on KEM key pairs. -/
  validPQ : PQ t → Prop
  /-- Well-formedness predicate on byte strings passed to key derivation. -/
  goodBytes : t.Bytes → Prop
  /-- Shape predicate on KEM ciphertexts. -/
  validCT : t.CT → Prop

/-- Adversary type of a `BakeSetting`. -/
abbrev BakeSetting.Adversary (S : BakeSetting) :=
  BakeAdversary (@bakeInitiator S.t S.Msg S.C S.decId S.decPub S.decMsg
    S.ops S.aead S.params S.alloc S.msg)

/-- Diffie–Hellman assumptions of the BAKE model: the UAKE Diffie–Hellman requirements with
agreement unpredictability `ε_dhAgree`, and unpredictable signed EC prekey public keys
(`ε_dhPub`). -/
structure BakeDHAssumptions (S : BakeSetting) (ε_dhAgree ε_dhPub : ℝ) : Prop where
  /-- Shared model requirements, `DecapsGood`, and agreement unpredictability `ε_dhAgree`. -/
  dhReqs : UAKE.DHReqs S.ops S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree
  /-- Point-mass bound `ε_dhPub` on signed EC prekey public keys drawn by `S.ops.ecKeys`. -/
  spkUnpredictable : EcSpkUnpredictable S.ops ε_dhPub

/-- Fixed-epoch Diffie–Hellman assumptions of the BAKE model (zero rotations): `UAKE.DHReqs` with
agreement unpredictability `ε_dhAgree`, needing no signed-prekey collision premise. -/
abbrev BakeFixedDHAssumptions (S : BakeSetting) (ε_dhAgree : ℝ) : Prop :=
  UAKE.DHReqs S.ops S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree

/-- Extra KEM-route parameters on a `BakeSetting`: finite key type, raw shared-secret space and
encoding, and fresh-input selector for KDF PRF collision detection. -/
structure BakeKemSpace (S : BakeSetting) where
  [fintypeKey : Fintype S.t.Key]
  /-- Raw KEM shared-secret space (`κ`). -/
  KeySpace : Type
  [sampleKeySpace : SampleableType KeySpace]
  /-- Encoding of raw KEM shared secrets as byte strings. -/
  encodeSS : KeySpace → S.t.Bytes
  /-- Fresh-input selector for KDF PRF collision detection. -/
  freshIn : List (UAKE.GIn S.t) → UAKE.GIn S.t

/-- KEM-route assumptions of the BAKE model under budget `β`: `UAKE.KEMReqs` with KEM public-key
point-mass upper bound `ε_kemPub`, finite decapsulation-error upper bound `δ_kem`, good encoding,
and valid fresh-input selector `K.freshIn`. -/
abbrev BakeKemAssumptions (S : BakeSetting) (K : BakeKemSpace S) (β : BakeBudget)
    (ε_kemPub : ℝ) (δ_kem : ℝ≥0∞) : Prop :=
  UAKE.KEMReqs S.ops K.encodeSS S.validEC S.validPQ S.goodBytes S.validCT
    ε_kemPub δ_kem β.toUAKE K.freshIn

/-- Largest number of challenge-stage signed-prekey epochs allowed by `β`
(`E_ch = 1 + β.ch.rotates`). -/
abbrev BakeBudget.numChallengeEpochs (β : BakeBudget) : ℕ :=
  bakeEpochMult β

/-- Cross-epoch signed-prekey public-key collision bound (`coll_SPK`):
`((1 + β.ch.rotates) · β.ch.rotates + β.po.rotates) · ε_dhPub`. -/
abbrev BakeBudget.spkCollisionTerm (β : BakeBudget) (ε_dhPub : ℝ) : ℝ :=
  bakeSpkCollTerm β ε_dhPub

/-- Challenge-stage KEM guessing cap allowed by `β` (`N_KEM = β.ch.opens`). -/
abbrev BakeBudget.numKemKeys (β : BakeBudget) : ℕ :=
  bakeMult β

/-- Cross-stage KEM public-key collision bound (`coll_KEM`):
`(β.ch.opens² + β.po.opens) · ε_kemPub`. -/
abbrev BakeBudget.kemCollisionTerm (β : BakeBudget) (ε_kemPub : ℝ) : ℝ :=
  bakeCollTerm β ε_kemPub

/-- Total responder delivery steps allowed by `β` across both stages (`β.ch.steps + β.po.steps`). -/
abbrev BakeBudget.totalRespSteps (β : BakeBudget) : ℕ :=
  β.ch.steps + β.po.steps

section BoundTerms

attribute [local instance] BakeSetting.decId BakeSetting.decPub BakeSetting.decPK
  BakeSetting.decCT BakeSetting.decBytes BakeSetting.decMsg BakeSetting.decC BakeSetting.sampleKey

/-- BAKE experiment advantage `|Pr[BakeExp = true] - 1/2|`: an early authentication win (no
accepted partner) outputs `true` directly; otherwise the key-distinguishing stage scores the guess
against the challenge bit, or replaces it with a fresh fair coin if a partner was revealed. -/
def BakeSetting.advantage (S : BakeSetting) (A : S.Adversary) : ℝ :=
  bakeAdvantage ProbCompRuntime.probComp (bakePartnering S.ops S.aead S.params S.alloc S.msg) A

/-- Joint signature unforgeability advantage of the Diffie–Hellman route (`Adv_sig`). -/
def BakeSetting.advSig_dh (S : BakeSetting) (A : S.Adversary) : ℝ :=
  (bakeSigRed .dh A).advantage.toReal

/-- Challenge-stage (authentication) oracle Diffie–Hellman advantage (`Adv_odh,auth`); the
reduction guesses one of the `E_ch` challenge epochs. -/
def BakeSetting.advODH_auth (S : BakeSetting) (A : S.Adversary) (β : BakeBudget) : ℝ :=
  UAKE.genODHAdvantage S.goodBytes (bakeOdhRed₅ A β.numChallengeEpochs)

/-- Two-stage (key-indistinguishability) oracle Diffie–Hellman advantage (`Adv_odh,ind`); the
reduction guesses one of the `E_ch` challenge epochs. -/
def BakeSetting.advODH_indist (S : BakeSetting) (A : S.Adversary) (β : BakeBudget) : ℝ :=
  UAKE.genODHAdvantage S.goodBytes (bakeOdhRed₆ A β.numChallengeEpochs)

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage of the Diffie–Hellman
route (`Adv_intctxt,auth`). -/
def BakeSetting.advIntCtxt_auth_dh (S : BakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage of the
Diffie–Hellman route (`Adv_intctxt,ind`). -/
def BakeSetting.advIntCtxt_indist_dh (S : BakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A)

/-- Joint signature unforgeability advantage of the KEM route (`Adv_sig`). -/
def BakeSetting.advSig_kem (S : BakeSetting) (A : S.Adversary) : ℝ :=
  (bakeSigRed .kem A).advantage.toReal

/-- Challenge-stage (authentication) KEM IND-CCA advantage (`Adv_cca,auth`); the reduction
guesses among `n` challenge-stage KEM keys. -/
def BakeSetting.advIndCCA_auth (S : BakeSetting) (K : BakeKemSpace S) (A : S.Adversary)
    (n : ℕ) : ℝ :=
  letI := K.sampleKeySpace
  UAKE.genCCAAdvantage K.encodeSS (bakeCcaRed₅ A n)

/-- Challenge-stage (authentication) KDF PRF advantage (`Adv_prf,auth`); the reduction guesses
among `n` challenge-stage KEM keys. -/
def BakeSetting.advPRF_auth (S : BakeSetting) (K : BakeKemSpace S) (A : S.Adversary)
    (n : ℕ) : ℝ :=
  letI := K.sampleKeySpace
  UAKE.genPRFAdvantage S.goodBytes K.encodeSS (bakePrfRed₅ A n)

/-- Two-stage (key-indistinguishability) KEM IND-CCA advantage (`Adv_cca,ind`); the reduction
guesses among `n` challenge-stage KEM keys. -/
def BakeSetting.advIndCCA_indist (S : BakeSetting) (K : BakeKemSpace S) (A : S.Adversary)
    (n : ℕ) : ℝ :=
  letI := K.sampleKeySpace
  UAKE.genCCAAdvantage K.encodeSS (bakeCcaRed₆ A n)

/-- Two-stage (key-indistinguishability) KDF PRF advantage (`Adv_prf,ind`); the reduction
guesses among `n` challenge-stage KEM keys. -/
def BakeSetting.advPRF_indist (S : BakeSetting) (K : BakeKemSpace S) (A : S.Adversary)
    (n : ℕ) : ℝ :=
  letI := K.sampleKeySpace
  UAKE.genPRFAdvantage S.goodBytes K.encodeSS (bakePrfRed₆ A n)

/-- Fresh-input KDF PRF collision-detection advantage (`Adv_prf,hit`); the reduction guesses among
`n` challenge-stage KEM keys. -/
def BakeSetting.advPRF_hit (S : BakeSetting) (K : BakeKemSpace S) (A : S.Adversary)
    (n : ℕ) : ℝ :=
  letI := K.sampleKeySpace
  UAKE.genPRFAdvantage S.goodBytes K.encodeSS (bakePrfHitRed K.freshIn A n)

/-- Upper bound on the probability that a random session-key triple collides with a logged
derivation (`p_key`): `(β.ch.steps + β.po.steps) / |S.t.Key| ^ 3`, which may exceed `1`. -/
def BakeSetting.sessionKeyHitBound (S : BakeSetting) (K : BakeKemSpace S)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.fintypeKey
  (β.ch.steps + β.po.steps : ℝ) / (Fintype.card S.t.Key : ℝ) ^ 3

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage of the KEM route
(`Adv_intctxt,auth`). -/
def BakeSetting.advIntCtxt_auth_kem (S : BakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage of the KEM route
(`Adv_intctxt,ind`). -/
def BakeSetting.advIntCtxt_indist_kem (S : BakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A)

end BoundTerms

/-- Local BAKE advantage bound (`|Pr[BakeExp = true] - 1/2|`) on the Diffie–Hellman route with
mixed prekeys and epoch rotation (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + q_step · ε_dhAgree + coll_SPK`
          `+ E_ch · Adv_odh,auth + Adv_intctxt,auth + E_ch · Adv_odh,ind + Adv_intctxt,ind`
Here `q_step = β.ch.steps`, `E_ch = 1 + β.ch.rotates`, and `coll_SPK = (E_ch · β.ch.rotates +`
`β.po.rotates) · ε_dhPub` (`ch`/`po` are challenge/post stages); `h` bundles model requirements
with agreement (`ε_dhAgree`) and SPK (`ε_dhPub`) bounds, `hRoom` grants allocator room. Unpartnered
accept wins directly; revealed partner scores by fair coin. Each `Adv_*` is an explicit reduction
(no query or runtime bound); one tested session, no corruption, synthetic wrapper (module doc). -/
theorem pqxdh_bake_secure_dh
    (S : BakeSetting) {ε_dhAgree ε_dhPub : ℝ} (h : BakeDHAssumptions S ε_dhAgree ε_dhPub)
    (A : S.Adversary) (β : BakeBudget) (hβ : A.Within β) (hRoom : S.alloc.HasRoom β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree + β.spkCollisionTerm ε_dhPub
      + (β.numChallengeEpochs : ℝ) * S.advODH_auth A β + S.advIntCtxt_auth_dh A
      + (β.numChallengeEpochs : ℝ) * S.advODH_indist A β + S.advIntCtxt_indist_dh A := by
  sorry

/-- Local BAKE advantage bound (`|Pr[BakeExp = true] - 1/2|`) on the KEM route with mixed prekeys
and epoch rotation (classical adversaries only; Hashimoto–Katsumata–Wiggers setting):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_prf,auth) + Adv_intctxt,auth`
          `+ N_KEM·(Adv_cca,ind + Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,ind`
Here `N_KEM = β.ch.opens` (guessed KEM key cap passed to CCA/PRF reductions), `coll_KEM =`
`(β.ch.opens² + β.po.opens) · ε_kemPub` (KEM public-key collision), `δ_kem < ∞` by `h` upper-bounds
KEM error, `Adv_prf,hit` tests fresh-input PRF hits against logged derivations, and `p_key =`
`(β.ch.steps + β.po.steps) / |S.t.Key|³` (3-key output triple). `K` supplies key space and fresh
input; `h`, `hRoom` give requirements and allocator room. Unpartnered accept wins; revealed partner
scores by fair coin; no query or runtime bound, one tested session, no corruption (module doc). -/
theorem pqxdh_bake_secure_kem
    (S : BakeSetting) (K : BakeKemSpace S) (β : BakeBudget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K β ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within β) (hRoom : S.alloc.HasRoom β) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm ε_kemPub + (β.numKemKeys : ℝ) * δ_kem.toReal
      + (β.numKemKeys : ℝ) * (S.advIndCCA_auth K A β.numKemKeys + S.advPRF_auth K A β.numKemKeys)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys : ℝ) *
          (S.advIndCCA_indist K A β.numKemKeys + S.advPRF_indist K A β.numKemKeys
           + S.advPRF_hit K A β.numKemKeys + S.sessionKeyHitBound K β.toUAKE)
      + S.advIntCtxt_indist_kem A := by
  sorry

/-- Zero-rotation local BAKE advantage bound (`|Pr[BakeExp = true] - 1/2|`) on the DH route,
specializing `pqxdh_bake_secure_dh` at `BakeBudget.ofUAKE β` (classical adversaries only):
  `Adv(A) ≤ Adv_sig + q_step · ε_dhAgree`
          `+ Adv_odh,auth + Adv_intctxt,auth + Adv_odh,ind + Adv_intctxt,ind`
Here `q_step = β.ch.steps`, `ε_dhAgree` bounds ephemeral DH agreement hits, `h` bundles the DH
model requirements (zero rotations remove `E_ch` and `coll_SPK`), and `hRoom` grants allocator
room. Proved directly from `pqxdh_bake_secure_dh` (no new `sorry`). Unpartnered accept wins
directly; revealed partner scores by fair coin. Each `Adv_*` has no query or runtime bound; one
tested session, no corruption, no `RevealRand`, synthetic wrapper (see the module docstring). -/
theorem pqxdh_bake_recovers_fixed_dh
    (S : BakeSetting) {ε_dhAgree : ℝ} (h : BakeFixedDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget)
    (hβ : A.Within (BakeBudget.ofUAKE β)) (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A (BakeBudget.ofUAKE β) + S.advIntCtxt_auth_dh A
      + S.advODH_indist A (BakeBudget.ofUAKE β) + S.advIntCtxt_indist_dh A := by
  have h1 : EcSpkUnpredictable S.ops 1 := fun Y =>
    (ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)).trans_eq ENNReal.toReal_one
  have hmain := pqxdh_bake_secure_dh S ⟨h, h1⟩ A (BakeBudget.ofUAKE β) hβ hRoom
  dsimp only [BakeSetting.advantage, BakeSetting.advSig_dh, BakeSetting.advODH_auth,
    BakeSetting.advODH_indist, BakeSetting.advIntCtxt_auth_dh, BakeSetting.advIntCtxt_indist_dh,
    BakeBudget.numChallengeEpochs, BakeBudget.spkCollisionTerm] at hmain ⊢
  simpa [bakeEpochMult, bakeSpkCollTerm, BakeBudget.ofUAKE] using hmain

/-- Zero-rotation one-time-prekey local BAKE bound (`|Pr[BakeExp = true] - 1/2|`) on the KEM route,
specializing `pqxdh_bake_secure_kem` at `BakeBudget.ofUAKE β` (classical adversaries only):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_prf,auth) + Adv_intctxt,auth`
          `+ N_KEM·(Adv_cca,ind + Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,ind`
Same shape as `pqxdh_bake_secure_kem` for zero-rotation `.oneTime` budgets: `N_KEM = β.ch.opens`,
`coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub`, `δ_kem < ∞` by `h`, `Adv_prf,hit` tests
fresh-input PRF hits, and `p_key = (β.ch.steps + β.po.steps) / |S.t.Key|³` (3-key output).
`_hKind` is kept for interface symmetry with `.lastResort` (unused in proof; proved directly from
`pqxdh_bake_secure_kem`). Unpartnered accept wins; revealed partner scores by fair coin; no query
or runtime bound, one tested session, no corruption, synthetic wrapper (see module docstring). -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime
    (S : BakeSetting) (K : BakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K (BakeBudget.ofUAKE β) ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within (BakeBudget.ofUAKE β)) (_hKind : A.FixedKind .oneTime)
    (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm .oneTime ε_kemPub
      + (β.numKemKeys .oneTime : ℝ) * δ_kem.toReal
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .oneTime) + S.advPRF_auth K A (β.numKemKeys .oneTime))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .oneTime : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_indist K A (β.numKemKeys .oneTime)
           + S.advPRF_hit K A (β.numKemKeys .oneTime) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A := by
  exact pqxdh_bake_secure_kem S K (BakeBudget.ofUAKE β) h A hβ hRoom

/-- Zero-rotation last-resort-prekey local BAKE bound (`|Pr[BakeExp = true] - 1/2|`) on the KEM
route, collapsing `N_KEM` to `1` and `coll_KEM` to `0` (classical adversaries only):
  `Adv(A) ≤ Adv_sig + δ_kem + Adv_cca,auth + Adv_prf,auth + Adv_intctxt,auth`
          `+ Adv_cca,ind + Adv_prf,ind + Adv_prf,hit + p_key + Adv_intctxt,ind`
Lean keeps the `.lastResort`-indexed defs (`N_KEM = 1`, `coll_KEM = 0`) for uniform UAKE recovery.
Here `δ_kem < ∞` by `h` upper-bounds KEM error, `Adv_prf,hit` tests fresh-input PRF hits against
logged derivations, `p_key = (β.ch.steps + β.po.steps) / |S.t.Key|³` (3-key output), and `hKind`
restricts `A` to `.lastResort` (at most one generation across both stages). Unpartnered accept
wins; revealed partner scores by fair coin; no query or runtime bound, one tested session, no
corruption, no `RevealRand`, synthetic wrapper (see the module docstring). -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort
    (S : BakeSetting) (K : BakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : BakeKemAssumptions S K (BakeBudget.ofUAKE β) ε_kemPub δ_kem)
    (A : S.Adversary) (hβ : A.Within (BakeBudget.ofUAKE β)) (hKind : A.FixedKind .lastResort)
    (hRoom : S.alloc.HasRoom (BakeBudget.ofUAKE β)) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm .lastResort ε_kemPub
      + (β.numKemKeys .lastResort : ℝ) * δ_kem.toReal
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_auth K A (β.numKemKeys .lastResort)
           + S.advPRF_auth K A (β.numKemKeys .lastResort))
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys .lastResort : ℝ) *
          (S.advIndCCA_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_indist K A (β.numKemKeys .lastResort)
           + S.advPRF_hit K A (β.numKemKeys .lastResort) + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A := by
  sorry

/-- **Global atomic check-and-mark replay uniqueness (model, unconditional):**
across every reachable execution of `bakeExpWithEnv` (both stages, including early authentication
wins), every completed responder session installs a distinct `(kyber_id, signed_id, base_key)`
replay triple (`completedSessionTriples.Nodup`), no completed session lacks a replay triple, and
consumed one-time Kyber and EC prekey IDs are each duplicate-free. -/
theorem bakeExp_replay_installs_at_most_once {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq Msg] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg)) :
    ∀ z ∈ support (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift
        (bakePartnering o ae prm alloc msg) A),
      (completedSessionTriples z.2).Nodup ∧
      (completedSessionTriples z.2).length =
        (z.2.tSessions.filter fun ts => ts.key.isSome).length ∧
      (completedOneTimeKyberIds z.2.store z.2).Nodup ∧
      (completedOneTimeECIds z.2).Nodup := by
  sorry

/-- **Global persistent-store validity (model, budgeted):**
under `A.Within β` and `alloc.HasRoom β`, every reachable final store satisfies `Valid` and its
`usedReplays` table is a permutation of `completedSessionTriples`. -/
theorem bakeExp_store_valid {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq Msg] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β) :
    ∀ z ∈ support (bakeExpWithEnv ProbCompRuntime.probComp.toProbCompLift
        (bakePartnering o ae prm alloc msg) A),
      z.2.store.Valid ∧
      (completedSessionTriples z.2).Perm z.2.store.usedReplays := by
  sorry

end

end Protocols.Models.PQXDHGen.BAKE

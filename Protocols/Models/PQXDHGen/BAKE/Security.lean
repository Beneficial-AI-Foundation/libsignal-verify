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
replay and store-validity invariants:

* `pqxdh_bake_secure_dh`: Diffie-Hellman bound with epoch guessing factor
  `bakeEpochMult β = 1 + β.ch.rotates`, cross-epoch signed-prekey collision term
  `bakeSpkCollTerm β εecpk = ((1 + β.ch.rotates) * β.ch.rotates + β.po.rotates) * εecpk`
  under `EcSpkUnpredictable o εecpk`, and unified query budget `β`.
* `pqxdh_bake_secure_kem`: KEM-route bound with unified Kyber guessing factor
  `bakeMult β = β.ch.opens` and collision term
  `bakeCollTerm β εpk = (β.ch.opens ^ 2 + β.po.opens) * εpk` (lazy per-epoch last-resort
  allocation guarantees at most one fresh Kyber generation per `openT`).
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
  Production binds none of these keys or the Kyber ciphertext into its KDF input or message MAC.
  The KEM-route bound has no KEM binding term and does not extend to KEM key corruption.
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

/-- **BAKE model advantage bound: Diffie-Hellman route (mixed prekeys and rotation epochs,
unified budget, classical adversaries only).**

  `Adv(A) ≤ ε_sig + q_B · ε_dh + ((1 + r_ch) · r_ch + r_po) · ε_ecpk`
          `+ (1 + r_ch) · ε_odh,5 + ε_ae,5 + (1 + r_ch) · ε_odh,6 + ε_ae,6`.

No corruption, no `RevealRand`, synthetic three-message confirmation wrapper, and query budget `β`
on `A` only (no `IsQueryBoundP` query bounds or running-time bounds are stated on the ten
reductions). -/
theorem pqxdh_bake_secure_dh {t : Types} {Msg C : Type}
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
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) := by
  sorry

/-- **BAKE model advantage bound: KEM route (mixed prekeys and rotation epochs, unified budget,
classical adversaries only).**

  `Adv(A) ≤ ε_sig + coll + N · δ + N · (ε_cca,5 + ε_prf,5) + ε_ae,5`
          `+ N · (ε_cca,6 + ε_prf,6 + ε_hit + s / |K|^3) + ε_ae,6`

with `N = bakeMult β = β.ch.opens` and `coll = bakeCollTerm β εpk = (β.ch.opens^2 + β.po.opens) *
εpk`. Classical adversaries only (`bakeSigRed` is classical); no corruption, no `RevealRand`,
synthetic three-message confirmation wrapper, and query budget `β` on `A` only (no
`IsQueryBoundP` query bounds or running-time bounds are stated on the ten reductions). -/
theorem pqxdh_bake_secure_kem {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : BakeBudget) (hβ : A.Within β) (hId : alloc.HasRoom β)
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β.toUAKE freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + bakeCollTerm β εpk
      + (bakeMult β : ℝ) * δ.toReal
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (bakeMult β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (bakeMult β : ℝ) * (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (bakeMult β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (bakeMult β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) := by
  sorry

/-- **Fixed-kind recovery (DH route, zero rotations):** specializes `pqxdh_bake_secure_dh` at
`BakeBudget.ofUAKE β`, recovering epoch multiplier `1` (proof body without `sorry`; inherits
`sorryAx` from `pqxdh_bake_secure_dh`). -/
theorem pqxdh_bake_recovers_fixed_dh {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : UAKE.DHReqs o valid shape good cipher εdh)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β))
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β)) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + UAKE.genODHAdvantage good (bakeOdhRed₅ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .dh A)
      + UAKE.genODHAdvantage good (bakeOdhRed₆ A 1)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .dh A) := by
  have h1 : EcSpkUnpredictable o 1 := fun Y =>
    (ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)).trans_eq ENNReal.toReal_one
  have hmain := pqxdh_bake_secure_dh o ae prm alloc msg valid shape good cipher εdh 1 h h1 A
    (BakeBudget.ofUAKE β) hβ hId
  simpa [bakeEpochMult, bakeSpkCollTerm, BakeBudget.ofUAKE] using hmain

/-- **Fixed-kind recovery (KEM route, `.oneTime`, zero rotations):** specializes
`pqxdh_bake_secure_kem` at `BakeBudget.ofUAKE β`, recovering `UAKE.mult .oneTime β` and
`UAKE.collTerm .oneTime β εpk` identically (proof body without `sorry`; inherits `sorryAx` from
`pqxdh_bake_secure_kem`). -/
theorem pqxdh_bake_recovers_fixed_kem_oneTime {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (_hK : A.FixedKind .oneTime)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .oneTime β εpk
      + (UAKE.mult .oneTime β : ℝ) * δ.toReal
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .oneTime β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .oneTime β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .oneTime β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .oneTime β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) := by
  exact pqxdh_bake_secure_kem o ae prm alloc msg valid shape good cipher κ enc εpk δ A
    (BakeBudget.ofUAKE β) hβ hId freshIn h

/-- **Fixed-kind recovery (KEM route, `.lastResort`, zero rotations):** separate lifetime
at-most-one-generation theorem recovering exact `UAKE.mult .lastResort β = 1` and
`UAKE.collTerm .lastResort β εpk = 0` (even when the single last-resort generation happens in the
post-challenge stage). -/
theorem pqxdh_bake_recovers_fixed_kem_lastResort {t : Types} {Msg C : Type}
    [DecidableEq t.Id] [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UAKE.UParams t) (alloc : IdAlloc t) (msg : Msg)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : BakeAdversary (bakeInitiator o ae prm alloc msg))
    (β : AKE.UAKE.Budget) (hβ : A.Within (BakeBudget.ofUAKE β)) (hK : A.FixedKind .lastResort)
    (hId : alloc.HasRoom (BakeBudget.ofUAKE β))
    (freshIn : List (UAKE.GIn t) → UAKE.GIn t)
    (h : UAKE.KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    bakeAdvantage ProbCompRuntime.probComp (bakePartnering o ae prm alloc msg) A ≤
      (bakeSigRed .kem A).advantage.toReal + UAKE.collTerm .lastResort β εpk
      + (UAKE.mult .lastResort β : ℝ) * δ.toReal
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₅ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₅ A (UAKE.mult .lastResort β)))
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₅ .kem A)
      + (UAKE.mult .lastResort β : ℝ) *
          (UAKE.genCCAAdvantage enc (bakeCcaRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfRed₆ A (UAKE.mult .lastResort β))
          + UAKE.genPRFAdvantage good enc (bakePrfHitRed freshIn A (UAKE.mult .lastResort β))
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (bakeAeRed₆ .kem A) := by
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

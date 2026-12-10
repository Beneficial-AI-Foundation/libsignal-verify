/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.UAKE.Hops

/-!
# UAKE security of the PQXDH model with fallible primitives

The two theorems bound the advantage of every adversary within a budget `β` in the partnered
experiment `PartneredExp`, over original-key partnering, for the scheme `uakeInitiator`. Each
bound is a sum of terms of two kinds:
- statistical terms of the primitives;
- advantages of named reductions in the games `GenODH`, `GenINDCCA`, `GenPRF`, joint
  unforgeability, and INT-CTXT with a decryption oracle.

No hypothesis bounds the advantage of every adversary in a game. `uakeInitiator_secure_dh`
assumes no security property of the KEM. Its requirement `DecapsGood` concerns only the format of
the KEM's outputs. `uakeInitiator_secure_pq` assumes no hardness of Diffie-Hellman.

**Limits of both theorems:**
- **Partnering.** Original-key partnering suffices here because the experiment has no corruption
  and no randomness reveal. Both bounds also require that the associated data in the partnering
  identifier match the associated data authenticated by the wrapper cipher, under the chain key for
  Alice's message and under the post-quantum ratchet key for Bob's confirmation. If the
  authenticated data differed from the identifier, the bounds would not apply.
- **Adversary capabilities.** The adversary receives Alice's long-term input, including her
  identity key pair. It can reveal the root key of a completed session of Bob. It cannot corrupt
  any secret of Bob or reveal randomness. The theorems make no forward-secrecy claim, and they do
  not distinguish the forward-secrecy properties of one-time and last-resort Kyber prekeys.
- **Wrapper.** The tested key is the root key. The chain key and the post-quantum ratchet key are
  spent by the wrapper: Alice's encrypted plaintext and Bob's confirmation. Production has no
  confirmation message, and production's Alice accepts when she sends.
- **Prekey kinds.** Each theorem fixes `kind`. Runs that mix one-time and last-resort Kyber
  prekeys are not modelled.
- **Efficiency.** Both inequalities quantify over the adversaries that satisfy the budget, under
  the listed requirements. The statements give no efficiency guarantee: they do not say that a
  named reduction is efficient when the adversary is. The proofs of both are deferred.
- **Proof status.** The proofs of both theorems are not yet written.

The statements in this file are AI-written.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

/-- **UAKE security, Diffie-Hellman bound.**

Suppose that the primitives `o` satisfy the requirements `EcKeysValid`, `PqKeysShape`,
`AliceDrawValid`, `AgreeSymm`, `AgreeGood`, `AgreeErrorPublic`, `DeriveReturns`, `SignReturns`,
`FreshNoReuse`, `EncodeSeparated`, and `DecapsGood`. Suppose also that `εdh` bounds the
probability that Alice's fresh base key produces any fixed agreement value with a valid key pair.

Then for every adversary `A` within the budget `β`, the advantage of `A` in the partnered
experiment is at most the sum of:

* the joint unforgeability advantage of `sigRed`;
* `β.ch.steps * εdh`;
* the advantages of `odhRed₅` and `odhRed₆` in `GenODH`;
* the INT-CTXT advantages of `aeRed₅` and `aeRed₆` against `ae`.

The proof is not yet written. -/
theorem uakeInitiator_secure_dh {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hEC : EcKeysValid o valid) (hPQ : PqKeysShape o shape)
    (hDraw : AliceDrawValid o valid shape good cipher) (hSymm : AgreeSymm o valid good)
    (hGood : AgreeGood o valid good) (hPub : AgreeErrorPublic o valid)
    (hDerive : DeriveReturns o good) (hSign : SignReturns o valid) (hFresh : FreshNoReuse o)
    (hEnc : EncodeSeparated o) (hDecGood : DecapsGood o good)
    (εdh : ℝ) (hdh : AliceAgreeUnpredictable o valid εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed o ae prm msg hasOPK kind .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage o good (odhRed₅ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .dh A)
      + genODHAdvantage o good (odhRed₆ o ae prm msg hasOPK kind A)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .dh A) := by
  sorry

/-- **UAKE security, post-quantum bound.**

Suppose that the primitives `o` satisfy the requirements `EcKeysValid`, `PqKeysShape`,
`AliceDrawValid`, `AgreeSymm`, `AgreeGood`, `AgreeErrorPublic`, `DeriveReturns`, `SignReturns`,
`FreshNoReuse` and `EncodeSeparated`. Suppose also:

* every encoding `enc k` is good;
* `εpk` bounds the probability of each drawn Kyber public key;
* `δ ≠ ⊤` bounds the correctness error of the Kyber operations;
* `freshIn` returns a good input outside every list of length at most
  `β.ch.steps + β.po.steps + 1`.

Then for every adversary `A` within `β`, the advantage of `A` in the partnered experiment is at
most the sum of:

* the joint unforgeability advantage of `sigRed`;
* the collision term;
* `mult kind β * δ`;
* `mult kind β` times the advantages of `ccaRed₅` in `GenINDCCA` and `prfRed₅` in `GenPRF`;
* the INT-CTXT advantage of `aeRed₅`;
* `mult kind β` times the sum of `(β.ch.steps + β.po.steps) / |t.Key| ^ 3` and the advantages of
  `ccaRed₆`, `prfRed₆`, and `prfHitRed`;
* the INT-CTXT advantage of `aeRed₆`.

The proof is not yet written. -/
theorem uakeInitiator_secure_pq {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hEC : EcKeysValid o valid) (hPQ : PqKeysShape o shape)
    (hDraw : AliceDrawValid o valid shape good cipher) (hSymm : AgreeSymm o valid good)
    (hGood : AgreeGood o valid good) (hPub : AgreeErrorPublic o valid)
    (hDerive : DeriveReturns o good) (hSign : SignReturns o valid) (hFresh : FreshNoReuse o)
    (hEnc : EncodeSeparated o)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (hEncGood : ∀ k, good (enc k))
    (εpk : ℝ) (hpk : ∀ pk, (Pr{let y ← (Prod.fst <$> o.pqKeys)}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) (hδtop : δ ≠ ⊤)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (freshIn : List (GIn t) → GIn t)
    (hFreshIn : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn good (freshIn L) ∧ freshIn L ∉ L) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed o ae prm msg hasOPK kind .pq A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₅ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfRed₅ o ae prm msg hasOPK kind A β))
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .pq A)
      + (mult kind β : ℝ) * (genCCAAdvantage o enc (ccaRed₆ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfRed₆ o ae prm msg hasOPK kind A β)
          + genPRFAdvantage o good enc (prfHitRed o ae prm msg hasOPK kind freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage ae (aeRed₆ o ae prm msg hasOPK kind .pq A) := by
  sorry

end

end Protocols.Models.PQXDHGen.UAKE

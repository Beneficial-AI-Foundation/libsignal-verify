/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Bounds

/-!
# UAKE security of the PQXDH model with fallible primitives

The two theorems bound the advantage of every adversary within a budget `β` in the partnered
experiment `PartneredExp`, over original-key partnering, for the scheme `uakeInitiator`. Each
bound is a sum of terms of two kinds:
- statistical terms of the primitives;
- advantages of named reductions in the games `GenODH`, `GenINDCCA`, `GenPRF`, joint
  unforgeability, and INT-CTXT with a decryption oracle.

The three-message UAKE wrapper and the splitting of each bound into hops follow the UAKE model
of PQXDH by Galois Inc. (Ben Hamlin) in `Protocols/Models/PQXDH/UAKE/`.

The scheme `uakeInitiator` is defined in `Construction.lean`. The two theorems restate
`UAKE.uakeInitiator_secure_dh` and `UAKE.uakeInitiator_secure_kem` of `Security/Bounds.lean`. The
games, premises, reductions, query bounds and hops that their proofs use, and the proofs, are in
`Security/`.

No hypothesis bounds the advantage of every adversary in a game. `pqxdh_secure_dh` assumes no
security property of the KEM. Its requirement `DecapsGood` concerns only the format of the KEM's
outputs. `pqxdh_secure_kem` assumes no hardness of Diffie-Hellman; it bounds classical adversaries
only, because the signature reduction `sigRed` is classical.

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
  named reduction is efficient when the adversary is.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

open Protocols.Models.PQXDHGen.UAKE

/-- **UAKE security, Diffie-Hellman bound.**

Suppose that the primitives `o` satisfy `DHReqs`: the shared requirements `ModelReqs`
(`EcKeysValid`, `PqKeysShape`, `AliceDrawValid`, `AgreeSymm`, `AgreeGood`, `AgreeErrorPublic`,
`DeriveReturns`, `SignReturns`, `FreshNoReuse` and `EncodeSeparated`) and `DecapsGood`, and that
`εdh` bounds the probability that Alice's fresh base key produces any fixed agreement value with a
valid key pair.

Then for every adversary `A` within the budget `β`, the advantage of `A` in the partnered
experiment is at most the sum of:

* the joint unforgeability advantage of `sigRed`;
* `β.ch.steps * εdh`;
* the advantages of `odhRed₅` and `odhRed₆` in `GenODH`;
* the INT-CTXT advantages of `aeRed₅` and `aeRed₆` against `ae`. -/
theorem pqxdh_secure_dh {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage good (odhRed₅ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)
      + genODHAdvantage good (odhRed₆ A)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A) :=
  uakeInitiator_secure_dh o ae prm msg hasOPK kind valid shape good cipher εdh h A β hβ

/-- **UAKE security, KEM bound (classical adversaries only).**

Suppose that the primitives `o` satisfy `KEMReqs`: the shared requirements `ModelReqs`
(`EcKeysValid`, `PqKeysShape`, `AliceDrawValid`, `AgreeSymm`, `AgreeGood`, `AgreeErrorPublic`,
`DeriveReturns`, `SignReturns`, `FreshNoReuse` and `EncodeSeparated`), and:

* every encoding `enc k` is good;
* `εpk` bounds the probability of each drawn Kyber public key;
* `δ ≠ ⊤` bounds the correctness error of the Kyber operations;
* `freshIn` returns a good input outside every list of length at most
  `β.ch.steps + β.po.steps + 1`.

Then for every classical adversary `A` within `β`, the advantage of `A` in the partnered
experiment is at most the sum of:

* the joint unforgeability advantage of `sigRed`;
* the collision term;
* `mult kind β * δ`;
* `mult kind β` times the advantages of `ccaRed₅` in `GenINDCCA` and `prfRed₅` in `GenPRF`;
* the INT-CTXT advantage of `aeRed₅`;
* `mult kind β` times the sum of `(β.ch.steps + β.po.steps) / |t.Key| ^ 3` and the advantages of
  `ccaRed₆`, `prfRed₆`, and `prfHitRed`;
* the INT-CTXT advantage of `aeRed₆`.

This bound covers classical adversaries only (the signature reduction `sigRed` is classical) and
makes no active-quantum or harvest-now-decrypt-later claim. -/
theorem pqxdh_secure_kem {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : KEMReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed .kem A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₅ A β)
          + genPRFAdvantage good enc (prfRed₅ A β))
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)
      + (mult kind β : ℝ) * (genCCAAdvantage enc (ccaRed₆ A β)
          + genPRFAdvantage good enc (prfRed₆ A β)
          + genPRFAdvantage good enc (prfHitRed freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A) :=
  uakeInitiator_secure_kem o ae prm msg hasOPK kind valid shape good cipher κ enc εpk δ A β hβ
    freshIn h

@[deprecated pqxdh_secure_kem (since := "2026-12-29")]
alias pqxdh_secure_pq := pqxdh_secure_kem

end Protocols.Models.PQXDHGen

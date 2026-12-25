/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Full

/-!
# Code-side UAKE security of extracted PQXDH

Two headline theorems bound the advantage of every budget-bounded classical adversary against
`uakeCode`, the code-side UAKE scheme running the extracted caller steps
`Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`:

* `pqxdh_secure_dh_extracted` bounds the advantage by the advantages of named classical
  reductions against joint signature unforgeability, oracle Diffie-Hellman (`GenODH`), AEAD
  ciphertext integrity (`INT_CTXT_D`), and Alice's generator-freshness distinguishing game
  (`genFreshAdvantage`), plus the statistical term `(β.ch.steps : ℝ) * (1 / 2 ^ 250)`. It assumes
  no security property of the KEM.
* `pqxdh_secure_pq_extracted` bounds the advantage by the advantages of named classical reductions
  against joint signature unforgeability, KEM IND-CCA (`GenINDCCA`), KDF pseudorandomness
  (`GenPRF`), AEAD ciphertext integrity (`INT_CTXT_D`), and `genFreshAdvantage`, plus statistical
  terms in the Kyber correctness error `δ`, the Kyber public-key guessing bound `εpk` (through
  `collTerm`), and `Fintype.card Key ^ 3`. It assumes no Diffie-Hellman hardness.

The advantage terms are computational: each measures one named reduction in its own game, and
neither theorem bounds them. The statistical terms come from premises on distributions, which are
not advantage terms. `CoinsDrawsUniform P` idealises the generator states drawn from `P.coins` as
giving uniform draws, and `hCoins` puts every such state in the generator domain `Dom`. `hPQ`
fixes the shape of every key pair in the support of `P.pqKeygen`, and `hpk` bounds by `εpk` the
probability that `P.pqKeygen` returns any given public key. `LibcruxKyberDeltaCorrect P δ` bounds
by `δ` the probability that Kyber decapsulation does not recover the encapsulated secret.

Both theorems cover **classical adversaries only** and apply to both one-time
(`PrekeyKind.oneTime`) and last-resort (`PrekeyKind.lastResort`) Kyber prekeys. They restate
`uakeInitiator_secure_dh_total` and `uakeInitiator_secure_pq_total` of
`Protocols/PQXDH/Security/Full.lean`, which assemble the bounds from the frozen model theorems
`Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_pq` at
`codeOps P.withCodeKeygen` and drop the fault term via `fullExp_noLostMass`.

## Fault mass `Pr[⊥]`

In `Protocols/PQXDH/Security/Full.lean`, `uakeInitiator_secure_dh` and `uakeInitiator_secure_pq`
retain an additive fault term `(rustRuntime.prFail (fullExp …)).toReal`, where **`Pr[⊥]` is the
probability that the experiment, run against the adversary, panics or does not terminate, from any
cause**. `fullExp_noLostMass` shows that `Pr[⊥] = 0` when, in addition to the fault form's
premises, `SignatureContracts` (supplying `VerifyTotal`), the three `libcrux` decapsulation
contracts (`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, `LibcruxKyberDecapsTotal`,
added in the post-quantum total corollary alongside `LibcruxCiphertextRoundTrip`),
`UuidTryParseTotal`, the address-length premise (`AddressFitsInMemory`), and the fitting-messages
premise (`A.SendsFittingCodeMessages`) hold.

## Input-domain premises

Three external input-domain premises are kept explicit rather than derived from extracted code:

* `hA : A.SendsFittingCodeMessages` restricts every bundle sent by `A` in `stepT` or
  `stepChallenge` (in both stages) to Kyber public keys whose byte length fits in `Usize.max`.
* `hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b` restricts the two parties'
  protocol addresses to UTF-8 lengths fitting in memory.
* `hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768` (post-quantum theorem only) bounds the adversary's
  step budget below `2 ^ 768`, so that a good Diffie-Hellman part of the KDF input made of three
  32-byte Diffie-Hellman outputs (768 bits, no fourth output) exists outside the query list
  (`codeFreshIn`). The full KDF input is longer: it also carries the optional fourth
  Diffie-Hellman output and the 32-byte Kyber shared secret.

## Scope limits

* **Classical adversaries only.** Neither theorem models quantum adversaries or quantum oracle
  access. Removing the Diffie-Hellman assumption in `pqxdh_secure_pq_extracted` leaves the joint
  signature unforgeability premise in place.
* **Adversary capabilities.** The game has no corruption query and no randomness-reveal query, and
  the theorems make no forward-secrecy claim; they do not distinguish the forward-secrecy
  properties of one-time and last-resort Kyber prekeys. The game still exposes keys in three ways.
  The adversary's challenge stage receives Alice's long-term input `AliceLT` (her identity key
  pair, the identity key she pins for Bob, and her plaintext), since Alice is the unauthenticated
  party. Bob's public keys reach the adversary in the messages of Bob's sessions. `revealT` returns
  the root key of a completed session of Bob, and a revealed partner makes the challenge non-fresh.
* **Synthetic wrapper and associated data.** The bundle-as-message transport, AEAD encryption of
  the initial plaintext, and Bob's confirmation message are a synthetic wrapper outside the
  extracted code. The tested key is the root key; Alice accepts upon receiving the confirmation,
  whereas production's Alice accepts when she sends. The wrapper authenticates Alice's identity
  key, Bob's identity key, and Bob's Kyber prekey as associated data. Production's message MAC
  already covers both identity keys, so the added authentication is that of Bob's Kyber prekey.
* **Single prekey kind per theorem.** Each theorem fixes `kind` (`PrekeyKind.oneTime` or
  `PrekeyKind.lastResort`); mixed runs combining both kinds are not modelled.
* **No efficiency claim.** Lean proves the advantage inequalities and query bounds only; it does
  not claim runtime efficiency of the named reductions.
* **Typed messages; parser outside.** Messages are typed Lean records (`UMsg codeTypes C`
  converted via `bundleFrom` and `wireFrom`); wire parsing and protobuf deserialisation are outside
  the statements.
* **Fresh session record per responder step.** Every call to `Protocols.PQXDH.bobStep` runs on a
  fresh `SessionRecord`: existing-session promotion and legacy-session handling are not modelled
  in the experiment (standalone code-level properties of `reuse_matching_session` and `bobStep` on
  arbitrary records are stated separately in `Protocols/PQXDH/Security/PromotionFacts.lean`).
* **Identity trust model.** Bob's identity store always trusts incoming identities; Alice pins a
  single identity key.
* **Handshake boundary.** The statements stop at the 96-byte handshake output (`root`, `chain`,
  `pqr`); the immediate Double Ratchet step and SPQR initialisation are not modelled.
* **Kyber decapsulation rejection behaviour.** A tagged Kyber ciphertext is 1,569 bytes: the
  one-byte type tag `0x08` of `Kyber1024` followed by the 1,568-byte ciphertext. `Kyber1024` is the
  only KEM key type that the extracted `kem.KeyType` recognises. Before any `libcrux` call, the
  extracted `kem.Ciphertext.deserialize` returns an explicit protocol error on an empty
  ciphertext, on any other leading tag byte (unknown key type), and on any length other than 1,569
  bytes. The key-type comparison in `kem.KeySecret.decapsulate` cannot fail on a deserialised
  ciphertext, since only one type is recognised. On a 1,569-byte `Kyber1024` ciphertext that does
  not match Bob's Kyber key, production uses Fujisaki-Okamoto implicit rejection: it returns a
  pseudorandom 32-byte secret rather than an error. Production then fails only downstream, when
  the Double Ratchet, SPQR or inner message decryption or MAC verification uses the mismatched
  shared secret. The formal contract `LibcruxKyberDecapsTotal` gives only that decapsulation
  terminates without panicking and returns a 32-byte secret. The IND-CCA term does not supply the
  missing property either: on each decapsulation query other than the challenge ciphertext,
  `GenINDCCA` answers `o.decaps sk ct` identically in both worlds, and only the challenge secret
  differs. Neither the
  totality contract nor the IND-CCA advantage therefore establishes that implicit rejection is
  pseudorandom or that later decryption or MAC verification then rejects; this remains a limit.
* **Replay store timing.** For `PrekeyKind.lastResort`, the experiment's replay store records a
  `(kyber_pre_key_id, signed_pre_key_id, base_key)` triple only when Bob completes (`bobEnc`) and
  does not reproduce production's ordering of the later store writes.
* **Kyber key generation and RNG idealisation.** `P.pqKeygen` stands for Kyber key generation,
  whose libsignal wrapper is not extracted. Bob's draws and signatures use fresh states from
  `P.coins`. `genFreshAdvantage` measures how far Alice's threaded generator is from fresh draws,
  and `CoinsDrawsUniform` idealises the OS generator.

Supporting lemmas in the code-side stack and `fullExp_noLostMass` currently have deferred proofs,
so both headline theorems depend on `sorryAx` together with the opaque extraction axioms.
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

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- **Code-side UAKE security, Diffie-Hellman bound (classical adversaries only).**

Restates `uakeInitiator_secure_dh_total` of `Protocols/PQXDH/Security/Full.lean`: for every
adversary `A` within budget `β` sending only fitting messages (`hA : A.SendsFittingCodeMessages`),
the advantage of `A` in `fullExp` (for either `PrekeyKind.oneTime` or `PrekeyKind.lastResort`) is
bounded without a `Pr[⊥]` fault term by the concrete named reductions (`sigRed`, `odhRed₅`,
`odhRed₆`, `aeRed₅`, `aeRed₆`, `genRed`) and `(β.ch.steps : ℝ) * (1 / 2 ^ 250)`. The premises are:

* the curve contracts `X25519SecretContract` and `X25519AgreementContract`;
* the `libcrux` contracts `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`,
  `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal`, and
  `LibcruxKyberDecapsTotal`;
* `SignatureContracts`, `crypto.HkdfSha256Contract H`, and `UuidTryParseTotal`;
* the generator premises `hRng` and `hSigRng` (`RngTotal` on `Dom` for both generator instances),
  `hCoins` (every state drawn from `P.coins` lies in `Dom`), and `CoinsDrawsUniform P`;
* `hPQ` (`PQKeyPairShape` on the support of `P.pqKeygen`);
* the input-domain premises `hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b` and
  `hA`.

This theorem covers **classical adversaries only**; see the module docstring for all scope limits,
input-domain premises, and the `Pr[⊥]` disclaimer. -/
theorem pqxdh_secure_dh_extracted [DecidableEq Msg] [DecidableEq C]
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
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage o codeGood (odhRed₅ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .dh A')
      + genODHAdvantage o codeGood (odhRed₆ o P.aead prm msg hasOPK kind A')
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .dh A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A') :=
  uakeInitiator_secure_dh_total P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hDraws hPQ hAddr A hA β hβ

/-- **Code-side UAKE security, post-quantum KEM-based bound (classical adversaries only).**

Restates `uakeInitiator_secure_pq_total` of `Protocols/PQXDH/Security/Full.lean`: for every
adversary `A` within budget `β` satisfying `hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768` and
sending only fitting messages (`hA : A.SendsFittingCodeMessages`), the advantage of `A` in
`fullExp` (for either `PrekeyKind.oneTime` or `PrekeyKind.lastResort`) is bounded without a
`Pr[⊥]` fault term by the concrete named reductions (`sigRed`, `ccaRed₅`, `prfRed₅`, `aeRed₅`,
`ccaRed₆`, `prfRed₆`, `prfHitRed`, `aeRed₆`, `genRed`) and statistical terms in `εpk`, `δ`, and
`Fintype.card Key ^ 3`. The premises are:

* the curve contracts `X25519SecretContract` and `X25519AgreementContract`;
* the `libcrux` contracts `LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`,
  `LibcruxCiphertextTryFrom`, `LibcruxCiphertextAsRef`, `LibcruxCiphertextRoundTrip`,
  `LibcruxKyberEncapsTotal`, and `LibcruxKyberDecapsTotal`;
* `SignatureContracts`, `crypto.HkdfSha256Contract H`, and `UuidTryParseTotal`;
* the generator premises `hRng` and `hSigRng` (`RngTotal` on `Dom` for both generator instances),
  `hCoins` (every state drawn from `P.coins` lies in `Dom`), and `CoinsDrawsUniform P`;
* the key-generation premises `hPQ` (`PQKeyPairShape` on the support of `P.pqKeygen`) and `hpk`
  (each public key has probability at most `εpk` under `P.pqKeygen`);
* the Kyber correctness premise `hδ : LibcruxKyberDeltaCorrect P δ`;
* the input-domain premises `hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b`,
  `hA`, and `hβF`.

This theorem covers **classical adversaries only**; see the module docstring for all scope limits,
input-domain premises, and the `Pr[⊥]` disclaimer. -/
theorem pqxdh_secure_pq_extracted [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed o P.aead prm msg hasOPK kind .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₅ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₅ o P.aead prm msg hasOPK kind A' β))
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₅ o P.aead prm msg hasOPK kind .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage o keyToSlice (ccaRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice (prfRed₆ o P.aead prm msg hasOPK kind A' β)
          + genPRFAdvantage o codeGood keyToSlice
              (prfHitRed o P.aead prm msg hasOPK kind codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage P.aead (aeRed₆ o P.aead prm msg hasOPK kind .pq A')
      + genFreshAdvantage P (genRed P prm msg hasOPK kind A') :=
  uakeInitiator_secure_pq_total P prm msg hasOPK kind cc
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hDraws hPQ hAddr εpk hpk δ hδ A hA β hβ hβF

end Protocols.PQXDH

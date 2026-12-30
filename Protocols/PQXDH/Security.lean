/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Full
import Protocols.PQXDH.Security.Premises

/-!
# Code-side UAKE security of extracted PQXDH

Two headline theorems bound the advantage of every budget-bounded classical adversary against
`uakeCode`, the code-side UAKE scheme that runs the extracted caller steps
`Protocols.PQXDH.aliceStep` and `Protocols.PQXDH.bobStep` at `EntryPoints.extracted`:

* `pqxdh_secure_dh_extracted` bounds the advantage by the advantages of named classical
  reductions against joint signature unforgeability, oracle Diffie-Hellman (`GenODH`), and AEAD
  ciphertext integrity (`INT_CTXT_D`), plus the statistical term
  `(β.ch.steps : ℝ) / 2 ^ 250`. It uses no security property of the KEM.
* `pqxdh_secure_kem_extracted` bounds the advantage by the advantages of named classical
  reductions against joint signature unforgeability, KEM IND-CCA (`GenINDCCA`), KDF
  pseudorandomness (`GenPRF`), and AEAD ciphertext integrity (`INT_CTXT_D`), plus statistical terms
  in the Kyber correctness error `δ`, the Kyber public-key guessing bound `εpk` (through
  `collTerm`), and `2 ^ 768 = Fintype.card Key ^ 3`. It uses no Diffie-Hellman advantage term.

Two corollaries, `pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted`, replace
each named advantage term by a constant `ε` that bounds the advantage of every adversary of its
game, with no limit on running time. Unlike the two headlines above and the model theorems in
`Protocols/Models/PQXDHGen/Security.lean` (where no hypothesis bounds every adversary of a game),
`pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted` are the only statements of
the code-side and fallible-primitive security stack whose premises bound every adversary of a
game. Each added game bound ranges over every adversary of its game, with no running-time limit.
Until the bounds carry a resource model, small values of `ε` in these game bounds are generally
unjustified for computational primitives, although a degenerate scheme, such as a toy AEAD whose
decryption always rejects, can meet a game bound with `ε = 0`. The reduction forms of the two
headlines are the statements whose right-hand sides can be small for concrete primitives. The
fixtures check the game bounds at `ε = 1`, which makes the numerical conclusions vacuous.

Both headline theorems take their premises in two records of
`Protocols/PQXDH/Security/Premises.lean`: `ExtractedContracts P prm (max 1 β.ch.challenges)`,
shared by both, and
`ExtractedKEMContracts P εpk δ`, for the KEM-based theorem only.

The advantage terms on the right-hand side are unquantified computational quantities, not hardness
premises: each term measures one named reduction in its own game, and neither theorem bounds those
terms. By contrast, the statistical terms come from premises on distributions. The generator
contract `CoinsDrawsFresh P (max 1 β.ch.challenges)` idealises the draws of Alice's threaded
generator, from a state drawn from `P.coins`, as independent and uniform for up to
`max 1 β.ch.challenges` draws; `genFreshAdvantage_genRed_eq_zero`
(`Protocols/PQXDH/Security/GenFreshZero.lean`) shows that this makes the generator game's advantage
`0`, so no `genFreshAdvantage` term appears in either bound. A domain `Dom` on which both generator
views are total contains every state drawn from `P.coins`. `pqKeyShape` fixes the shape of every
key pair in the support of `P.pqKeygen`, and `pkMaxProb` bounds by `εpk` the probability that
`P.pqKeygen` returns any given public key. `LibcruxKyberDeltaCorrect P δ` bounds by `δ` the
probability that Kyber decapsulation fails to recover the encapsulated secret.

Both theorems cover **classical adversaries only** and apply to both one-time
(`PrekeyKind.oneTime`) and last-resort (`PrekeyKind.lastResort`) Kyber prekeys. They restate
`uakeInitiator_secure_dh_total` and `uakeInitiator_secure_kem_total` of
`Protocols/PQXDH/Security/Full.lean`, which assemble the bounds from the frozen model theorems
`Protocols.Models.PQXDHGen.pqxdh_secure_dh` and `Protocols.Models.PQXDHGen.pqxdh_secure_pq` at
`codeOps P.withCodeKeygen` and drop the fault term via `fullExp_noLostMass`.

## Experiment and advantage

The experiment `fullExp` (`AKE.UAKE.PartneredExp` over `uakeCode`) models one initiator (Alice)
and one responder (Bob) with one fixed Kyber prekey kind `kind` (`PrekeyKind.oneTime` or
`PrekeyKind.lastResort`). The adversary `A` controls the network, receives Alice's long-term input
(including her identity key pair), and stays within the two-stage query budget `β` (`β.ch` before
the test key and `β.po` after it). The experiment draws a uniform challenge bit `b`, runs `A`'s
challenge stage, and then takes one of three branches:

* if Alice does not accept, the post stage runs with no key (`none`) in both worlds, and `A` wins
  if its guess equals `b` (a random guess wins with probability `1/2`);
* if Alice accepts without a matching, already-completed partner session of Bob, `A` wins;
* otherwise the post stage receives Alice's root key (`b = false`) or a uniform 32-byte key
  (`b = true`), and `A` wins if its guess equals `b`.

In both post-stage branches, if `A` has revealed the root key of a partner session of Bob, a fair
coin replaces the comparison of its guess with `b`. The advantage is `Adv(A) = |Pr[win] - 1/2|`
(`fullAdvantage`), which lies in `[0, 1/2]`. A right-hand side of `1/2` or more is vacuous.

## Fault mass `Pr[⊥]`

In `Protocols/PQXDH/Security/Full.lean`, `uakeInitiator_secure_dh` and `uakeInitiator_secure_kem`
retain an additive fault term `(rustRuntime.prFail (fullExp …)).toReal`. Here **`Pr[⊥]` is the
probability that the experiment, run against the adversary, panics or does not terminate, from any
cause**. `fullExp_noLostMass` shows that `Pr[⊥] = 0` when the fault form's premises hold together
with `SignatureContracts` (supplying `VerifyTotal`), the three `libcrux` decapsulation contracts
(`LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`, and `LibcruxKyberDecapsTotal`, added in
the KEM-based total corollary alongside `LibcruxCiphertextRoundTrip`), `UuidTryParseTotal`, the
address-length premise (`AddressFitsInMemory`), and the fitting-messages premise
(`A.SendsFittingCodeMessages`).

## Input-domain premises

Three external input-domain premises remain explicit rather than derived from extracted code:

* `hA : A.SendsFittingCodeMessages` restricts every bundle sent by `A` in `stepT` or
  `stepChallenge` (in both stages) to Kyber public-key data of byte length strictly less than
  `Usize.max`, leaving room for the 1-byte tag that `serialize` adds. It checks no other field.
* The field `addrFits : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b` of
  `ExtractedContracts` restricts the two parties' protocol addresses to UTF-8 lengths that fit in
  memory.
* `hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768` (KEM-based theorem only) keeps the adversary's
  step budget below `2 ^ 768`, so that a good Diffie-Hellman part of the KDF input made of three
  32-byte Diffie-Hellman outputs (768 bits, with no fourth output) exists outside the query list.
  The witness `codeFreshIn` (`Protocols/PQXDH/Security/Requirements.lean`) is computable: it scans
  `natToGIn 0`, …, `natToGIn L.length` by byte-list comparison, and `codeFreshIn_good` proves that
  the scan succeeds under `hβF`. The full KDF input is longer: it also carries the optional fourth
  Diffie-Hellman output and the 32-byte Kyber shared secret.

## Scope limits

* **Classical adversaries only.** Neither theorem models quantum adversaries or quantum oracle
  access. Both theorems keep the joint signature unforgeability advantage
  `(sigRed ...).advantage.toReal` on the right-hand side as a computational advantage term rather
  than a hardness premise. Dropping the Diffie-Hellman advantage terms in
  `pqxdh_secure_kem_extracted` leaves that classical joint signature advantage term in place.
* **Adversary capabilities and error interface.** The game has no corruption query and no
  randomness-reveal query, and the theorems make no forward-secrecy claim. They do not distinguish
  the forward-secrecy properties of one-time and last-resort Kyber prekeys. The game still exposes
  keys in three ways: the challenge stage gives the adversary Alice's long-term input `AliceLT`
  (her identity key pair, the identity key she pins for Bob, and her plaintext), Bob's public keys
  appear in his session messages, and `revealT` returns the root key of a completed responder
  session (making a partnered challenge non-fresh). Every step rejection collapses to a single
  rejection answer in the adversary interface, so caller-visible error distinctions and timing
  differences are outside the adversary interface.
* **Per-session prekey pairing.** In `uakeCode`, each responder session holds only the single
  `(EC, Kyber)` prekey pair opened for that session. Production Rust looks up EC one-time prekeys
  and Kyber prekeys independently by ID in shared stores. Cross-bundle mixing of an EC prekey from
  one published bundle with a Kyber prekey from another bundle is therefore outside the experiment.
* **Synthetic wrapper, associated data, and omitted KDF/MAC context.** The bundle-as-message
  transport, AEAD encryption of the initial plaintext, and Bob's confirmation message form a
  synthetic wrapper outside the extracted code. The tested key is the root key, and Alice accepts
  on receiving Bob's confirmation rather than when she sends as in production. The wrapper passes
  Alice's identity key, Bob's identity key, and Bob's Kyber prekey as associated data to `P.aead`.
  Integrity of that associated data is qualified by the AEAD ciphertext-integrity advantage
  (`INT_CTXT_D_Advantage`), not unconditional for every `P.aead`. Production omits Bob's Kyber
  prekey and session context from both the KDF input and the message MAC, so production relies on
  KEM binding properties that this synthetic associated-data wrapper abstracts away. Optional
  `addresses = None` MAC verification and unauthenticated outer metadata (`registration_id`,
  `device_id`, and the low version nibble) are also outside the experiment.
* **Single prekey kind and absent signature domain separation.** Each theorem fixes one `kind`
  (`PrekeyKind.oneTime` or `PrekeyKind.lastResort`), so mixed runs combining both kinds are not
  modelled. In addition, production's Kyber prekey signature covers only the serialised KEM public
  key without domain-separating one-time from last-resort keys, and the bundle carries no role
  flag.
* **Cross-primitive identity key reuse.** Both `uakeCode` and the frozen model reuse a single
  long-term Curve25519 `IdentityKeyPair` for both X25519 Diffie-Hellman key agreement and XEdDSA
  prekey signing. The signature reduction accounts for this reuse under the joint
  signature-with-agreement-oracle game (`SignatureAlg.JointAdversary` /
  `SignatureAlg.jointUnforgeableExp`). The remaining reductions (`GenODH`, `GenINDCCA`, `GenPRF`)
  do not expose a signing oracle under the identity key. XEdDSA totality and completeness are
  stated as own-code theorems in `Protocols/PQXDH/XEdDSA.lean` from `X25519SecretContract` and
  `Sha512PartsTotal` (discharging `SignatureContracts`, with proofs currently deferred); upstream
  `curve25519-dalek` source-match gaps remain tracked in `Protocols/LEDGER.md`.
* **Handshake boundary.** The statements stop at the 96-byte handshake output (`root`, `chain`,
  `pqr`), which production derives with the hardcoded Kyber-1024 HKDF info label
  `WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024`. The immediate Double Ratchet step (Alice's
  sending ratchet DH against Bob's signed prekey and Bob's receive-side ratchet step that discards
  `chain_key`), SPQR V1 initialisation, the receive-side `spqr::recv` call on unauthenticated
  `pq_ratchet` bytes before the MAC check, and the initial message layer (AES-256-CBC with an
  8-byte truncated HMAC-SHA256, whose forgery floor is `q_dec / 2^64`) are not modelled.
* **No efficiency claim.** Lean proves the advantage inequalities and query bounds only. It makes
  no claim about the runtime efficiency of the named reductions.
* **Single tested session.** `fullExp` tests one key of one initiator session. No bound for
  several tested sessions is stated; a hybrid argument would multiply each bound by the number of
  tested sessions.
* **Typed messages; parser outside.** Messages are typed Lean records (`UMsg codeTypes C`,
  converted via `bundleFrom` and `wireFrom`). Wire parsing and protobuf deserialisation are outside
  the statements.
* **Fresh session record per responder step.** Every call to `Protocols.PQXDH.bobStep` runs on a
  fresh `SessionRecord`. Persistent unacknowledged `PreKeySignalMessage` re-wrapping across
  multiple messages, promotion of existing or legacy v3 sessions, and the 40-state session archive
  window are not modelled in the experiment. Standalone code-level properties of
  `reuse_matching_session` and `bobStep` on arbitrary records appear in
  `Protocols/PQXDH/Security/PromotionFacts.lean`.
* **Identity trust model.** Bob's identity store always trusts incoming identities, and Alice pins
  a single identity key.
* **Canonicality checks and Kyber decapsulation rejection.** `pqxdh_accept` checks canonicality on
  the incoming ephemeral `base_key` only, not on other Curve25519 keys. A tagged Kyber ciphertext
  is 1,569 bytes: the one-byte `Kyber1024` type tag `0x08` followed by the 1,568-byte ciphertext.
  `Kyber1024` is the only KEM key type that extracted `kem.KeyType` recognises. Before any
  `libcrux` call, extracted `kem.Ciphertext.deserialize` returns an explicit protocol error on an
  empty ciphertext, on any other leading tag byte, and on any length other than 1,569 bytes.
  Because only one type is recognised, the key-type comparison in `kem.KeySecret.decapsulate`
  cannot fail on a deserialised ciphertext. On a 1,569-byte `Kyber1024` ciphertext that does not
  match Bob's key, production uses Fujisaki-Okamoto implicit rejection: it returns a pseudorandom
  32-byte secret and fails only downstream at the Double Ratchet, SPQR, or inner message decryption
  and MAC check. The formal contract `LibcruxKyberDecapsTotal` guarantees only termination without
  panic and a 32-byte output. The IND-CCA advantage term does not supply implicit-rejection
  pseudorandomness either: on every decapsulation query other than the challenge ciphertext,
  `GenINDCCA` answers `o.decaps sk ct` identically in both worlds and varies only the challenge
  secret. Neither the totality contract nor the IND-CCA term therefore establishes that implicit
  rejection is pseudorandom or that later decryption or MAC check rejects.
* **Replay store timing.** For `PrekeyKind.lastResort`, the experiment's replay store records a
  `(kyber_pre_key_id, signed_pre_key_id, base_key)` triple when Bob completes (`bobEnc`). It does
  not reproduce production's ordering across separate identity, prekey, and session stores.
* **Kyber key generation and RNG idealisation.** `P.pqKeygen` stands for Kyber key generation,
  whose libsignal wrapper is not extracted. Bob's draws and signatures use fresh states from
  `P.coins`. Alice's draws thread one generator state across her attempts;
  `CoinsDrawsFresh P (max 1 β.ch.challenges)` idealises the OS generator for those draws as
  independent and uniform, and `genFreshAdvantage_genRed_eq_zero`
  (`Protocols/PQXDH/Security/GenFreshZero.lean`) removes the generator advantage term from both
  bounds.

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
  genODHAdvantage genCCAAdvantage genPRFAdvantage
  sigOf GenODHAdversary GenCCAAdversary GenPRFAdversary)

namespace Protocols.PQXDH

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

section

variable [DecidableEq Msg] [DecidableEq C]
  (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
  (kind : PrekeyKind) (cc : CodeConsts)

/-- **Code-side UAKE security bound: Diffie-Hellman route, classical adversaries only.**

  `Adv(A) ≤ ε_sig + q_B / 2^250 + ε_odh,5 + ε_odh,6 + ε_ae,5 + ε_ae,6`.

Here `Adv(A) = fullAdvantage P prm msg hasOPK kind cc A` is the advantage of `A` in `fullExp`
(see the module docstring for the experiment and advantage definition), `q_B = β.ch.steps` is the
cap on messages delivered to Bob before the test key, and `s = β.ch.steps + β.po.steps` is the cap
across both stages. Write `A' = dropReplays kind A`. For `PrekeyKind.oneTime`, `A'` is `A`
reindexed to the model scheme with no filtering. For `PrekeyKind.lastResort`, `A'` answers locally,
without forwarding, every initial message to Bob (in either stage) whose triple
`(kyber_pre_key_id, signed_pre_key_id, base_key)` equals that of an initial message Bob already
accepted, and forwards every other query. Each `ε` is the advantage of one named classical
reduction built from `A'` at `o = codeOps P.withCodeKeygen`. Index `5` marks a reduction that runs
the challenge stage only (before the test key), and index `6` marks one that runs both stages:

* `ε_sig` (`sigRed .dh A'`): winning probability in the joint signature unforgeability game for
  Bob's identity key, with both a signing oracle and a Diffie-Hellman agreement oracle on that same
  key;
* `q_B / 2^250` (`(β.ch.steps : ℝ) / 2 ^ 250`): statistical bound on the event that, in a run
  without a signature forgery, a session of Bob evaluates Alice's key material on an honest bundle
  before she computes it (`preHitProb_le`). It combines the single-value bound `1 / 2^250` (the
  probability that Alice's fresh ephemeral key gives any fixed X25519 agreement value with a valid
  peer key) with at most `q_B = β.ch.steps` earlier steps of Bob;
* `ε_odh,5`, `ε_odh,6` (`odhRed₅ A'`, `odhRed₆ A'` in `GenODH`): real-versus-random distinguishing
  advantage for Alice's derived keys with a KDF derivation oracle on Bob's signed prekey (at most
  `q_B` derivations in stage 5 and `s` derivations in stage 6);
* `ε_ae,5`, `ε_ae,6` (`aeRed₅ .dh A'`, `aeRed₆ .dh A'` in `INT_CTXT_D`): probability of forging a
  ciphertext accepted by the decryption oracle of the synthetic wrapper cipher `P.aead`.

The bound has no `Pr[⊥]` fault term and no generator-freshness term: `fullExp_noLostMass` sets
`Pr[⊥] = 0`, and `CoinsDrawsFresh P (max 1 β.ch.challenges)` in `hC` makes the advantage of
Alice's threaded generator `0` (`genFreshAdvantage_genRed_eq_zero`).

The computational advantages on the right-hand side are not bounded by the theorem, and the
theorem makes no running-time claim for `A` or for any reduction. This is the Diffie-Hellman
route, for classical adversaries only: there is no quantum adversary and no quantum oracle.
Supporting lemmas and `fullExp_noLostMass` currently have deferred proofs, so the axiom closure
contains `sorryAx`. See the module docstring for the scope limits and `Pr[⊥]` disclaimer.

*Premises.* Restates `uakeInitiator_secure_dh_total` (`Protocols/PQXDH/Security/Full.lean`) with
its premises bundled in `ExtractedContracts P prm (max 1 β.ch.challenges)`
(`Protocols/PQXDH/Security/Premises.lean`): the curve, `libcrux`, SHA-512 (`Sha512PartsTotal`),
HKDF, and `uuid` contracts, a common generator domain containing `support P.coins`,
`CoinsDrawsFresh P (max 1 β.ch.challenges)`, the Kyber1024 shape of key pairs from `P.pqKeygen`,
and `AddressFitsInMemory` for both addresses. `hA : A.SendsFittingCodeMessages` requires that
every bundle `A` sends has Kyber public-key data of byte length strictly less than `Usize.max`,
leaving room for the 1-byte tag that `serialize` adds, and `hβ` enforces the budget `β`. -/
theorem pqxdh_secure_dh_extracted
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := by
  obtain ⟨H, hH⟩ := hC.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  exact uakeInitiator_secure_dh_total P prm msg hasOPK kind cc
    hC.x25519Secret hC.x25519Agreement hC.pkFrom hC.skFrom hC.ctFrom hC.ctRef
    hC.encapsTotal hC.decapsTotal hC.sha512 H hH hC.uuid
    Dom hRng hSigRng hCoins hC.pqKeyShape hC.addrFits
    A hA β hβ hC.drawsFresh

/-- **Code-side UAKE security bound: KEM route, classical adversaries only.**

  `Adv(A) ≤ ε_sig + coll`
          `+ N · (δ + ε_cca,5 + ε_cca,6 + ε_prf,5 + ε_prf,6 + ε_hit + s / 2^768)`
          `+ ε_ae,5 + ε_ae,6`.

Here `Adv(A) = fullAdvantage P prm msg hasOPK kind cc A` is the advantage of `A` in `fullExp`
(see the module docstring for the experiment and advantage definition),
`s = β.ch.steps + β.po.steps` is the cap on all messages delivered to Bob across both stages,
`N = mult kind β` is the guessing factor (`β.ch.opens` for `PrekeyKind.oneTime` and `1` for
`PrekeyKind.lastResort`), and `coll = collTerm kind β εpk` is the Kyber public-key collision term
(`(β.ch.opens ^ 2 + β.po.opens) * εpk` for one-time prekeys and `0` for a last-resort key). Write
`A' = dropReplays kind A`. For `PrekeyKind.oneTime`, `A'` is `A` reindexed to the model scheme
with no filtering. For `PrekeyKind.lastResort`, `A'` answers locally, without forwarding, every
initial message to Bob (in either stage) whose triple
`(kyber_pre_key_id, signed_pre_key_id, base_key)` equals that of an initial message Bob already
accepted, and forwards every other query. Each `ε` is the advantage of one named classical
reduction built from `A'` at `o = codeOps P.withCodeKeygen` (`Fintype.card Key = 2^256`, so
`(Fintype.card Key)^3 = 2^768`). Index `5` marks a reduction that runs the challenge stage only
(before the test key), and index `6` marks one that runs both stages:

* `ε_sig` (`sigRed .pq A'`): winning probability in the classical joint signature unforgeability
  game for Bob's identity key, with both a signing oracle and a Diffie-Hellman agreement oracle on
  that same key;
* `coll` (`collTerm kind β εpk`): statistical bound on Kyber public-key collisions, given that
  `P.pqKeygen` returns any fixed public key with probability at most `εpk`;
* `δ` (`(δ : ℝ)`, multiplied by `N`): statistical bound on Kyber decryption failures from
  `LibcruxKyberDeltaCorrect P δ`;
* `ε_cca,5`, `ε_cca,6` (`ccaRed₅ A' β`, `ccaRed₆ A' β` in `GenINDCCA`): real-versus-random
  distinguishing advantage for the encapsulated Kyber secret with a decapsulation oracle that
  refuses the challenge ciphertext (at most `β.ch.steps` decapsulations in stage 5 and `s` in
  stage 6);
* `ε_prf,5`, `ε_prf,6`, `ε_hit` (`prfRed₅ A' β`, `prfRed₆ A' β`, `prfHitRed codeFreshIn A' β` in
  `GenPRF`): distinguishing advantage between the real HKDF keyed by a uniform 32-byte Kyber secret
  and a random function returning three independent uniform 32-byte keys. `prfHitRed` queries the
  computable fresh input `codeFreshIn` and tests whether some decapsulation secret recorded in
  Bob's steps derives the answer on that input. It skips its final query and returns `false` when
  the guessing slots (`mult kind β`) are zero or no target Diffie-Hellman input exists;
* `s / 2^768` (multiplied by `N`): statistical bound on the probability that, in the ideal world,
  the uniform triple of three 32-byte keys returned on the fresh input equals one of at most `s`
  triples derived on that input from the recorded decapsulation secrets;
* `ε_ae,5`, `ε_ae,6` (`aeRed₅ .pq A'`, `aeRed₆ .pq A'` in `INT_CTXT_D`): probability of forging a
  ciphertext accepted by the decryption oracle of the synthetic wrapper cipher `P.aead`.

The bound has no `Pr[⊥]` fault term, no generator-freshness term, and no Diffie-Hellman advantage
term: `fullExp_noLostMass` sets `Pr[⊥] = 0`, and `CoinsDrawsFresh P (max 1 β.ch.challenges)` in
`hC` makes the advantage of Alice's threaded generator `0` (`genFreshAdvantage_genRed_eq_zero`).

The computational advantages on the right-hand side are not bounded by the theorem, and the
theorem makes no running-time claim for `A` or for any reduction. This is the KEM route, for
classical adversaries only: there is no quantum adversary, no quantum oracle, no post-quantum
signature (the classical XEdDSA term `sigRed` remains on the right-hand side), and no running-time
claim. Supporting lemmas and `fullExp_noLostMass` currently have deferred proofs, so the axiom
closure contains `sorryAx`. See the module docstring for the scope limits and `Pr[⊥]` disclaimer.

*Premises.* Restates `uakeInitiator_secure_kem_total` (`Protocols/PQXDH/Security/Full.lean`) with
its premises bundled in `ExtractedContracts P prm (max 1 β.ch.challenges)` (as for
`pqxdh_secure_dh_extracted`) and `ExtractedKEMContracts P εpk δ`
(`Protocols/PQXDH/Security/Premises.lean`: `LibcruxCiphertextRoundTrip`, the point-probability
bound `εpk` on `P.pqKeygen`, and `LibcruxKyberDeltaCorrect P δ`), together with
`hA : A.SendsFittingCodeMessages`, `hβ`, and `hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768`. -/
theorem pqxdh_secure_kem_extracted
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := by
  obtain ⟨H, hH⟩ := hC.hkdf
  obtain ⟨Dom, hRng, hSigRng, hCoins⟩ := hC.rng
  exact uakeInitiator_secure_kem_total P prm msg hasOPK kind cc
    hC.x25519Secret hC.x25519Agreement hC.pkFrom hC.skFrom hC.ctFrom hC.ctRef
    hKem.ctRoundTrip hC.encapsTotal hC.decapsTotal hC.sha512 H hH hC.uuid
    Dom hRng hSigRng hCoins hC.pqKeyShape hC.addrFits
    εpk hKem.pkMaxProb δ hKem.deltaCorrect
    A hA β hβ hβF hC.drawsFresh


/-- **ε-form of `pqxdh_secure_dh_extracted` (Diffie-Hellman route, classical adversaries only).**

Each added game bound (`∀ B`) ranges over all adversaries of that game, without a running-time
limit. Until the bounds carry a resource model, small values of `ε` in these game bounds are
generally unjustified for computational primitives, although a degenerate scheme, such as a toy
AEAD whose decryption always rejects, can meet a game bound with `ε = 0`. The other premises are
those of `pqxdh_secure_dh_extracted`. The reduction form `pqxdh_secure_dh_extracted` above is
the statement whose right-hand side can be small for concrete primitives. The fixtures use `ε = 1`,
which makes the numerical conclusion vacuous.

  `Adv(A) ≤ εsig + q_B / 2^250 + 2 · εodh + 2 · εaead`.

If every joint signature adversary has advantage at most `εsig`, every `GenODH` adversary at most
`εodh`, and every `INT_CTXT_D` adversary against `P.aead` at most `εaead`, then under the premises
of `pqxdh_secure_dh_extracted` the advantage of `A` in `fullExp` satisfies the bound above, with
`q_B = β.ch.steps`. The axiom closure is that of `pqxdh_secure_dh_extracted`. -/
theorem pqxdh_secure_dh_eps_extracted
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εsig εodh εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenODHAdversary o, genODHAdvantage codeGood B ≤ εodh) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + (β.ch.steps : ℝ) / 2 ^ 250 + 2 * εodh + 2 * εaead := by
  intro o hsig hodh haead
  refine (pqxdh_secure_dh_extracted P prm msg hasOPK kind cc A hA β hβ hC).trans ?_
  calc _ ≤ εsig + (β.ch.steps : ℝ) / 2 ^ 250 + εodh + εodh + εaead + εaead := by
        gcongr
        · exact hsig _
        · exact hodh _
        · exact hodh _
        · exact haead _
        · exact haead _
    _ = _ := by ring

/-- **ε-form of `pqxdh_secure_kem_extracted` (KEM route, classical adversaries only).**

Each added game bound (`∀ B`) ranges over all adversaries of that game, without a running-time
limit. Until the bounds carry a resource model, small values of `ε` in these game bounds are
generally unjustified for computational primitives, although a degenerate scheme, such as a toy
AEAD whose decryption always rejects, can meet a game bound with `ε = 0`. The other premises are
those of `pqxdh_secure_kem_extracted`. The reduction form `pqxdh_secure_kem_extracted` above is
the statement whose right-hand side can be small for concrete primitives. The fixtures use `ε = 1`,
which makes the numerical conclusion vacuous.

  `Adv(A) ≤ εsig + coll + N · (δ + 2 · εkem + 3 · εkdf + s / 2^768) + 2 · εaead`.

If every joint signature adversary has advantage at most `εsig`, every `GenINDCCA` adversary at
most `εkem`, every `GenPRF` adversary at most `εkdf`, and every `INT_CTXT_D` adversary against
`P.aead` at most `εaead`, then under the premises of `pqxdh_secure_kem_extracted` the advantage of
`A` in `fullExp` satisfies the bound above, with `s = β.ch.steps + β.po.steps`, `N = mult kind β`,
and `coll = collTerm kind β εpk`. By prekey kind:

* for `PrekeyKind.oneTime`, `N = β.ch.opens` and `coll = (β.ch.opens ^ 2 + β.po.opens) * εpk`, so
  the right-hand side is
  `εsig + (β.ch.opens ^ 2 + β.po.opens) * εpk`
  `+ β.ch.opens · (δ + 2 · εkem + 3 · εkdf + s / 2^768) + 2 · εaead`;
* for `PrekeyKind.lastResort`, `N = 1` and `coll = 0`, so the right-hand side simplifies to
  `εsig + δ + 2 · εkem + 3 · εkdf + s / 2^768 + 2 · εaead`.

The axiom closure is that of `pqxdh_secure_kem_extracted`. -/
theorem pqxdh_secure_kem_eps_extracted
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ)
    (εsig εkem εkdf εaead : ℝ) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ εsig) →
    (∀ B : GenCCAAdversary o, genCCAAdvantage keyToSlice B ≤ εkem) →
    (∀ B : GenPRFAdversary o, genPRFAdvantage codeGood keyToSlice B ≤ εkdf) →
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ εaead) →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      εsig + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ) + 2 * εkem + 3 * εkdf + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + 2 * εaead := by
  intro o hsig hkem hkdf haead
  refine (pqxdh_secure_kem_extracted P prm msg hasOPK kind cc A hA β hβ hβF hC εpk δ hKem).trans ?_
  generalize (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768 = s
  calc _ ≤ εsig + collTerm kind β εpk
          + (mult kind β : ℝ) * ((δ : ℝ) + εkem + εkem + εkdf + εkdf + εkdf + s)
          + εaead + εaead := by
        gcongr
        · exact hsig _
        · exact hkem _
        · exact hkem _
        · exact hkdf _
        · exact hkdf _
        · exact hkdf _
        · exact haead _
        · exact haead _
    _ = _ := by ring

end

end Protocols.PQXDH

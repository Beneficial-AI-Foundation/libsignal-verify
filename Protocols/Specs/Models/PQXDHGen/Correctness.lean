/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness
import Protocols.Specs.AxiomSets

/-!
# Spec summary: correctness of the first message in the PQXDH model with fallible primitives

This file freezes `Protocols.Models.PQXDHGen.pqxdh_correct` of
`Protocols/Models/PQXDHGen/Correctness.lean`, together with the experiment and the event that the
theorem states. `Protocols/Specs/Models/PQXDHGen.lean` freezes the other statements of the model.

## The claim

Alice and Bob run one honest handshake, `honestRun o c`, on the primitives `o` and the fixed
inputs `c`. The handshake has these steps:

1. Bob signs his signed prekey, draws a Kyber key pair from `o.pqKeys`, signs it and publishes his
   bundle.
2. Alice runs her step `aliceStepDraw` on the bundle.
3. Bob runs his step `bobStep` on her message. His step also takes his honest stores and the fresh
   session record.

Alice then sends the first message, `firstMessage ae key m`. She encrypts the plaintext `m` with
the AEAD scheme `ae`. She uses the key that `key` takes from her handshake keys, and her associated
data `aliceAD`. Bob decrypts the ciphertext. He uses the key that `key` takes from his handshake
keys, and his associated data `bobAD`. The experiment `honestFirstMessageRun o ae key c m` runs
`honestRun` and then `firstMessage`.

The success event is `firstMessageDelivered m`. It means that:

- the run returned both views,
- Bob decrypted `m`,
- the two views hold the same `Keys`,
- the chain index is `0`.

`pqxdh_correct` says that this event has probability at least `1 - δ`, where `δ` bounds the
correctness error of the Kyber operations of `o`.

A rejection or an error never counts as success. The run returns `none` in these cases:

- One of Bob's two signatures returns an error.
- Alice's step or Bob's step returns an error.
- Bob's step returns no keys.

The run returns Alice's view and `none` when decryption returns `none`. The event is `False` on
both outcomes.

## The parameters and hypotheses

The binders of `pqxdh_correct` are, in order:

- `{t : Types}`, `{Msg κ C : Type}`, `[DecidableEq Msg]`, `[SampleableType κ]`: the types of the
  primitives (`Types`, `Protocols/Models/PQXDHGen/Basic.lean`), and the plaintexts, keys and
  ciphertexts of the AEAD scheme. `[SampleableType κ]` lets a key be drawn uniformly from `κ`, and
  `AEAD.PerfectlyCorrect` needs this draw.
- `o : Ops t`: the fallible primitives (`Ops`, `Protocols/Models/PQXDHGen/Basic.lean`).
- `c : Inputs t`: the fixed key pairs, addresses, IDs, version and message fields of the run
  (`Inputs`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `valid`, `shape`, `good`, `cipher`: predicates on curve25519 key pairs (`EC t`), Kyber key pairs
  (`PQ t`), byte strings and Kyber ciphertexts that the hypotheses below share (`EC` and `PQ`,
  `Protocols/Models/PQXDHGen/Basic.lean`).
- `hPQ : PqKeysShape o shape`: every Kyber key pair that `o.pqKeys` draws satisfies `shape`
  (`PqKeysShape`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hDraw : AliceDrawValid o valid shape good cipher`: on a Kyber key pair that satisfies `shape`,
  every draw of `o.aliceDraw` returns a valid base key pair and an encapsulation that has a good
  secret and a ciphertext that satisfies `cipher` (`AliceDrawValid`,
  `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hSign : SignValid o valid`: on a valid key pair, every draw of `o.sign` returns a signature that
  `o.verify` accepts (`SignValid`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hAgree : AgreeSymm o valid good`: on two valid key pairs, the two agreements return the same
  good value (`AgreeSymm`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hCanonical : PubCanonical o valid`: `o.canonical` accepts the public key of every valid key
  pair (`PubCanonical`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hDerive : DeriveReturns o good`: on good inputs, `o.derive` returns keys with the chain index
  `0` (`DeriveReturns`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hFresh : FreshNoReuse o`: `o.reuse` on the fresh session record returns `false` and the fresh
  record (`FreshNoReuse`, `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `hc : Honest o valid c`: the key pairs of `c` are valid, the message version passes the check
  of the model (`o.preKyber c.version = false`), and both account checks return (`Honest`,
  `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`).
- `ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C`: the AEAD scheme of the first message
  (`AEAD.Scheme`, `Protocols/ToVCVio/CryptoFoundations/AEAD.lean`). Its associated data is a triple
  of two curve25519 public keys and a Kyber public key.
- `hAead : AEAD.PerfectlyCorrect ae`: for every plaintext and associated data, the experiment
  `AEAD.CorrectExp` returns `true` with probability `1` (`AEAD.PerfectlyCorrect`,
  `Protocols/ToVCVio/CryptoFoundations/AEAD.lean`). The experiment draws a key uniformly from `κ`,
  encrypts the plaintext and decrypts the ciphertext.
- `key : Keys t → κ`: the function that takes the AEAD key from the handshake keys (`Keys`,
  `Protocols/Models/PQXDHGen/Basic.lean`).
- `m : Msg`: the plaintext of the first message.
- `δ : ℝ≥0∞`: the bound on the correctness error of the Kyber operations.
- `hδ : KemDeltaCorrect o δ`: `δ` bounds the correctness error of the KEM scheme `kemOf o` under
  the `ProbComp` runtime (`KemDeltaCorrect`,
  `Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`). By `kemOf_deltaCorrect_iff`, this
  hypothesis holds if and only if the experiment `kemOK o` returns `true` with probability at least
  `1 - δ`.

The statement does not take `DecapsReturns`, a separate premise that decapsulation returns a good
secret on every Kyber key pair and ciphertext of the right shape. Instead, `hδ` bounds how often
decapsulation fails or returns a different secret on the draws of the experiment `kemOK o`.
`cipher` occurs only in `hDraw`.

## The checks

`recall` checks that its type is definitionally equal to the type of the declared constant. When
the `recall` gives a body, `recall` also checks that the body is definitionally equal to the
declared body. `guard_axioms c = S` fails unless the names of the axioms that `c` depends on are
exactly the names in the set `S` of `Protocols/Specs/AxiomSets.lean`. So the build fails if a
recalled type or a given body stops being definitionally equal to its source, or if the set of
axiom names changes. A change that keeps both properties passes these checks.
-/

open Protocols.AxiomSets

/-! ## The experiment and the event

This section recalls these definitions, each with its body:

- `honestRun`, the honest handshake.
- `aliceAD` and `bobAD`, the associated data of the two parties.
- `firstMessage`, the first message.
- `honestFirstMessageRun`, the experiment of the statement.
- `firstMessageDelivered`, the success event of the experiment. -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.honestRun {t : Types} (o : Ops t) (c : Inputs t) :
    ProbComp (Option (AView t × BView t)) := do
  let .ok σ₁ ← o.sign c.ikB.2 (o.encodeEC c.spk.1) | return none
  let pq ← o.pqKeys
  let .ok σ₂ ← o.sign c.ikB.2 (o.encodePQ pq.1) | return none
  let b : Bundle t := ⟨c.ikB.1, c.spk.1, c.signedId, σ₁, pq.1, c.kyberId, σ₂,
    c.opk.map Prod.fst, c.opk.map fun _ => c.oneId⟩
  let .ok av ← aliceStepDraw o c.a c.b (.ok true) (.ok c.ikA) (.ok none) b | return none
  let m : Wire t := ⟨c.version, b.oneId, b.signedId, some (b.kyberId, av.ct),
    av.params.base.1, c.ikA.1, c.tail⟩
  let .ok (some bv) := (bobStep o c.a c.b (.ok true) (honestStores o c pq) m o.fresh).1
    | return none
  return some (av, bv)

guard_axioms Protocols.Models.PQXDHGen.honestRun = standardAxioms

open Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.aliceAD {t : Types} (a : AView t) : t.Pub × t.Pub × t.PK :=
  (a.params.identity.1, a.params.remote, a.params.kyber)

guard_axioms Protocols.Models.PQXDHGen.aliceAD = noAxioms

open Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.bobAD {t : Types} (b : BView t) : t.Pub × t.Pub × t.PK :=
  (b.params.remote, b.params.identity.1, b.params.kyber.1)

guard_axioms Protocols.Models.PQXDHGen.bobAD = noAxioms

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.firstMessage {t : Types} {Msg κ C : Type}
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (m : Msg) (a : AView t) (b : BView t) :
    ProbComp (AView t × Option (BView t × Msg)) := do
  let body ← ae.encrypt (key a.keys) (aliceAD a) m
  return (a, (ae.decrypt (key b.keys) (bobAD b) body).map fun m' => (b, m'))

guard_axioms Protocols.Models.PQXDHGen.firstMessage = noAxioms

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.honestFirstMessageRun {t : Types} {Msg κ C : Type} (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (c : Inputs t) (m : Msg) :
    ProbComp (Option (AView t × Option (BView t × Msg))) :=
  honestRun o c >>= fun
    | none => pure none
    | some (a, b) => some <$> firstMessage ae key m a b

guard_axioms Protocols.Models.PQXDHGen.honestFirstMessageRun = standardAxioms

open Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.firstMessageDelivered {t : Types} {Msg : Type} (m : Msg) :
    Option (AView t × Option (BView t × Msg)) → Prop
  | some (a, some (b, m')) => m' = m ∧ a.keys = b.keys ∧ b.keys.index = 0
  | _ => False

guard_axioms Protocols.Models.PQXDHGen.firstMessageDelivered = propextOnly

/-! ## The statement -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open scoped ENNReal in
recall Protocols.Models.PQXDHGen.pqxdh_correct
    {t : Types} {Msg κ C : Type} [DecidableEq Msg] [SampleableType κ] (o : Ops t) (c : Inputs t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (hAead : AEAD.PerfectlyCorrect ae) (key : Keys t → κ) (m : Msg)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestFirstMessageRun o ae key c m}[firstMessageDelivered m x]

guard_axioms Protocols.Models.PQXDHGen.pqxdh_correct = standardAxioms

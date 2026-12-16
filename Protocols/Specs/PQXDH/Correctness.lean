/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness
import Protocols.Specs.AxiomSets

/-!
# Spec summary: correctness of the first message of PQXDH on the extracted callers' steps

This file freezes `Protocols.PQXDH.pqxdh_correct_extracted` of
`Protocols/PQXDH/Correctness.lean`, together with these definitions:

- the delivery run `callerFirstMessageRun` and its event `callerFirstMessageExp`, in
  `Protocols/PQXDH/Correctness/Refinement.lean`,
- `JointKeys.ofHandshakeKeys` and `syntheticAeadRoles`, in `Protocols/PQXDH/Defs.lean`, which the
  run and the event use for the keys.

`Protocols/Specs/PQXDH.lean` freezes the other statements of the Full realization. Its section
"Prekey records in Bob's stores" recalls the honest run `callerRun`, the run `callerRunWith` that
`callerRun` instantiates, `bobSteps` and `honestBobStores`.

## The claim

The run `callerRun P EntryPoints.extracted c tsS tsK`, defined in
`Protocols/PQXDH/Correctness/CallerSteps.lean`, is one honest run of the two callers. The run has
these steps:

1. Bob signs his signed prekey. He also draws his Kyber key pair from `P.pqKeygen` and signs it.
   Each signature uses the extracted signing on a generator state drawn from `P.coins`. Bob then
   publishes his bundle.
2. Alice draws her generator state from `P.coins`. She runs `aliceSteps` with the trust answer
   `true`, her identity key pair and no stored session.
3. Bob builds his signed and Kyber prekey records with the extracted constructors. If he has a
   one-time prekey, he also builds its record.
4. Bob runs `bobSteps` on Alice's message. `bobSteps` also takes the trust answer `true`, the
   fresh session record and the stores `honestBobStores` that hold the records.

The callers of production are `async` and are not extracted. `aliceSteps` and `bobSteps` run the
synchronous steps of these callers in the order of the callers, up to the extracted entry points
`pqxdh_initiate` and `pqxdh_accept` of `EntryPoints.extracted`. These two functions are Lean
definitions. They call the extracted synchronous operations and the entry points in sequence, and
they take the answers of the stores as inputs.

`callerFirstMessageRun` then sends the first message. Alice encrypts the plaintext `m` with
`P.aead` under the key `(syntheticAeadRoles (JointKeys.ofHandshakeKeys _)).alice`, the chain key
of her joint key record. Her associated data is her identity key, Bob's identity key and Bob's
Kyber prekey, from her parameter record. Bob decrypts the ciphertext with `P.aead` under the same
key of his own joint key record. His associated data is the matching triple from his parameter
record.

`P.aead` and `syntheticAeadRoles` are a synthetic wrapper, not extracted code. Production has no
such ciphertext. Production encrypts Alice's first message under keys that the Double Ratchet and
SPQR derive later. The draws `P.pqKeygen` and `P.coins` are modelling choices as well. The run
around the steps is hand-written. It sets the trust answers to `true`, gives Alice no stored
session and gives Bob his honest stores.

The success event is that `callerFirstMessageExp` returns `true`. This means that:

- Bob decrypted `m`,
- the two `JointKeys` records are equal,
- `chainIndex = 0#u32`.

`pqxdh_correct_extracted` says that
`rustRuntime.evalDist (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true}` is at
least `1 - δ`.

A rejection or a fault never counts as success. Each of these makes the event `false`:

- a signature or a step that returns an error,
- a caller's run that returns `none`,
- a decryption that returns `none`.

`rustRuntime` reads a panic or the divergence of extracted code as missing probability mass
(`Protocols/Realization/RustOracleComp.lean`). So a fault adds nothing to the probability of
`true`.

## The parameters and hypotheses

`Protocols/CONTRACTS.md` reviews the contracts. The bullet of each contract reviewed there gives its
section number in that file. The proof derives `AgreementDerived` (`agreementDerived_of_contracts`),
`DerivedCanonical` (`derivedCanonical_of_contracts`) and `GenerateTotal`
(`generateTotal_of_contracts`) from the four contracts `hClamp`, `hX`, `hXA` and `hT`. The binders
of `pqxdh_correct_extracted` are, in order:

- `{Rand Msg C IdC IdK : Type}`, `[DecidableEq Msg]`: the generator states, and the plaintexts,
  ciphertexts and prekey identifiers of the parameters.
- `P : Params Rand Msg C IdC IdK`: what the realization takes from outside the extracted code
  (`Params`, `Protocols/PQXDH/Params.lean`). The fields of `P` that this run uses are the generator
  instances, the draws `P.coins` and `P.pqKeygen`, and the synthetic AEAD `P.aead`.
- `c : CallerInputs`: the fixed key pairs, addresses, IDs, version and message fields of the run
  (`CallerInputs`, `Protocols/PQXDH/Correctness/CallerSteps.lean`).
- `tsS tsK : timestamp.Timestamp`: the timestamps of Bob's signed and Kyber prekey records.
- `m : Msg`: the plaintext of the first message.
- `hClamp : ClampIntegerContract`: curve25519-dalek's `clamp_integer` returns the bytes of
  RFC 7748's `decodeScalar25519` (`ClampIntegerContract`, `Protocols/PQXDH/Contracts.lean`;
  section 10, "`ClampIntegerContract`").
- `hX : X25519SecretContract`: x25519-dalek's `StaticSecret` keeps its bytes `x`, and the public
  key derived from it has the bytes `X25519(x, 9)` (`X25519SecretContract`; section 11,
  "`X25519SecretContract`").
- `hXA : X25519AgreementContract`: x25519-dalek's `PublicKey` keeps its bytes `b`, and agreement of
  a secret with bytes `x` and that key returns the bytes `X25519(x, b)`
  (`X25519AgreementContract`, `Protocols/PQXDH/Contracts.lean`; section 16,
  "`X25519AgreementContract`").
- `hT : EdwardsTorsionContract`: curve25519-dalek's `MontgomeryPoint::to_edwards` computes
  `montgomeryToEdwards` (`Protocols/PQXDH/EdwardsMap.lean`), and `EdwardsPoint::is_torsion_free`
  tells whether `L` times the point is the identity (`EdwardsTorsionContract`,
  `Protocols/PQXDH/Contracts.lean`; section 17, "`EdwardsTorsionContract`").
- `hST : SignTotal`: for any generator whose two views, as `rand_core::CryptoRng` and as
  `rand::Rng`, satisfy `RngTotal` on a common domain, signing any message with any private key
  from a state in that domain returns a 64-byte signature and a state in that domain (`SignTotal`,
  `Protocols/PQXDH/Contracts.lean`; section 7).
- `hSV : SignVerify`: a signature by a private key verifies under the public key derived from that
  private key (`SignVerify`, `Protocols/PQXDH/Contracts.lean`; section 7).
- `H : crypto.HmacSha256`: an assumed HMAC-SHA256 interface
  (`libsignal_protocol.crypto.HmacSha256`, `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`).
  `H` can be any value of this type.
- `hH : crypto.HkdfSha256Contract H`: a contract on the patched helper `crypto::hkdf_sha256`
  (`libsignal_protocol.crypto.HkdfSha256Contract`,
  `rust/Libsignal/Proofs/Protocol/Crypto/HkdfSha256.lean`; section 1,
  "`HkdfSha256RfcContract` and `HkdfSha256Contract`"). For no salt, for input key material `ikm`
  and info `info` in the domain `HkdfSha256Domain`, and for a 96-byte output buffer, the helper
  returns `Ok ()` and an updated buffer of the same length. That buffer holds
  `hkdfSha256Okm96 H none ikm.val info.val`.
- `hPkFrom`, `hSkFrom`, `hCtFrom`, `hCtRef`, `hEnc`, `hDec`: the six contracts on `libcrux-ml-kem`
  0.0.10 (`LibcruxPublicKeyTryFrom`, `LibcruxPrivateKeyTryFrom`, `LibcruxCiphertextTryFrom`,
  `LibcruxCiphertextAsRef`, `LibcruxKyberEncapsTotal` and `LibcruxKyberDecapsTotal`,
  `Protocols/PQXDH/Contracts.lean`; section 13). The three `try_from` conversions return a value
  exactly on inputs of the right length, `as_ref` returns 1568 bytes, and the two backend calls
  return. The proof derives `KyberEncapsBackend` and `KyberDecaps` (section 4, "Kyber1024 backend")
  from them with `kyberEncapsBackend_of_libcrux` and `kyberDecaps_of_libcrux`
  (`Protocols/PQXDH/Correctness/KyberWrappers.lean`).
- `hUuid : UuidTryParseTotal`: `Uuid::try_parse` of `uuid` 1.23.4 returns on every string
  (`UuidTryParseTotal`, `Protocols/PQXDH/Contracts.lean`; section 14, "`UuidTryParseTotal` and
  `AddressFitsInMemory`").
- `hPQ`: every Kyber key pair that `P.pqKeygen` draws has the Kyber1024 shape (`PQKeyPairShape`,
  `Protocols/PQXDH/Defs.lean`).
- `Dom : Rand → Prop`: a set of generator states.
- `hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom`: for the generator as `rand_core::CryptoRng`,
  `next_u32`, `next_u64` and `fill_bytes` succeed from every state in `Dom` and return a state in
  `Dom`. The buffer that `fill_bytes` returns has the length of its input buffer (`RngTotal`,
  `Protocols/PQXDH/Contracts.lean`; section 3, "`RngTotal`").
- `hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom`: the same contract for the generator
  as `rand::Rng` (`RngTotal`, `Protocols/PQXDH/Contracts.lean`; section 3).
- `hCoins`: every state that `P.coins` draws is in `Dom` (`Params.coins`,
  `Protocols/PQXDH/Params.lean`).
- `hikA : ECKeyPairValid c.ikA`: Alice's identity key pair is valid. That is, its public half is
  the key that the extracted `PrivateKey::public_key` derives (`ECKeyPairValid`,
  `Protocols/PQXDH/Defs.lean`).
- `hikB : ECKeyPairValid c.ikB`: Bob's identity key pair is valid (`ECKeyPairValid`,
  `Protocols/PQXDH/Defs.lean`).
- `hspkB : ECKeyPairValid c.spkB`: Bob's signed prekey pair is valid (`ECKeyPairValid`,
  `Protocols/PQXDH/Defs.lean`).
- `hopkB`: Bob's one-time prekey pair, if he has one, is valid (`ECKeyPairValid`,
  `Protocols/PQXDH/Defs.lean`).
- `hspkC : ECKeyPairClamped c.spkB`: the private half of Bob's signed prekey pair is clamped
  (`ECKeyPairClamped`, `rust/Libsignal/Proofs/Protocol/State/PreKeyRecords.lean`).
- `hopkC`: the private half of Bob's one-time prekey pair, if he has one, is clamped
  (`ECKeyPairClamped`, `rust/Libsignal/Proofs/Protocol/State/PreKeyRecords.lean`).
- `hv`: the version of Alice's message is not the pre-Kyber version
  (`protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`,
  `rust/Libsignal/Translated/Protocol/Funs.lean`).
- `hAddrA : AddressFitsInMemory c.addrA`, `hAddrB : AddressFitsInMemory c.addrB`: the name of
  each address has at most `Usize.max` UTF-8 bytes (`AddressFitsInMemory`,
  `Protocols/PQXDH/Defs.lean`; section 14). With `hUuid`, `isSameAccount_returns`
  (`Protocols/PQXDH/Correctness/AccountCheck.lean`) shows that the extracted account check
  `identity_key.IdentityKey.is_same_account` returns on the two calls of the run.
- `hAead : AEAD.PerfectlyCorrect P.aead`: for every plaintext and associated data, the experiment
  `AEAD.CorrectExp` returns `true` with probability `1` (`AEAD.PerfectlyCorrect`,
  `Protocols/ToVCVio/CryptoFoundations/AEAD.lean`). The experiment draws a key uniformly, encrypts
  the plaintext and decrypts the ciphertext.
- `δ : ℝ≥0∞`: the bound on the correctness error of the extracted Kyber operations.
- `hδ : KyberDeltaCorrectAfterGenerate P δ`: `δ` bounds the correctness error of
  `kyberKemAfterGenerate P` under `rustRuntime` (`KyberDeltaCorrectAfterGenerate`,
  `Protocols/PQXDH/Kem.lean`; section 6, "`KyberDeltaCorrect` and
  `KyberDeltaCorrectAfterGenerate`"). In this KEM, encapsulation runs on the generator state that
  Core's `KeyPair::generate` returns. Faults count as failures. No proof yet relates a published
  failure bound of Kyber-1024 to this hypothesis.

## The checks

`recall` checks that its type is definitionally equal to the type of the declared constant. When
the `recall` gives a body, `recall` also checks that the body is definitionally equal to the
declared body. `guard_axioms c = S` fails unless the names of the axioms that `c` depends on are
exactly the names in the set `S` of `Protocols/Specs/AxiomSets.lean`. So the build fails if a
recalled type or a given body stops being definitionally equal to its source, or if the set of
axiom names changes. A change that keeps both properties passes these checks.

The closure of `pqxdh_correct_extracted` is `recordCallerStepsAxioms`. This set holds the standard
axioms and every opaque declaration of the extraction that the theorem depends on, directly or
through other declarations. These include methods of the extracted dictionaries of the prekey
records that no step calls. The set holds no `sorryAx`.
-/

open Protocols.PQXDH Protocols.Realization
open Protocols.AxiomSets
open OracleSpec OracleComp
open Aeneas Aeneas.Std Result
open libsignal_protocol
open libsignal_protocol.state
open scoped ENNReal

/-! ## The keys of the first message

This section recalls two definitions, each with its body:

- `JointKeys.ofHandshakeKeys`, the joint key record that both parties take from their handshake
  keys.
- `syntheticAeadRoles`, the keys of the synthetic AEAD wrapper. -/

recall Protocols.PQXDH.JointKeys.ofHandshakeKeys (hk : HandshakeKeys) : JointKeys where
  root := rootKeyBytes hk
  chain := chainKeyBytes hk
  chainIndex := hk.chain_key.index
  pqr := pqrKeyBytes hk

guard_axioms Protocols.PQXDH.JointKeys.ofHandshakeKeys = standardAxioms

recall Protocols.PQXDH.syntheticAeadRoles (j : JointKeys) : AeadRoleKeys where
  alice := j.chain
  bob := j.pqr

guard_axioms Protocols.PQXDH.syntheticAeadRoles = standardAxioms

/-! ## The delivery run and its event

This section recalls two definitions, each with its body:

- `callerFirstMessageRun`, the honest run `callerRun` followed by the first message.
- `callerFirstMessageExp`, the delivery event. -/

recall Protocols.PQXDH.callerFirstMessageRun {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (m : Msg) :
    RustOracleComp unifSpec (Option (AliceView Rand × Option (BobView × Msg))) := do
  let some (a, b) ← callerRun P E c tsS tsK | return none
  let adA : ECPub × ECPub × PQPub :=
    (a.params.our_identity_key_pair.identity_key.public_key,
     a.params.their_identity_key.public_key, a.params.their_kyber_pre_key)
  let adB : ECPub × ECPub × PQPub :=
    (b.params.their_identity_key.public_key,
     b.params.our_identity_key_pair.identity_key.public_key,
     b.params.our_kyber_pre_key_pair.public_key)
  let body ← (liftM (P.aead.encrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice adA m) :
    RustOracleComp unifSpec C)
  let recovered := P.aead.decrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice adB body
  return some (a, recovered.map fun m' => (b, m'))

guard_axioms Protocols.PQXDH.callerFirstMessageRun = recordCallerRunAxioms

recall Protocols.PQXDH.callerFirstMessageExp {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (m : Msg) : RustOracleComp unifSpec Bool := do
  let out ← callerFirstMessageRun P E c tsS tsK m
  return match out with
    | some (a, some (b, m')) =>
      decide (m' = m ∧
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
        (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
    | _ => false

guard_axioms Protocols.PQXDH.callerFirstMessageExp = recordCallerRunAxioms

/-! ## The statement -/

recall Protocols.PQXDH.pqxdh_correct_extracted
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hClamp : ClampIntegerContract) (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) (hT : EdwardsTorsionContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true}

guard_axioms Protocols.PQXDH.pqxdh_correct_extracted = recordCallerStepsAxioms

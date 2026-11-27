/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerSteps

/-!
# The session set-up that follows the handshake

After the two entry points return keys, `start_initiator_session` and `start_responder_session` set
up the Double Ratchet: `ratchet::initialize_initiator_session` on Alice's side and
`ratchet::initialize_recipient_session` on Bob's. This file states what the two start steps are on
the values of an observed run of the callers, and that both return a session in the honest run.

`callerSteps_setup_eq` is stated on the views of the honest run of
`Protocols/PQXDH/CallerSteps.lean`. Given Alice's view `a`, the fresh record and Bob's view `b`
that the steps returned, each start
step on the values of the run is the Double Ratchet set-up applied to the keys that the entry point
returned. `callerSteps_setup_eq_all` states the same equation for every input of the two steps,
with two independently quantified conjuncts. The first applies when Alice's step alone returns
keys, and the second when Bob's step alone returns keys. The existential values are the lookups of
the input: Alice's identity key pair is the one that her store answered, and Bob's keys are the
ones that his stores returned under the IDs of the message.

`InitialStateContract` is an assumption on the extracted `spqr::initial_state`, which has no body
in the extraction and which both set-up calls reach. It says that for every parameter record of
version `V1` whose authentication key has at most `Usize.max - 32` bytes, the function returns, and
its result is an `Ok`. It is a hypothesis of `sessionSetup_completion`, and no constant of the
library states it.
Both set-up calls pass the version `V1` and a 32-byte authentication key.

`createChain_returns` says that `RootKey::create_chain` returns on two valid key pairs, under the
agreement contract and the RFC 5869 contract for the MAC interface `H`. `sessionSetupExp` is the
honest run of the callers followed by the two start steps on the values of the run: Alice's step
on her actual view, and Bob's step on the message of her run. It returns whether both start steps
returned a session. It draws no further initial state from `P.coins`. Alice's second key
generation is the draw of the ratchet inside `initialize_initiator_session`, on the generator state
that her entry point returned. `sessionSetup_completion` says that, under the contracts of the
extracted code, honest inputs and `InitialStateContract`, the experiment returns `true` with
probability `1`. The experiment ends before the `async` stores and Alice's later ID setters. The
proofs of the four theorems are deferred.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- **The start steps on the values of the honest run.** Suppose that Alice's step returned the
view `a`, that `new_fresh` returned the record `fresh`, and that Bob's step on the message of her
run and on `fresh` returned the view `b`. Then the extracted `start_initiator_session` on the
values of her run is `ratchet::initialize_initiator_session` on the record and the agreement of her
entry point, and the extracted `start_responder_session` on the message is
`ratchet::initialize_recipient_session` on the record and the keys of Bob's entry point. Proof
deferred. -/
theorem callerSteps_setup_eq (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
    (ha : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R = .ok (some a))
    (hf : state.session.SessionRecord.new_fresh = .ok fresh)
    (hb : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
      fresh = .ok (some b)) :
    session_core.start_initiator_session rng crng c.addrA c.addrB (identityKeyOf c.ikB)
        (identityKeyPairOf c.ikA) a.ekA c.spkB.public_key pqpkB.public_key
        (honestBundle c pqpkB σ₁ σ₂) a.r₁ =
      ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
        a.agreement.keys.chain_key a.agreement.keys.pqr_key a.agreement.kyber_ciphertext a.r' ∧
    session_core.start_responder_session
        (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
        c.addrA c.addrB (identityKeyPairOf c.ikB) c.spkB c.opkB pqpkB a.agreement.kyber_ciphertext =
      ratchet.initialize_recipient_session b.params c.spkB b.keys.root_key b.keys.chain_key
        b.keys.pqr_key := by
  sorry

/-- **The start steps on the values of any run.** For every input, if Alice's step returned the
view `a` with the generator state `s`, then her identity-store answer is a key pair `ik`, and the
extracted `start_initiator_session` on the values of her step is
`ratchet::initialize_initiator_session` on the record and the agreement of her entry point. If
Bob's step returned the view `b` with the
record `rec'`, then his stores returned the key pairs under the IDs of the message, the message has
a Kyber payload, and the extracted `start_responder_session` on these values is
`ratchet::initialize_recipient_session` on the record and the keys of his entry point. The two
conjuncts are independent: each applies when its party alone returns keys. Proof deferred. -/
theorem callerSteps_setup_eq_all :
    (∀ (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
      (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
      (B : state.bundle.PreKeyBundle) (R : Rand) (a : AliceView Rand) (s : Rand),
      aliceStep EntryPoints.extracted rng crng addrA addrB trusted ikpA stored B R =
        .ok (.ok a, s) →
      ∃ ik, ikpA = .Ok ik ∧
        session_core.start_initiator_session rng crng addrA addrB B.identity_key ik a.ekA
            B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key B a.r₁ =
          ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
            a.agreement.keys.chain_key a.agreement.keys.pqr_key
            a.agreement.kyber_ciphertext a.r') ∧
    (∀ (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (S : BobStores) (m : protocol.PreKeySignalMessage)
      (record : state.session.SessionRecord) (b : BobView) (rec' : state.session.SessionRecord),
      bobStep (EntryPoints.extracted : EntryPoints Rand) addrA addrB trusted S m record =
        .ok (.ok (some b), rec') →
      ∃ ik sp op kp payload,
        S.identityKeyPair = .Ok ik ∧ S.signedPreKey m.signed_pre_key_id = .Ok sp ∧
        m.kyber_payload = some payload ∧ S.kyberPreKey payload.pre_key_id = .Ok kp ∧
        m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok op ∧
        session_core.start_responder_session m addrA addrB ik sp op kp payload.ciphertext =
          ratchet.initialize_recipient_session b.params sp b.keys.root_key b.keys.chain_key
            b.keys.pqr_key) := by
  sorry

/-- The honest run of the callers followed by the two start steps on the values of the run. The
start of the initiator runs on Alice's actual base key pair and generator state, and the start of
the responder runs on the message of her run and Bob's own keys. The result is `true` if both
returned a session, and `false` if the run returned nothing or a start returned an error. -/
def sessionSetupExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) : RustOracleComp unifSpec Bool := do
  let out ← callerRunWith P E c fun B pq a _ => do
    let (va, _) ← liftResult (session_core.start_initiator_session P.rngInst P.cryptoRngInst
      c.addrA c.addrB (identityKeyOf c.ikB) (identityKeyPairOf c.ikA)
      a.ekA c.spkB.public_key pq.public_key B a.r₁)
    let .Ok _ := va | return (none : Option Unit)
    let vb ← liftResult (session_core.start_responder_session
      (honestMessage c B a.ekA a.agreement.kyber_ciphertext) c.addrA c.addrB
      (identityKeyPairOf c.ikB) c.spkB c.opkB pq a.agreement.kyber_ciphertext)
    let .Ok _ := vb | return none
    return some ()
  return out.isSome

/-- **Assumption on `spqr::initial_state`.** For every parameter record of version `V1` whose
authentication key has at most `Usize.max - 32` bytes, the extracted function returns, and its
result is an `Ok` holding a byte vector. A returned error of the function does not satisfy it. -/
def InitialStateContract : Prop :=
  ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
    ∃ v : alloc.vec.Vec U8, spqr.initial_state p = .ok (.Ok v)

/-- **`RootKey::create_chain` returns on valid key pairs.** Under the agreement contract and the
RFC 5869 contract for the MAC interface `H`, `create_chain` on a root key, the public key of one
valid key pair and the private key of another returns a root key and a chain key. Proof
deferred. -/
theorem createChain_returns (hA : AgreementDerived) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (root : ratchet.keys.RootKey) (x y : ECKeyPair)
    (hx : ECKeyPairValid x) (hy : ECKeyPairValid y) :
    ∃ rk ck, ratchet.keys.RootKey.create_chain root y.public_key x.private_key =
      .ok (.Ok (rk, ck)) := by
  sorry

/-- **Completion of the session set-up.** Under the contracts of the extracted code, with the RFC
5869 contract in place of the 96-byte HKDF contract, valid curve25519 key pairs in `c`,
Kyber1024-shaped pairs from `P.pqKeygen`, a message version other than the pre-Kyber one, an
account check that returns on the two calls of the run, and the assumption `InitialStateContract`,
`sessionSetupExp` returns `true` with probability `1`. Proof deferred. -/
theorem sessionSetup_completion (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c) {true} = 1 := by
  sorry

end

end Protocols.PQXDH

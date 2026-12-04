/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.Kem.Key
import Libsignal.Proofs.Protocol.Pqxdh.PqxdhAccept
import Libsignal.Proofs.Protocol.Pqxdh.PqxdhInitiate
import Libsignal.Proofs.Protocol.SessionCore.ChooseInitiatorKeys
import Libsignal.Proofs.Protocol.SessionCore.RejectPreKyberVersion
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberCiphertext
import Libsignal.Proofs.Protocol.SessionCore.RequiredKyberPreKeyId
import Libsignal.Proofs.Protocol.SessionCore.ReuseMatchingSession
import Libsignal.Proofs.Protocol.SessionCore.StartInitiatorSession
import Libsignal.Proofs.Protocol.SessionCore.StartResponderSession
import Libsignal.Proofs.Protocol.SessionCore.VerifyBundleSignatures
import Protocols.PQXDH.Correctness

/-!
# The synchronous steps of the callers of the PQXDH handshake

Alice runs the handshake through `process_prekey_bundle`, and Bob through `process_prekey` and
`process_prekey_impl`. These callers are `async` and call the application's stores, so the
extraction leaves them out. Their synchronous steps are the functions of `session_core`, which
the extraction contains. This file runs those steps in the order of the callers, with the answers
of the stores given as data, up to the two calls of the entry points `pqxdh_initiate` and
`pqxdh_accept`.

The answer of a store is a value or the error that the store returned (`Answer`): a trust answer,
an identity key pair, Alice's stored session record (if any), and the key pairs of Bob's stores
under an ID. `aliceStep` runs Alice's steps on arbitrary answers. It reads the bundle's identity
key, checks the trust answer with `require_trusted_identity` and the bundle's two signatures with
`verify_bundle_signatures`, reads the answer of her session store (or the fresh record), draws her
base key pair with `choose_initiator_keys` (which calls Core's `KeyPair::generate`), and runs the
extracted calls of `start_initiator_session` that come before its entry point: the clone of the
Kyber prekey, the account check `IdentityKey::is_same_account`, the constructor of the parameter
record and the setter of the one-time prekey. It then calls the initiator's entry point on the
generator state that `choose_initiator_keys` returned. `bobStep` runs Bob's steps: the trust
answer with `require_trusted_identity`, `reuse_matching_session` on his session record,
`reject_pre_kyber_version`, the lookup of his signed prekey, the Kyber prekey ID
`required_kyber_pre_key_id`, the lookup of his Kyber prekey under that ID,
`required_kyber_ciphertext`, the lookup of his one-time prekey when the message names one, his
identity key pair, and the extracted calls of `start_responder_session` that come before its entry
point.

Both steps return the exact outcome of the code: the error that a step or a store returned, or the
view of the handshake. They return it with the state that the calls left. For Alice this is her
generator state, which `choose_initiator_keys` and the entry point return even when they return an
error. For Bob this is his session record, which `reuse_matching_session` returns even when a
later step returns an error. The outer computation is Aeneas's `Result`, so a panic or
non-termination of an extracted step is a panic or non-termination of the run. `aliceSteps` and
`bobSteps` forget the error and the state: an error of any step or of the entry point, a store that
returned an error, and a re-used existing session each give `none`. Both runs take the entry points
as a parameter (`EntryPoints`), so that the fault fixtures can replace them. The two equations
`start_initiator_session_eq` and `start_responder_session_eq`, which this file imports, write the
two extracted start steps as the account check, the entry point on the parameter record and the
Double Ratchet set-up on its result.

`callerRunWith` is one honest run of both callers, followed by a continuation on what the run
produced, and `callerRun` is the run that returns the two views. Bob signs his signed prekey and
his Kyber prekey with his identity key on their extracted serializations, through the extracted
`calculate_signature` on states from `P.coins`, and publishes `honestBundle`. His Kyber key pair
comes from `P.pqKeygen`. Alice draws her generator state from `P.coins` and runs `aliceSteps` on
the bundle, with the trust answer `true`. Bob's message is `honestMessage`: Alice's identity key,
the base key and the ciphertext that her run returned, and the bundle's prekey IDs. Bob runs
`bobSteps` on it, with the trust answer `true`, the stores `honestBobStores` (which return the key
pairs behind the bundle under the bundle's IDs, and an error under another ID) and the fresh
session record. The curve25519 key pairs, the addresses and the IDs are fixed inputs
(`CallerInputs`), with or without a one-time prekey.

`callerSteps_joint_ok` is the statement about one run: on honest inputs and a generator state in
the domain, every step before each entry point returns, both entry points return keys, Bob's chain
index is `0`, and the two joint key records are equal when decapsulation returns the encapsulated
secret. The statements over the honest draws, that both callers return keys in `callerRun` with
probability `1` and the agreement of the joint key records with probability at least `1 - δ`, are in
`Protocols/PQXDH/CallerRefinement.lean`, and the equations of the two start steps on the values of a
run are in `Protocols/PQXDH/SessionSetup.lean`. The statements stop at the joint key records, before
the Double Ratchet set-up.

The statements take the contracts that `wrapperAgreement_uakeRecipient` takes, without the
synthetic AEAD, and one more hypothesis: that the account check returns on the two calls of the
run. When the two identity keys differ, the check returns `false` by code that has a Lean body.
When they are equal, as for two devices of one account, it parses the two addresses through
`String::deref`, which is outside libsignal and has no body. No statement assumes that the two
identity keys differ.

**Source**: rust/protocol/src/session_core.rs, lines 26:0-36:1 (`require_trusted_identity`),
39:0-57:1 (`verify_bundle_signatures`), 62:0-77:1 (`choose_initiator_keys`), 82:0-111:1
(`start_initiator_session`), 134:0-163:1 (`reuse_matching_session`), 166:0-179:1
(`reject_pre_kyber_version`), 182:0-191:1 (`required_kyber_pre_key_id`), 194:0-205:1
(`required_kyber_ciphertext`) and 210:0-237:1 (`start_responder_session`), and the callers
`process_prekey_bundle`, `process_prekey` and `process_prekey_impl` in
rust/protocol/src/session.rs, of the work copy that Aeneas reads.

## Limits

- The order of the steps and of the store calls between them is read from the callers in
  rust/protocol/src/session.rs. No statement proves it, because the extraction does not contain
  the callers.
- The trust decision is the application's policy. The honest run takes the store's answer `true`
  for both trust checks. The stores are modelled as lookups that return key pairs or an error.
  Their record formats, the decoding of stored records, and what a store does after the handshake
  (consuming a one-time prekey, the replay check of a last-resort Kyber prekey) are outside the
  statements.
- Every store call in the callers can return an error, which stops the caller before its next step.
  The steps represent each store call before the entry points by its answer, and return the error
  of the first call that failed. The scheduling of the `async` calls, a store or log callback that
  panics or does not return, and the logging of the callers are outside the statements.
- Alice's message is built from her session after the handshake, by code that the extraction does
  not contain. Bob's message is built here from Alice's results. No statement proves that the
  message that reaches Bob carries these fields.
- Bob's session record, which his caller loads before `process_prekey` and which
  `reuse_matching_session` reads, is the fresh record in the honest run, and Alice's session store
  holds no record for Bob: the honest statements cover first contact only.
- The statements of this file stop at the two calls of the entry points. They do not say that
  `start_initiator_session` or `start_responder_session` returns a session: the Double Ratchet
  set-up after the handshake calls `spqr::initial_state`, which has no body.
  `Protocols/PQXDH/SessionSetup.lean` states that both calls return, with an assumption on
  `spqr::initial_state`. Alice's prekey-ID setters, which run on the session that the set-up
  returns, are outside the statements.
- The steps do not depend on the kind of Bob's Kyber prekey, so the statements cover the one-time
  and the last-resort kind alike. The Kyber key pair is drawn afresh for each run, so the bound is
  an average over `P.pqKeygen`: it gives no bound for one fixed Kyber key pair, such as a
  last-resort key used for many sessions.
- The curve25519 key pairs are fixed inputs, and their validity is a hypothesis. Nothing relates
  them to production's key generation. Alice's base key pair is the one that Core's `generate`
  returns on her generator state, and the state that `generate` returns is the state on which her
  entry point runs, as in the callers.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-- The fixed inputs of one honest run of the two callers: the curve25519 key pairs of Alice's and
Bob's identities, Bob's signed prekey pair and his optional one-time prekey pair, the two
addresses, the registration IDs and Bob's device ID, the IDs of Bob's three prekeys, the version of
Alice's message, and the parts of her message that the steps do not read. -/
structure CallerInputs where
  /-- Alice's identity key pair, as a curve25519 key pair. -/
  ikA : ECKeyPair
  /-- Bob's identity key pair, as a curve25519 key pair. -/
  ikB : ECKeyPair
  /-- Bob's signed prekey pair. -/
  spkB : ECKeyPair
  /-- Bob's one-time prekey pair, if he publishes one. -/
  opkB : Option ECKeyPair
  /-- Alice's address. -/
  addrA : libsignal_core.address.ProtocolAddress
  /-- Bob's address. -/
  addrB : libsignal_core.address.ProtocolAddress
  /-- Alice's registration ID, carried by her message. -/
  registrationIdA : U32
  /-- Bob's registration ID, carried by his bundle. -/
  registrationIdB : U32
  /-- Bob's device ID, carried by his bundle. -/
  deviceIdB : libsignal_core.address.DeviceId
  /-- The ID of Bob's signed prekey. -/
  signedPreKeyId : state.signed_prekey.SignedPreKeyId
  /-- The ID of Bob's Kyber prekey. -/
  kyberPreKeyId : state.kyber_prekey.KyberPreKeyId
  /-- The ID of Bob's one-time prekey, used only when he publishes one. -/
  preKeyId : state.prekey.PreKeyId
  /-- The version of Alice's message. -/
  messageVersion : U8
  /-- The Double Ratchet message inside Alice's message, which the steps do not read. -/
  signalMessage : protocol.SignalMessage
  /-- The serialized form of Alice's message, which the steps do not read. -/
  serialized : Slice U8

/-- Bob's bundle: his identity key, his signed prekey with its ID and the signature `σ₁`, his Kyber
prekey `pqpkB` with its ID and the signature `σ₂`, and his one-time prekey with its ID when he has
one. The ID and the public key of the one-time prekey are both absent or both present. -/
def honestBundle (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) :
    state.bundle.PreKeyBundle where
  registration_id := c.registrationIdB
  device_id := c.deviceIdB
  pre_key_id := c.opkB.map fun _ => c.preKeyId
  pre_key_public := c.opkB.map (·.public_key)
  ec_signed_pre_key :=
    { id := c.signedPreKeyId, public_key := c.spkB.public_key, signature := { slice := σ₁ } }
  identity_key := identityKeyOf c.ikB
  kyber_pre_key :=
    { id := c.kyberPreKeyId, public_key := pqpkB.public_key, signature := { slice := σ₂ } }

/-- Alice's message to Bob: her identity key, the base key `ekA` and the Kyber ciphertext `ct` of
her run, and the IDs of the prekeys of the bundle `B` that she used. -/
def honestMessage (c : CallerInputs) (B : state.bundle.PreKeyBundle) (ekA : ECKeyPair)
    (ct : Slice U8) : protocol.PreKeySignalMessage where
  message_version := c.messageVersion
  registration_id := c.registrationIdA
  pre_key_id := B.pre_key_id
  signed_pre_key_id := B.ec_signed_pre_key.id
  kyber_payload := some { pre_key_id := B.kyber_pre_key.id, ciphertext := ct }
  base_key := ekA.public_key
  identity_key := identityKeyOf c.ikA
  message := c.signalMessage
  serialized := c.serialized

/-- The value or the error that a call of the caller returned, as the extraction types it: a
`core.result.Result` with the protocol error as its error. -/
abbrev Answer (α : Type) := core.result.Result α error.SignalProtocolError

/-- A returned `core.result.Result` as an `Except`. -/
def answerExcept {α ε : Type} : core.result.Result α ε → Except ε α
  | .Ok a => .ok a
  | .Err e => .error e

/-- The answers of Bob's stores: his identity key pair, and for each ID the signed prekey pair, the
Kyber prekey pair and the one-time prekey pair that the store returns under it, or the error that
the store returns. -/
structure BobStores where
  /-- The answer of Bob's identity store: his identity key pair or an error. -/
  identityKeyPair : Answer IdKeyPair
  /-- The signed prekey pair stored under an ID, or an error. -/
  signedPreKey : state.signed_prekey.SignedPreKeyId → Answer ECKeyPair
  /-- The Kyber prekey pair stored under an ID, of either kind, or an error. -/
  kyberPreKey : state.kyber_prekey.KyberPreKeyId → Answer PQKeyPair
  /-- The one-time prekey pair stored under an ID, or an error. -/
  preKey : state.prekey.PreKeyId → Answer ECKeyPair

/-- Bob's honest stores for the bundle `B`: his identity key pair, and under each of the three IDs
that `B` carries the key pair `c.spkB`, `pqpkB` or `c.opkB`. Under every other ID a store returns
the error for that kind of ID (`InvalidSignedPreKeyId`, `InvalidKyberPreKeyId` or
`InvalidPreKeyId`). When `B = honestBundle c pqpkB σ₁ σ₂`, as in `callerRun`, each of these is the
key pair behind the public key that `B` carries with the ID. -/
def honestBobStores (c : CallerInputs) (B : state.bundle.PreKeyBundle) (pqpkB : PQKeyPair) :
    BobStores where
  identityKeyPair := .Ok (identityKeyPairOf c.ikB)
  signedPreKey id :=
    if id = B.ec_signed_pre_key.id then .Ok c.spkB else .Err .InvalidSignedPreKeyId
  kyberPreKey id := if id = B.kyber_pre_key.id then .Ok pqpkB else .Err .InvalidKyberPreKeyId
  preKey id := match B.pre_key_id, c.opkB with
    | some i, some k => if i = id then .Ok k else .Err .InvalidPreKeyId
    | _, _ => .Err .InvalidPreKeyId

/-- What Alice's run returns when her entry point returned an agreement: her base key pair, the
generator state that `choose_initiator_keys` returned, the parameter record of the entry point,
the agreement, and the generator state that the entry point returned. -/
structure AliceView (Rand : Type) where
  /-- The base key pair that `choose_initiator_keys` returned. -/
  ekA : ECKeyPair
  /-- The generator state that `choose_initiator_keys` returned, on which the entry point ran. -/
  r₁ : Rand
  /-- The parameter record of the entry point, as the extracted constructor and setter built it. -/
  params : pqxdh.InitiatorParameters
  /-- The keys and the Kyber ciphertext that the entry point returned. -/
  agreement : InitiatorAgreement
  /-- The generator state that the entry point returned. -/
  r' : Rand

/-- What Bob's run returns when his entry point returned keys: the parameter record of the entry
point and the keys. -/
structure BobView where
  /-- The parameter record of the entry point, as the extracted constructor built it. -/
  params : pqxdh.RecipientParameters
  /-- The keys that the entry point returned. -/
  keys : HandshakeKeys

/-- The computations of a step that has a state: an extracted computation that returns the error of
a call as an `Except`, over a state that the calls update. -/
abbrev CallerM (σ : Type) := ExceptT error.SignalProtocolError (StateT σ Result)

/-- Run a call that returns an answer and a new state. The new state is installed before the answer
is inspected, so that a call that returned an error still updates the state, as the callers'
mutable generator and session record do. -/
def updateFromCall {σ α : Type} (f : σ → Result (Answer α × σ)) : CallerM σ α :=
  ExceptT.mk fun s => do
    let (v, s') ← f s
    pure (answerExcept v, s')

/-- The run of a bind whose first computation returns `a` in the state `s₁` is the run of the
continuation on `a` from `s₁`. -/
theorem CallerM.run_bind_ok {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (a : α) (hx : (ExceptT.run x) s = .ok (.ok a, s₁)) :
    (ExceptT.run (x >>= f)) s = (ExceptT.run (f a)) s₁ := by
  rw [ExceptT.run_bind]
  change StateT.run (ExceptT.run x >>= _) s = _
  rw [StateT.run_bind]
  have hx' : StateT.run (ExceptT.run x) s = .ok (.ok a, s₁) := hx
  rw [hx']
  simp [bind_tc_eq]
  rfl

/-- A lifted `Result` that is `.ok a` returns `a` and leaves the state. -/
theorem CallerM.run_liftM {σ α : Type} (x : Result α) (a : α) (hx : x = .ok a) (s : σ) :
    (ExceptT.run (liftM x : CallerM σ α)) s = .ok (.ok a, s) := by
  subst hx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk]
  change (StateT.map Except.ok (StateT.lift (Result.ok a))) s = _
  simp [StateT.map, StateT.lift, bind_tc_eq, pure_tc_eq]

/-- A lifted `Except.ok a` returns `a` and leaves the state. -/
theorem CallerM.run_liftExcept_ok {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run
        (liftExcept (Except.ok a : Except error.SignalProtocolError α) : CallerM σ α)) s =
      .ok (.ok a, s) := by
  rfl

/-- `updateFromCall f` returns `a` and installs the state `s'` when `f s` returns the answer `Ok a`
with the state `s'`. -/
theorem CallerM.run_updateFromCall {σ α : Type} (f : σ → Result (Answer α × σ)) (s s' : σ)
    (a : α) (h : f s = .ok (.Ok a, s')) :
    (ExceptT.run (updateFromCall f)) s = .ok (.ok a, s') := by
  simp [updateFromCall, h, answerExcept, pure_tc_eq]

/-- `get` returns the state and leaves it. -/
theorem CallerM.run_get {σ : Type} (s : σ) :
    (ExceptT.run (get : CallerM σ σ)) s = .ok (.ok s, s) := by
  simp only [get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift,
    ExceptT.lift, ExceptT.mk]
  change (StateT.map (Except.ok (ε := error.SignalProtocolError))
    (StateT.get : StateT σ Result σ)) s = _
  simp [StateT.map, StateT.get, bind_tc_eq, pure_tc_eq]

/-- `pure a` returns `a` and leaves the state. -/
theorem CallerM.run_pure {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run (pure a : CallerM σ α)) s = .ok (.ok a, s) := by
  rfl

/-- Alice's steps in `process_prekey_bundle`, up to and including the initiator's entry point
`E.initiate`, on the answers `trusted`, `ikpA` and `stored` of her stores. The inputs are the two
addresses, the trust answer of her identity store, the answer of that store for her identity key
pair, the answer `stored` of her session store (her stored session record with Bob, if any),
Bob's bundle `B` and her generator state `R`. The run reads the bundle's identity key, checks the
trust answer and the bundle's two signatures, takes the stored record or the fresh record
(`SessionRecord::new_fresh`) as the caller does, draws her base key pair and reads Bob's prekeys
(`choose_initiator_keys`), and then runs the steps of `start_initiator_session` up to its call of
the entry point: the clone of the Kyber prekey, the account check, the extracted constructor of
the parameter record and the setter of the one-time prekey. It calls `E.initiate` on that record
and on the state that `choose_initiator_keys` returned. The result is the view, or the error that
the first failing step or store returned, with the generator state that the last of the two
generator calls (`choose_initiator_keys` and `E.initiate`) returned, and `R` if none was reached.
A panic or non-termination of any step is one of the run. -/
def aliceStep (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) :
    Result (Except error.SignalProtocolError (AliceView Rand) × Rand) :=
  (show CallerM Rand (AliceView Rand) from do
    let v ← liftM (state.bundle.PreKeyBundle.impl.identity_key B)
    let tik ← liftExcept (answerExcept v)
    let tr ← liftExcept (answerExcept trusted)
    let v ← liftM (session_core.require_trusted_identity tr addrB)
    let _ ← liftExcept (answerExcept v)
    let v ← liftM (session_core.verify_bundle_signatures tik B)
    let _ ← liftExcept (answerExcept v)
    let prev ← liftExcept (answerExcept stored)
    let _record ← liftM (match prev with
      | none => state.session.SessionRecord.new_fresh
      | some x => pure x)
    let (ekA, spk, kpk, _) ← updateFromCall (session_core.choose_initiator_keys rng crng B)
    let r₁ ← get
    let ikp ← liftExcept (answerExcept ikpA)
    let k ← liftM (kem.Key.Insts.CoreCloneClone.clone
      kem.Public.Insts.Libsignal_protocolKemKeyKind kpk)
    let ik ← liftM (identity_key.IdentityKeyPair.impl.identity_key ikp)
    let b ← liftM (identity_key.IdentityKey.is_same_account ik addrA tik addrB)
    let p ← liftM (pqxdh.InitiatorParameters.new ikp ekA tik spk spk k b)
    let v ← liftM (state.bundle.PreKeyBundle.impl.pre_key_public B)
    let opk ← liftExcept (answerExcept v)
    let params ← liftM (match opk with
      | none => pure p
      | some key => pqxdh.InitiatorParameters.set_their_one_time_pre_key p key)
    let ag ← updateFromCall (E.initiate rng crng params)
    let r' ← get
    pure ⟨ekA, r₁, params, ag, r'⟩).run R

/-- Bob's steps in `process_prekey` and `process_prekey_impl`, up to and including the responder's
entry point `E.accept`, on the answers `trusted` and `S` of his stores. The inputs are the two
addresses, the trust answer of his identity store, his stores `S`, Alice's message `m` and his
session record. The run checks the trust answer, looks in the record for an existing session that
matches the message (`reuse_matching_session`), rejects the pre-Kyber version, looks up his signed
prekey under the message's ID, reads the Kyber prekey ID and looks up his Kyber prekey under it,
reads the ciphertext, and looks up his one-time prekey when the message names one. It then runs
the steps of `start_responder_session` up to its call of the entry point: the two accessors of the
message, the clone of the ciphertext, the account check and the extracted constructor of the
parameter record. It calls `E.accept` on that record. The result is `none` for a matching existing
session, or the view, or the error that the first failing step or store returned, with the session
record that `reuse_matching_session` returned, and the given record if that step was not reached.
A panic or non-termination of any step is one of the run. -/
def bobStep (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    Result (Except error.SignalProtocolError (Option BobView) × state.session.SessionRecord) :=
  (show CallerM state.session.SessionRecord (Option BobView) from do
    let tr ← liftExcept (answerExcept trusted)
    let v ← liftM (session_core.require_trusted_identity tr addrA)
    let _ ← liftExcept (answerExcept v)
    let reused ← updateFromCall (session_core.reuse_matching_session m)
    if reused then return none
    let v ← liftM (session_core.reject_pre_kyber_version m)
    let _ ← liftExcept (answerExcept v)
    let spk ← liftExcept (answerExcept (S.signedPreKey m.signed_pre_key_id))
    let v ← liftM (session_core.required_kyber_pre_key_id m)
    let kid ← liftExcept (answerExcept v)
    let kpk ← liftExcept (answerExcept (S.kyberPreKey kid))
    let v ← liftM (session_core.required_kyber_ciphertext m)
    let ct ← liftExcept (answerExcept v)
    let opk ← m.pre_key_id.mapM fun i => liftExcept (answerExcept (S.preKey i))
    let ikp ← liftExcept (answerExcept S.identityKeyPair)
    let ik ← liftM (protocol.PreKeySignalMessage.impl.identity_key m)
    let pk ← liftM (protocol.PreKeySignalMessage.impl.base_key m)
    let s ← liftM (BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8 core.clone.CloneGlobal ct)
    let ik1 ← liftM (identity_key.IdentityKeyPair.impl.identity_key ikp)
    let b ← liftM (identity_key.IdentityKey.is_same_account ik1 addrB ik addrA)
    let params ← liftM (pqxdh.RecipientParameters.new ikp spk opk kpk ik pk s b)
    let v ← liftM (E.accept params)
    let hk ← liftExcept (answerExcept v)
    pure (some ⟨params, hk⟩)).run record

/-- Alice's step on honest answers. Suppose the check of the bundle's two signatures returns
`Ok ()`, `generate` on `R` returns the base key pair `ekA` and the state `r₁`, the account check
returns `b`, and the entry point, on the parameter record that the step builds and on `r₁`, returns
the agreement `ag` and the state `r'`. Then, on the trust answer `true`, the identity key pair `ikp`
and an empty session store, the step returns the view with `ekA`, `r₁`, that parameter record, `ag`
and `r'`, and the generator state `r'`. -/
theorem aliceStep_ok (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (ikp : IdKeyPair) (B : state.bundle.PreKeyBundle) (R r₁ r' : Rand) (ekA : ECKeyPair)
    (b : Bool) (ag : InitiatorAgreement)
    (hver : session_core.verify_bundle_signatures B.identity_key B = .ok (.Ok ()))
    (hgen : curve.KeyPair.generate rng crng R = .ok (ekA, r₁))
    (hacct : identity_key.IdentityKey.is_same_account ikp.identity_key addrA B.identity_key
      addrB = .ok b)
    (hinit : E.initiate rng crng
      { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
        their_identity_key := B.identity_key
        their_signed_pre_key := B.ec_signed_pre_key.public_key
        their_one_time_pre_key := B.pre_key_public
        their_ratchet_key := B.ec_signed_pre_key.public_key
        their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } r₁ =
      .ok (.Ok ag, r')) :
    aliceStep E rng crng addrA addrB (.Ok true) (.Ok ikp) (.Ok none) B R =
      .ok (.ok ⟨ekA, r₁,
        { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
          their_identity_key := B.identity_key
          their_signed_pre_key := B.ec_signed_pre_key.public_key
          their_one_time_pre_key := B.pre_key_public
          their_ratchet_key := B.ec_signed_pre_key.public_key
          their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b },
        ag, r'⟩, r') := by
  have h0 : state.bundle.PreKeyBundle.impl.identity_key B = .ok (.Ok B.identity_key) := rfl
  have h1 : session_core.require_trusted_identity true addrB = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  obtain ⟨fr, hfr⟩ : ∃ fr, state.session.SessionRecord.new_fresh = .ok fr := ⟨_, rfl⟩
  have hch : session_core.choose_initiator_keys rng crng B R =
      .ok (.Ok (ekA, B.ec_signed_pre_key.public_key, B.kyber_pre_key.public_key,
        B.pre_key_id), r₁) := by
    have hgen' : libsignal_core.curve.KeyPair.generate rng crng R = .ok (ekA, r₁) := hgen
    rw [session_core.choose_initiator_keys_eq, hgen']
    simp
  have hcl := kem.Key.clone_eq kem.Public.Insts.Libsignal_protocolKemKeyKind
    B.kyber_pre_key.public_key
  have hik : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  have hpk : state.bundle.PreKeyBundle.impl.pre_key_public B = .ok (.Ok B.pre_key_public) := rfl
  have hpar : pqxdh.InitiatorParameters.new ikp ekA B.identity_key B.ec_signed_pre_key.public_key
      B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key b =
      .ok { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
            their_identity_key := B.identity_key
            their_signed_pre_key := B.ec_signed_pre_key.public_key
            their_one_time_pre_key := none
            their_ratchet_key := B.ec_signed_pre_key.public_key
            their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := rfl
  unfold aliceStep
  dsimp only
  simp only [answerExcept]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h0 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hver _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hfr _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hch),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_get _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hcl _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hik _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hacct _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpk _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _)]
  rcases hB : B.pre_key_public with _ | key
  · rw [hB] at hinit
    have hset : (pure
        { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
          their_identity_key := B.identity_key
          their_signed_pre_key := B.ec_signed_pre_key.public_key
          their_one_time_pre_key := none
          their_ratchet_key := B.ec_signed_pre_key.public_key
          their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } :
          Result pqxdh.InitiatorParameters) =
        .ok { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
              their_identity_key := B.identity_key
              their_signed_pre_key := B.ec_signed_pre_key.public_key
              their_one_time_pre_key := none
              their_ratchet_key := B.ec_signed_pre_key.public_key
              their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := rfl
    dsimp only
    rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hset _),
      CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hinit),
      CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_get _), CallerM.run_pure]
  · rw [hB] at hinit
    have hset : pqxdh.InitiatorParameters.set_their_one_time_pre_key
        { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
          their_identity_key := B.identity_key
          their_signed_pre_key := B.ec_signed_pre_key.public_key
          their_one_time_pre_key := none
          their_ratchet_key := B.ec_signed_pre_key.public_key
          their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } key =
        .ok { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
              their_identity_key := B.identity_key
              their_signed_pre_key := B.ec_signed_pre_key.public_key
              their_one_time_pre_key := some key
              their_ratchet_key := B.ec_signed_pre_key.public_key
              their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := rfl
    dsimp only
    rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hset _),
      CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hinit),
      CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_get _), CallerM.run_pure]

/-- Bob's step on honest answers. Suppose `reuse_matching_session` returns `false` and the same
record, the message version is not the pre-Kyber one, his stores return the key pairs `spk` and
`kp` under the IDs of the message, the message has a Kyber payload, `to_owned` returns a value on
the text of the error for a missing ciphertext, the lookup of the one-time prekey returns `opk`, his
identity store returns `ikp`, the account check returns `b`, and the entry point on the parameter
record that the step builds returns the keys `hk`. Then, on the trust answer `true`, the step
returns the view with that parameter record and `hk`, and the same record. -/
theorem bobStep_ok (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (ikp : IdKeyPair) (spk : ECKeyPair) (kp : PQKeyPair) (opk : Option ECKeyPair)
    (payload : protocol.KyberPayload) (b : Bool) (hk : HandshakeKeys)
    (hreuse : session_core.reuse_matching_session m record = .ok (.Ok false, record))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hspk : S.signedPreKey m.signed_pre_key_id = .Ok spk)
    (hpay : m.kyber_payload = some payload)
    (hkp : S.kyberPreKey payload.pre_key_id = .Ok kp)
    (hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s)
    (hopk : m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opk)
    (hik : S.identityKeyPair = .Ok ikp)
    (hacct : identity_key.IdentityKey.is_same_account ikp.identity_key addrB m.identity_key
      addrA = .ok b)
    (hacc : E.accept
      { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
        our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
        their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
        their_kyber_ciphertext := payload.ciphertext, self_session := b } = .ok (.Ok hk)) :
    bobStep E addrA addrB (.Ok true) S m record =
      .ok (.ok (some ⟨
        { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
          our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
          their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
          their_kyber_ciphertext := payload.ciphertext, self_session := b }, hk⟩), record) := by
  obtain ⟨s, hs'⟩ := hs
  have h1 : session_core.require_trusted_identity true addrA = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  have hrej := session_core.reject_pre_kyber_version_ok m hv
  have hkid := session_core.required_kyber_pre_key_id_some m payload hpay
  have hct := session_core.required_kyber_ciphertext_some m payload hpay s hs'
  have hmap : ∀ r : state.session.SessionRecord,
      ExceptT.run (show CallerM state.session.SessionRecord (Option ECKeyPair) from
        m.pre_key_id.mapM fun i => liftExcept (answerExcept (S.preKey i))) r =
        .ok (.ok opk, r) := by
    intro r
    cases hm : m.pre_key_id with
    | none =>
      rw [hm] at hopk
      have hopk' : opk = none := by simpa [Option.mapM] using hopk.symm
      subst hopk'
      rfl
    | some i =>
      rw [hm] at hopk
      cases hi : S.preKey i with
      | Err e => simp [Option.mapM, hi, answerExcept] at hopk
      | Ok k =>
        have hopk' : opk = some k := by simpa [Option.mapM, hi, answerExcept] using hopk.symm
        subst hopk'
        change ExceptT.run (liftExcept (answerExcept (S.preKey i)) >>= fun a => pure (some a) :
          CallerM state.session.SessionRecord (Option ECKeyPair)) r = _
        rw [hi]
        simp only [answerExcept]
        rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _), CallerM.run_pure]
  have hident : protocol.PreKeySignalMessage.impl.identity_key m = .ok m.identity_key := rfl
  have hbase : protocol.PreKeySignalMessage.impl.base_key m = .ok m.base_key := rfl
  have hclone := BoxSlice.Insts.CoreCloneClone.clone_u8 payload.ciphertext
  have hikp : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  have hpar : pqxdh.RecipientParameters.new ikp spk opk kp m.identity_key m.base_key
      payload.ciphertext b =
      .ok { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
            our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
            their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
            their_kyber_ciphertext := payload.ciphertext, self_session := b } := rfl
  unfold bobStep
  dsimp only
  simp only [answerExcept] at hmap ⊢
  rw [hspk, hik]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_updateFromCall _ _ _ _ hreuse)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hrej _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hkid _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _)]
  simp only [hkp]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hct _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (hmap _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hident _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hbase _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hclone _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hikp _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hacct _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hacc _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _), CallerM.run_pure]

/-- `aliceStep` without the error and the state: the view, or `none` if a step, a store or the entry
point returned an error. A panic or non-termination of any step is one of the run. -/
def aliceSteps (E : EntryPoints Rand) (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) : Result (Option (AliceView Rand)) := do
  let (v, _) ← aliceStep E rng crng addrA addrB trusted ikpA stored B R
  pure v.toOption

/-- `bobStep` without the error and the record: the view, or `none` if a step, a store or the entry
point returned an error, or if a matching existing session was found. A panic or non-termination of
any step is one of the run. -/
def bobSteps (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (trusted : Answer Bool) (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) : Result (Option BobView) := do
  let (v, _) ← bobStep E addrA addrB trusted S m record
  pure v.toOption.join

/-- One honest run of the two callers on the entry points `E`, followed by `finish` on the bundle,
Bob's Kyber key pair and the two views. Bob signs his signed prekey, draws his Kyber key pair from
`P.pqKeygen` and signs it, each signature on the extracted serialization of the key and on a
generator state from `P.coins`, and publishes `honestBundle`. Alice draws her generator state from
`P.coins` and runs `aliceSteps` with the trust answer `true`, her identity key pair and no stored
session. Bob takes the fresh session record and runs `bobSteps` on `honestMessage` with the trust
answer `true` and `honestBobStores`. The result is `none` when signing returned an error or either
run returned `none`, and `finish` on the run otherwise. -/
def callerRunWith {α : Type} (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs)
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) : RustOracleComp unifSpec (Option α) := do
  let spkBytes ← encodeEC c.spkB.public_key
  let sig₁ ← signBytes P c.ikB.private_key spkBytes
  let .Ok σ₁ := sig₁ | return none
  let (pqpkB, sig₂) ← signedKyberPrekey P c.ikB.private_key
  let .Ok σ₂ := sig₂ | return none
  let B := honestBundle c pqpkB σ₁ σ₂
  let R ← (liftM P.coins : RustOracleComp unifSpec Rand)
  let some a ← liftResult (aliceSteps E P.rngInst P.cryptoRngInst c.addrA c.addrB
    (.Ok true) (.Ok (identityKeyPairOf c.ikA)) (.Ok none) B R) | return none
  let m := honestMessage c B a.ekA a.agreement.kyber_ciphertext
  let fresh ← liftResult state.session.SessionRecord.new_fresh
  let some b ← liftResult (bobSteps E c.addrA c.addrB (.Ok true)
    (honestBobStores c B pqpkB) m fresh) | return none
  finish B pqpkB a b

/-- One honest run of the two callers on the entry points `E`. The result is what the two runs
returned, and `none` when signing returned an error or either run returned `none`. -/
def callerRun (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs) :
    RustOracleComp unifSpec (Option (AliceView Rand × BobView)) :=
  callerRunWith P E c fun _ _ a b => pure (some (a, b))

/-- The event that both return keys: both callers' runs reached their entry point and the entry
point returned keys. -/
def callerReturnsKeysExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) : RustOracleComp unifSpec Bool := do
  let out ← callerRun P E c
  pure out.isSome

/-- The joint key-record event: both callers' runs returned keys, the two joint key records are
equal, and the chain index is `0`. -/
def callerJointKeyExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) : RustOracleComp unifSpec Bool := do
  let out ← callerRun P E c
  pure (match out with
    | some (a, b) =>
        decide (JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
          (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
    | none => false)

/-- The two signatures of `honestBundle` are read back unchanged by the bundle's accessors. -/
example (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) :
    alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).ec_signed_pre_key.signature = σ₁ ∧
      alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.signature = σ₂ :=
  ⟨by simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val],
    by simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]⟩

/-- **One honest run of the callers.** Suppose the curve25519 key pairs of `c` are valid, Bob's
Kyber key pair `pqpkB` has the Kyber1024 shape, `σ₁` and `σ₂` are signatures that the extracted
`calculate_signature` returned for Bob's identity key on the extracted serializations of his signed
prekey and of his Kyber prekey, the message version is not the pre-Kyber one, the account check
returns on the two calls of the run, and Alice's generator state `R` is in `Dom`. Then on the
extracted entry points and the honest answers of the stores (`.Ok` of the trust answer, of Alice's
identity key pair and of her empty session store, and `honestBobStores`), Alice's run returns an
agreement `a`. Core's `generate` on `R` returns her base key pair and the state `a.r₁`, on which
encapsulation to Bob's Kyber key returns a secret `ss` and the ciphertext of the agreement, and
decapsulation of that ciphertext returns a secret `ss'`. On the fresh session record and the
message built from Alice's run, Bob's run returns keys `b`, the chain index of his keys is `0`, and
the two joint key records are equal when `ss' = ss`. -/
theorem callerSteps_joint_ok (hC : CoreContracts) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (hSigRng : RngTotal rng.rand_core_1RngCoreInst Dom)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hpq : PQKeyPairShape pqpkB)
    (hσ₁ : ∃ (s : Slice U8) (r r' : Rand),
      libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : Rand),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pqpkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₂, r'))
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) (hR : Dom R)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    ∃ (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
      (ss ss' : Slice U8),
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a) ∧
      curve.KeyPair.generate rng crng R = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate crng pqpkB.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pqpkB.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      state.session.SessionRecord.new_fresh = .ok fresh ∧
      bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
          (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
          (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
          fresh = .ok (some b) ∧
      b.keys.chain_key.index = 0#u32 ∧
      (ss' = ss →
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys) := by
  obtain ⟨s₁, q₁, q₁', hs₁, hsig₁⟩ := hσ₁
  obtain ⟨s₂, q₂, q₂', hs₂, hsig₂⟩ := hσ₂
  have hdv₁ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).ec_signed_pre_key.signature =
      σ₁ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hdv₂ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.signature =
      σ₂ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hver : session_core.verify_bundle_signatures (honestBundle c pqpkB σ₁ σ₂).identity_key
      (honestBundle c pqpkB σ₁ σ₂) = .ok (.Ok ()) := by
    refine session_core.verify_bundle_signatures_ok _ _ s₁ s₂ hs₁ ?_ hs₂ ?_
    · rw [hdv₁]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₁ σ₁ q₁ q₁' hikB hsig₁
    · rw [hdv₂]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₂ σ₂ q₂ q₂' hikB hsig₂
  obtain ⟨⟨ekA, r₁⟩, hgen, hekA, hr₁⟩ :=
    exists_ok_of_spec (hG rng crng Dom hRng hSigRng R hR)
  obtain ⟨ss, ct, ss', r', hkA, hkB, henc, hdec, hinit0, hacc0, hidx, hkeq⟩ :=
    honest_run_ok hC H hH rng crng Dom hRng c.ikA c.ikB c.spkB ekA c.opkB pqpkB r₁
      hikA hikB hspkB hekA hopkB hpq hr₁
  obtain ⟨bA, hbA⟩ := hAcctA
  obtain ⟨bB, hbB⟩ := hAcctB
  have hinit := (pqxdh.pqxdh_initiate_self_session rng crng
    { our_identity_key_pair := identityKeyPairOf c.ikA, our_ephemeral_key_pair := ekA
      their_identity_key := identityKeyOf c.ikB, their_signed_pre_key := c.spkB.public_key
      their_one_time_pre_key := c.opkB.map (·.public_key)
      their_ratchet_key := c.spkB.public_key, their_kyber_pre_key := pqpkB.public_key
      self_session := false } bA r₁).trans hinit0
  have hA := aliceStep_ok EntryPoints.extracted rng crng c.addrA c.addrB (identityKeyPairOf c.ikA)
    (honestBundle c pqpkB σ₁ σ₂) R r₁ r' ekA bA ⟨hkA, ct⟩ hver hgen hbA hinit
  obtain ⟨P, hP⟩ : ∃ P : pqxdh.InitiatorParameters,
      aliceStep EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
        (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (.ok ⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, r') := ⟨_, hA⟩
  have hAsteps : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
      .ok (some ⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩) := by
    unfold aliceSteps
    rw [hP]
    simp [pure_tc_eq, Except.toOption]
  obtain ⟨fresh, hfresh⟩ : ∃ fresh, state.session.SessionRecord.new_fresh = .ok fresh :=
    ⟨_, rfl⟩
  have hreuse := session_core.reuse_matching_session_new_fresh
    (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh hfresh
  have hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") =
      .ok s := hC.toOwnedTotal _
  have hspk : (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB).signedPreKey
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct).signed_pre_key_id = .Ok c.spkB := by
    simp [honestBobStores, honestMessage]
  have hkp : (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB).kyberPreKey
      (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.id = .Ok pqpkB := by
    simp [honestBobStores]
  have hopk : (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct).pre_key_id.mapM
      (fun i => answerExcept ((honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB).preKey i)) =
      .ok c.opkB := by
    rcases hop : c.opkB with _ | k
    · simp [honestMessage, honestBundle, Option.mapM, hop]
    · simp [honestMessage, honestBundle, honestBobStores, Option.mapM, answerExcept, hop]
  have hacc := (pqxdh.pqxdh_accept_self_session
    { our_identity_key_pair := identityKeyPairOf c.ikB, our_signed_pre_key_pair := c.spkB
      our_one_time_pre_key_pair := c.opkB, our_kyber_pre_key_pair := pqpkB
      their_identity_key := identityKeyOf c.ikA, their_ephemeral_key := ekA.public_key
      their_kyber_ciphertext := ct, self_session := false } bB).trans hacc0
  have hB := bobStep_ok (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB
    (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
    (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh (identityKeyPairOf c.ikB) c.spkB
    pqpkB c.opkB ⟨(honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.id, ct⟩ bB hkB hreuse hv hspk rfl
    hkp hs hopk rfl hbB hacc
  obtain ⟨Q, hQ⟩ : ∃ Q : pqxdh.RecipientParameters,
      bobStep (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
        (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
        (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh =
        .ok (.ok (some ⟨Q, hkB⟩), fresh) := ⟨_, hB⟩
  have hBsteps : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) ekA ct) fresh = .ok (some ⟨Q, hkB⟩) := by
    unfold bobSteps
    rw [hQ]
    simp [pure_tc_eq, Except.toOption]
  refine ⟨⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, fresh, ⟨Q, hkB⟩, ss, ss', hAsteps, hgen, henc, hdec,
    hfresh, hBsteps, hidx, ?_⟩
  intro h
  exact congrArg _ (hkeq h)

/-- **Alice's run in one honest run of the callers.** Under the contracts `AgreementDerived` and
`KyberEncapsBackend`, the signature-completeness contract `SignVerify`, `GenerateTotal` and the HKDF
contract for the MAC interface `H`, suppose that the curve25519 key pairs of Alice and Bob's
identity, signed prekey and one-time prekey are valid, that Bob's Kyber key pair has the Kyber1024
shape, that `σ₁` and `σ₂` come from the signing calls on the serialized keys, that the generator
state `R` is in `Dom`, and that the account check returns on Alice's call. Then Alice's run
`aliceSteps` returns a view on the answers of the honest run and the honest bundle. The statement
takes no message version, no account check on Bob's call and no hypothesis on Bob's stores. -/
theorem callerAliceSteps_ok (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (hSigRng : RngTotal rng.rand_core_1RngCoreInst Dom)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hpq : PQKeyPairShape pqpkB)
    (hσ₁ : ∃ (s : Slice U8) (r r' : Rand),
      libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : Rand),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pqpkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₂, r'))
    (hR : Dom R)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b) :
    ∃ a : AliceView Rand,
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a) := by
  obtain ⟨s₁, q₁, q₁', hs₁, hsig₁⟩ := hσ₁
  obtain ⟨s₂, q₂, q₂', hs₂, hsig₂⟩ := hσ₂
  have hdv₁ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).ec_signed_pre_key.signature =
      σ₁ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hdv₂ : alloc.vec.Vec.deref (honestBundle c pqpkB σ₁ σ₂).kyber_pre_key.signature =
      σ₂ := by
    simp [honestBundle, alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hver : session_core.verify_bundle_signatures (honestBundle c pqpkB σ₁ σ₂).identity_key
      (honestBundle c pqpkB σ₁ σ₂) = .ok (.Ok ()) := by
    refine session_core.verify_bundle_signatures_ok _ _ s₁ s₂ hs₁ ?_ hs₂ ?_
    · rw [hdv₁]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₁ σ₁ q₁ q₁' hikB hsig₁
    · rw [hdv₂]
      exact hSV crng rng c.ikB.private_key c.ikB.public_key s₂ σ₂ q₂ q₂' hikB hsig₂
  obtain ⟨⟨ekA, r₁⟩, hgen, hekA, hr₁⟩ :=
    exists_ok_of_spec (hG rng crng Dom hRng hSigRng R hR)
  obtain ⟨ss, ct, r', hkA, henc, hinit0⟩ :=
    honest_initiate_ok hAgree hEnc H hH rng crng Dom hRng c.ikA c.ikB c.spkB ekA c.opkB pqpkB r₁
      hikA hikB hspkB hekA hopkB hpq hr₁
  obtain ⟨bA, hbA⟩ := hAcctA
  have hinit := (pqxdh.pqxdh_initiate_self_session rng crng
    { our_identity_key_pair := identityKeyPairOf c.ikA, our_ephemeral_key_pair := ekA
      their_identity_key := identityKeyOf c.ikB, their_signed_pre_key := c.spkB.public_key
      their_one_time_pre_key := c.opkB.map (·.public_key)
      their_ratchet_key := c.spkB.public_key, their_kyber_pre_key := pqpkB.public_key
      self_session := false } bA r₁).trans hinit0
  have hA := aliceStep_ok EntryPoints.extracted rng crng c.addrA c.addrB (identityKeyPairOf c.ikA)
    (honestBundle c pqpkB σ₁ σ₂) R r₁ r' ekA bA ⟨hkA, ct⟩ hver hgen hbA hinit
  obtain ⟨P, hP⟩ : ∃ P : pqxdh.InitiatorParameters,
      aliceStep EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
        (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (.ok ⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, r') := ⟨_, hA⟩
  refine ⟨⟨ekA, r₁, P, ⟨hkA, ct⟩, r'⟩, ?_⟩
  unfold aliceSteps
  rw [hP]
  simp [pure_tc_eq, Except.toOption]

end

end Protocols.PQXDH

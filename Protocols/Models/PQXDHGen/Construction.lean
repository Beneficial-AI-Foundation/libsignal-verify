/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Basic
import Protocols.ToVCVio.CryptoFoundations.AEAD
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Defs

/-!
# A PQXDH model with fallible primitives: the two callers

The extracted code has two callers of the cores of `Protocols/Models/PQXDHGen/Basic.lean`: Alice's
`process_prekey_bundle` and Bob's `process_prekey`. They are `async` and call the application's
stores, so the extraction contains only their synchronous steps. This file models these steps with
the answers of the stores as data. Each store call is an answer, so that an error of a store
stops the step with that error.

`aliceStep` is Alice's step. It takes the trust answer, her identity key pair, her stored session
record (if any), Bob's bundle, and the two results of her random draws: her base key pair and the
Kyber encapsulation. It checks the trust answer and the two signatures of the bundle, reads the
stored session, reads her base key pair, reads her identity key pair, runs the account check, and
runs `aliceCore`. It returns the view of her handshake, or the first error, with the last random
call that the step reached (`AliceExit`). `aliceStepDraw` draws the two results with
`Ops.aliceDraw` on the Kyber key of the bundle and runs `aliceStep`.

`bobStep` is Bob's step on his stores `Stores`, Alice's message and his session record. It checks
the trust answer, checks an existing session (`Ops.reuse`), rejects the pre-Kyber version, reads
his signed prekey, the ID of his Kyber prekey and that prekey, the ciphertext and his one-time
prekey, reads his identity key pair, runs the account check, and runs `bobCore`. A message that
matches an existing session returns `.ok none`. The step returns the session record that the
check of an existing session returned, with the answer or the error of the later steps. So an error
after that check keeps the updated record.

The file ends with the UAKE experiment of this model: `uakeInitiator`, a unilaterally
authenticated key exchange built from the two steps, in the namespace
`Protocols.Models.PQXDHGen.UAKE`. It uses `aliceAD` and `bobAD`, the associated data of Alice's
first message, which are defined here for that reason. That section is ported from Galois and
carries its own notice.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

variable {t : Types}

/-- The answers of Bob's stores: his identity key pair, and for each ID the signed prekey pair, the
Kyber prekey pair and the one-time prekey pair that the store holds under it. -/
structure Stores (t : Types) where
  /-- The identity key pair of Bob's identity store. -/
  identity : Ans t (EC t)
  /-- The signed prekey pair stored under an ID. -/
  signed : t.Id → Ans t (EC t)
  /-- The Kyber prekey pair stored under an ID. -/
  kyber : t.Id → Ans t (PQ t)
  /-- The one-time prekey pair stored under an ID. -/
  one : t.Id → Ans t (EC t)

/-- What Alice's step returns: the parameters of her handshake, the keys, and the Kyber
ciphertext. -/
structure AView (t : Types) where
  /-- The parameters of her handshake. -/
  params : AParams t
  /-- The keys of her handshake. -/
  keys : Keys t
  /-- The Kyber ciphertext of her message. -/
  ct : t.CT

/-- What Bob's step returns: the parameters of his handshake and the keys. -/
structure BView (t : Types) where
  /-- The parameters of his handshake. -/
  params : BParams t
  /-- The keys of his handshake. -/
  keys : Keys t

/-- Alice's step on the answers `trust`, `identity` and `stored` of her stores, Bob's bundle, and
the results `key` and `enc` of her draws. It returns her view or the first error, with the last
random call that the step reached. -/
def aliceStep (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (identity : Ans t (EC t)) (stored : Ans t (Option t.Record))
    (bundle : Bundle t) (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) :
    Ans t (AView t) × AliceExit :=
  (show ExceptT t.Err (StateM AliceExit) (AView t) from do
    let trusted ← liftExcept trust
    unless trusted do throw (o.untrusted b)
    unless o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig do
      throw o.badSignature
    unless o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig do
      throw o.badSignature
    let session ← liftExcept stored
    let _record := session.getD o.fresh
    set AliceExit.generated
    let ek ← liftExcept key
    let ik ← liftExcept identity
    let self ← liftExcept (o.account ik.1 a bundle.identity b)
    let p : AParams t :=
      ⟨ik, ek, bundle.identity, bundle.signed, bundle.one,
       bundle.signed, bundle.kyber, self⟩
    let (keys, ct, _) ← ExceptT.mk (fun _ => aliceCore o p enc)
    pure ⟨p, keys, ct⟩).run .start

/-- Alice's step with the draws of `Ops.aliceDraw` on the Kyber key of the bundle. -/
def aliceStepDraw (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (identity : Ans t (EC t)) (stored : Ans t (Option t.Record))
    (bundle : Bundle t) : ProbComp (Ans t (AView t)) := do
  let (key, enc) ← o.aliceDraw bundle.kyber
  return (aliceStep o a b trust identity stored bundle key enc).1

/-- Bob's step on the answer `trust` of his identity store, his stores `s`, Alice's message `m`
and his session record. It returns his view, `none` for a message that matches an existing
session, or the first error, with the session record that the check of an existing session
returned. -/
def bobStep (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (s : Stores t) (m : Wire t) (record : t.Record) :
    Ans t (Option (BView t)) × t.Record :=
  (show ExceptT t.Err (StateM t.Record) (Option (BView t)) from do
    let trusted ← liftExcept trust
    unless trusted do throw (o.untrusted a)
    let reused ← ExceptT.mk (o.reuse m)
    if reused then return none
    if o.preKyber m.version then throw o.oldVersion
    let sp ← liftExcept (s.signed m.signedId)
    let kid ← liftExcept (orError o.missingKyberId (m.payload.map Prod.fst))
    let kp ← liftExcept (s.kyber kid)
    let ct ← liftExcept (orError o.missingCiphertext (m.payload.map Prod.snd))
    let op ← m.oneId.mapM fun i => liftExcept (s.one i)
    let ik ← liftExcept s.identity
    let self ← liftExcept (o.account ik.1 b m.identity a)
    let p : BParams t := ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩
    let (keys, _) ← liftExcept (bobCore o p)
    pure (some ⟨p, keys⟩)).run record

/-- The associated data of Alice's first message: her identity public key, Bob's identity key and
Bob's Kyber prekey, as her view records them. -/
def aliceAD (a : AView t) : t.Pub × t.Pub × t.PK :=
  (a.params.identity.1, a.params.remote, a.params.kyber)

/-- The associated data that Bob builds to decrypt the first message: Alice's identity key, his
identity public key and the public half of his Kyber prekey pair, as his view records them. -/
def bobAD (b : BView t) : t.Pub × t.Pub × t.PK :=
  (b.params.remote, b.params.identity.1, b.params.kyber.1)

end

end Protocols.Models.PQXDHGen

/-!
The definitions of this section were moved unchanged from
`Protocols/Models/PQXDHGen/UAKE/Defs.lean`; its introduction was adapted.
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/

/-!
## The UAKE experiment of the PQXDH model with fallible primitives

This section defines a unilaterally authenticated key exchange (UAKE, Dodis and Fiore 2017) from
the two callers above. Bob is the authenticated party T, and Alice is the unauthenticated party
U. The protocol exchanges three messages, and Bob sends the last one:

- `bundle`, from Bob to Alice: his identity key, signed prekey, Kyber prekey, and optional
  one-time prekey, together with their IDs and signatures;
- `initial`, from Alice to Bob: her message `Wire t` and her plaintext encrypted under her chain
  key;
- `confirmation`, from Bob to Alice: the decrypted plaintext encrypted under his post-quantum
  ratchet key.

**Setup.** The setup draws Alice's identity key pair, Bob's identity key pair, and his signed
prekey pair, and signs the signed prekey. For `PrekeyKind.lastResort` it also draws one Kyber key
pair and signs it. For `PrekeyKind.oneTime` it draws no Kyber key pair.

**Alice's long-term input.** `AliceLT` holds her identity key pair, the identity key that she
trusts for Bob, and her plaintext. The adversary of the UAKE experiment receives all of this
input, including her identity private key.

**Sessions and steps.** Each session of Bob draws an optional one-time prekey pair. For `oneTime`
it also draws a Kyber key pair and signs it. A signing error leaves the session dead. Alice draws
her base key pair and the Kyber encapsulation afresh in every step on a bundle. A step that
returns an error rejects, and the party keeps its state.

**Acceptance.** Alice accepts when a confirmation decrypts, under her post-quantum ratchet key and
her associated data, to her own plaintext. Both parties output the root key.

**Model-only parts.** The confirmation exists only in this model, because the experiment requires T
to send the last message. Production has no confirmation message, and production's Alice accepts
when she sends. Alice's encrypted plaintext stands for production's first Double Ratchet message,
without claiming a correspondence with the extracted code.

**Structure of the definitions.** `Hooks` collects, in an arbitrary monad, the operations in which
instances of the parties differ: the setup, the draw of a session, Bob's key step, Alice's key
step, and the four AEAD calls. `initiator` and `recipient` are the two parties over a record of
hooks, and `uakeSim` is the scheme built from them. `realHooks` defines the operations of the
model, and `uakeInitiator` is the resulting UAKE scheme. Other files use `uakeSim` with other
hooks, so the message flow is written once.

The three-message UAKE wrapper follows the UAKE model of PQXDH by Galois Inc. (Ben Hamlin) in
`Protocols/Models/PQXDH/UAKE/`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- Whether Bob's Kyber prekeys are one-time keys, drawn and signed by each session, or one
last-resort key, drawn and signed once in the setup. -/
inductive PrekeyKind
  | oneTime
  | lastResort
  deriving DecidableEq

/-- The public constants of the experiment: the two addresses, the version and the remaining
fields of Alice's message, and the prekey ID functions. -/
structure UParams (t : Types) where
  /-- Alice's address. -/
  a : t.Addr
  /-- Bob's address. -/
  b : t.Addr
  /-- The version of Alice's message. -/
  version : t.Ver
  /-- The remaining fields of Alice's message. -/
  tail : t.Tail
  /-- The ID of a curve25519 prekey. -/
  idEC : t.Pub → t.Id
  /-- The ID of a Kyber prekey. -/
  idPQ : t.PK → t.Id

/-- The messages of the experiment. -/
inductive UMsg (t : Types) (C : Type)
  /-- Bob's bundle. -/
  | bundle (B : Bundle t)
  /-- Alice's message with her encrypted plaintext. -/
  | initial (w : Wire t) (ctxt : C)
  /-- Bob's encrypted confirmation. -/
  | confirmation (c : C)

/-- Alice's long-term input: her identity key pair, the identity key that she trusts for Bob,
and her plaintext. The adversary receives all of it. -/
structure AliceLT (t : Types) (Msg : Type) where
  /-- Alice's identity key pair. -/
  ik : EC t
  /-- The identity key that Alice trusts for Bob. -/
  pin : t.Pub
  /-- Alice's plaintext. -/
  msg : Msg

/-- Bob's long-term input: his identity key pair, his signed prekey pair with its signature,
and, for a last-resort run, his Kyber key pair with its signature. -/
structure BobLT (t : Types) where
  /-- Bob's identity key pair. -/
  ik : EC t
  /-- Bob's signed prekey pair. -/
  spk : EC t
  /-- The signature of the signed prekey. -/
  spkSig : Ans t t.Sig
  /-- The last-resort Kyber key pair with its signature, if any. -/
  lr : Option (PQ t × Ans t t.Sig)

/-- The keys of one session of Bob: an optional one-time prekey pair, a Kyber key pair and
its signature. -/
structure BobSession (t : Types) where
  /-- The one-time prekey pair, if any. -/
  opk : Option (EC t)
  /-- The Kyber key pair. -/
  pq : PQ t
  /-- The signature of the Kyber public key. -/
  pqSig : t.Sig

/-- Alice's state: waiting for a bundle, waiting for a confirmation, or done. `tag` is the
value that the hooks attach when she computes her keys. -/
inductive AliceState (t : Types) (Msg τ : Type)
  | start (uk : AliceLT t Msg)
  | sent (uk : AliceLT t Msg) (av : AView t) (enc : Ans t (t.Bytes × t.CT)) (tag : τ)
  | done (uk : AliceLT t Msg) (av : AView t) (enc : Ans t (t.Bytes × t.CT)) (tag : τ)

/-- The state of a session of Bob: dead, waiting for Alice's message, or done. `h` is the
session handle of the hooks, and `tag` the value that the hooks attach when he computes his
keys. -/
inductive BobState (t : Types) (η τ : Type)
  | dead
  | awaiting (tk : BobLT t) (s : BobSession t) (h : η)
  | done (tk : BobLT t) (s : BobSession t) (h : η) (bv : BView t) (tag : τ)

/-- The last-resort draw of the setup: for `lastResort`, a Kyber key pair signed with the
identity key pair `ik`; for `oneTime`, nothing. -/
def lastResortDraw (o : Ops t) (kind : PrekeyKind) (ik : EC t) :
    ProbComp (Option (PQ t × Ans t t.Sig)) :=
  match kind with
  | .lastResort => do
      let lr ← o.pqKeys
      let σ ← o.sign ik.2 (o.encodePQ lr.1)
      pure (some (lr, σ))
  | .oneTime => pure none

/-- The setup: Alice's identity key pair, Bob's identity and signed prekey pairs, the
signature of the signed prekey, and the last-resort draw. -/
def uakeSetup (o : Ops t) (msg : Msg) (kind : PrekeyKind) :
    ProbComp (AliceLT t Msg × BobLT t) := do
  let ikA ← o.ecKeys
  let ikB ← o.ecKeys
  let spk ← o.ecKeys
  let σspk ← o.sign ikB.2 (o.encodeEC spk.1)
  let lr ← lastResortDraw o kind ikB
  pure (⟨ikA, ikB.1, msg⟩, ⟨ikB, spk, σspk, lr⟩)

/-- The keys of a new session of Bob: an optional one-time prekey pair together with either a
freshly drawn and signed Kyber key pair (for `oneTime`) or the last-resort pair (for `lastResort`).
Returns `none` if signing fails or the last-resort pair is missing. -/
def openDraw (o : Ops t) (hasOPK : Bool) (kind : PrekeyKind) (tk : BobLT t) :
    ProbComp (Option (BobSession t)) := do
  let opk ← if hasOPK then some <$> o.ecKeys else pure none
  match kind, tk.lr with
  | .lastResort, some (pq, .ok σ) => pure (some ⟨opk, pq, σ⟩)
  | .lastResort, _ => pure none
  | .oneTime, _ => do
      let pq ← o.pqKeys
      match ← o.sign tk.ik.2 (o.encodePQ pq.1) with
      | .ok σ => pure (some ⟨opk, pq, σ⟩)
      | .error _ => pure none

/-- Alice's trust answer: whether the bundle's identity key is the key that she trusts. -/
def trustOf [DecidableEq t.Pub] (uk : AliceLT t Msg) (B : Bundle t) : Ans t Bool :=
  .ok (decide (B.identity = uk.pin))

open Classical in
/-- Bob's stores for one session: his identity key pair, and the session's key pairs under
their IDs. On every other ID a store returns the error of `o` for that kind of key. -/
def storesOf (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t) : Stores t where
  identity := .ok tk.ik
  signed i := if i = prm.idEC tk.spk.1 then .ok tk.spk else .error o.unknownSigned
  kyber i := if i = prm.idPQ s.pq.1 then .ok s.pq else .error o.unknownKyber
  one i := match s.opk with
    | some k => if i = prm.idEC k.1 then .ok k else .error o.unknownOne
    | none => .error o.unknownOne

/-- The bundle that a session publishes, with the signature `σ` of the signed prekey. -/
def bundleOf (prm : UParams t) (tk : BobLT t) (σ : t.Sig) (s : BobSession t) : Bundle t :=
  ⟨tk.ik.1, tk.spk.1, prm.idEC tk.spk.1, σ, s.pq.1, prm.idPQ s.pq.1, s.pqSig,
    s.opk.map Prod.fst, s.opk.map fun k => prm.idEC k.1⟩

/-- Alice's message for the bundle `B` and her view `av`. -/
def wireOf (prm : UParams t) (B : Bundle t) (av : AView t) : Wire t :=
  ⟨prm.version, B.oneId, B.signedId, some (B.kyberId, av.ct), av.params.base.1,
    av.params.identity.1, prm.tail⟩

/-- Alice's step on the bundle `B` with the draws `key` and `enc`: `aliceStep` with her trust
answer, her identity key pair and no stored session. -/
def aliceTry [DecidableEq t.Pub] (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg)
    (B : Bundle t) (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) : Ans t (AView t) :=
  (aliceStep o prm.a prm.b (trustOf uk B) (.ok uk.ik) (.ok none) B key enc).1

/-- Bob's step on Alice's message `w`: `bobStep` with the trust answer `true`, the session's
stores and the fresh session record. -/
def bobTry (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t) (w : Wire t) :
    Ans t (Option (BView t)) :=
  (bobStep o prm.a prm.b (.ok true) (storesOf o prm tk s) w o.fresh).1

/-- The operations in which instances of the two parties differ, in the monad `n`, with session
handles `η` and tags `τ`. -/
structure Hooks (t : Types) (Msg C η τ : Type) (n : Type → Type) where
  /-- The long-term inputs of both parties. -/
  setup : n (AliceLT t Msg × BobLT t)
  /-- The keys and the handle of a new session of Bob, or `none` for a dead session. -/
  openT : BobLT t → n (Option (BobSession t × η))
  /-- Bob's view and tag on Alice's message, or `none` on an error. -/
  bobKeys : BobLT t → BobSession t → η → Wire t → n (Option (BView t × τ))
  /-- Bob's decryption of Alice's ciphertext. -/
  bobDec : τ → Keys t → t.Pub × t.Pub × t.PK → C → n (Option Msg)
  /-- Bob's encryption of the confirmation. -/
  bobEnc : τ → Keys t → t.Pub × t.Pub × t.PK → Msg → n C
  /-- Alice's view, encapsulation and tag on a bundle, or `none` on an error. -/
  alice : AliceLT t Msg → Bundle t → n (Option (AView t × Ans t (t.Bytes × t.CT) × τ))
  /-- Alice's encryption of her plaintext. -/
  aliceEnc : τ → Keys t → t.Pub × t.Pub × t.PK → Msg → n C
  /-- Alice's decryption of the confirmation. -/
  aliceDec : τ → Keys t → t.Pub × t.Pub × t.PK → C → n (Option Msg)

variable {η τ : Type} {n : Type → Type} [Monad n]

/-- Alice's party over the hooks `H`. On a bundle she computes her keys and sends her message
with her encrypted plaintext. On a confirmation that decrypts to her plaintext she completes.
She rejects every other message, and outputs her root key when done. -/
def initiator [DecidableEq Msg] (prm : UParams t) (H : Hooks t Msg C η τ n) :
    AKE.UAKE.Party n (AliceLT t Msg) (UMsg t C) (Option t.Key) where
  State := AliceState t Msg τ
  init uk := pure (.waitForMsg (.start uk))
  step st w := match st, w with
    | .start uk, .bundle B => do
        match ← H.alice uk B with
        | none => pure .reject
        | some (av, enc, g) => do
            let c ← H.aliceEnc g av.keys (aliceAD av) uk.msg
            pure (.acceptAndSend (.sent uk av enc g) (.initial (wireOf prm B av) c) false)
    | .sent uk av enc g, .confirmation c => do
        match ← H.aliceDec g av.keys (aliceAD av) c with
        | some m => pure (if m = uk.msg then .complete (.done uk av enc g) else .reject)
        | none => pure .reject
    | _, _ => pure .reject
  output st := match st with
    | .done _ av _ _ => pure (some (some av.keys.root))
    | _ => pure none

/-- Bob's party over the hooks `H`. A session whose signed-prekey signature is an error, or
whose draw fails, starts dead. Otherwise it publishes its bundle. On Alice's message it computes
its keys, decrypts her plaintext, sends the confirmation, and completes. It outputs its root key
when done. -/
def recipient (prm : UParams t) (H : Hooks t Msg C η τ n) :
    AKE.UAKE.Party n (BobLT t) (UMsg t C) (Option t.Key) where
  State := BobState t η τ
  init tk := match tk.spkSig with
    | .error _ => pure (.waitForMsg .dead)
    | .ok σ => do
        match ← H.openT tk with
        | none => pure (.waitForMsg .dead)
        | some (s, h) => pure (.speakFirst (.awaiting tk s h) (.bundle (bundleOf prm tk σ s)))
  step st w := match st, w with
    | .awaiting tk s h, .initial wire c => do
        match ← H.bobKeys tk s h wire with
        | none => pure .reject
        | some (bv, g) =>
            match ← H.bobDec g bv.keys (bobAD bv) c with
            | none => pure .reject
            | some m => do
                let c' ← H.bobEnc g bv.keys (bobAD bv) m
                pure (.acceptAndSend (.done tk s h bv g) (.confirmation c') true)
    | _, _ => pure .reject
  output st := match st with
    | .done _ _ _ bv _ => pure (some (some bv.keys.root))
    | _ => pure none

/-- The three-message UAKE scheme over the hooks `H`. -/
def uakeSim [DecidableEq Msg] (prm : UParams t) (H : Hooks t Msg C η τ n) :
    AKE.UAKE.Scheme n t.Key (AliceLT t Msg) (BobLT t) (UMsg t C) :=
  ⟨3, H.setup, initiator prm H, recipient prm H⟩

/-- The operations of the model: the setup and the session draws of `o`, the steps
`aliceTry` and `bobTry`, and the cipher `ae` keyed by the chain key for Alice's plaintext and by
the post-quantum ratchet key for the confirmation. -/
def realHooks [DecidableEq t.Pub] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) : Hooks t Msg C Unit Unit ProbComp where
  setup := uakeSetup o msg kind
  openT tk := (fun s? => s?.map fun s => (s, ())) <$> openDraw o hasOPK kind tk
  bobKeys tk s _ w := pure (match bobTry o prm tk s w with
    | .ok (some bv) => some (bv, ())
    | _ => none)
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := ae.encrypt k.pqr ad m
  alice uk B := do
    let (key, enc) ← o.aliceDraw B.kyber
    pure (match aliceTry o prm uk B key enc with
      | .ok av => some (av, enc, ())
      | .error _ => none)
  aliceEnc _ k ad m := ae.encrypt k.chain ad m
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The UAKE scheme of the model. -/
def uakeInitiator [DecidableEq t.Pub] [DecidableEq Msg] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) :
    AKE.UAKE.Scheme ProbComp t.Key (AliceLT t Msg) (BobLT t) (UMsg t C) :=
  uakeSim prm (realHooks o ae prm msg hasOPK kind)

end

end Protocols.Models.PQXDHGen.UAKE

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDH.Basic

/-!
# A PQXDH model with fallible primitives: data and cores

This file generalises the data of `Protocols/Models/PQXDH/Basic.lean`. The model of that file
computes with total primitives. Here every primitive returns an answer, `Ans t α`, which is a value
of `α` or an error of the error type `t.Err`, as the extracted code returns a value or an error
value. The operations `Ops t` are the primitives and the constants that the two parties use: key
draws, the Diffie-Hellman agreement, the encodings and signature checks, the Kyber encapsulation
draw and decapsulation, the key derivation, the check of the two accounts, the check of an existing
session, and the error values that the parties raise.

A model that fixes the carrier types `t : Types` and the operations `o : Ops t` has two cores.
`aliceCore` is the part of Alice's step that starts at her first Diffie-Hellman agreement. It takes
the result of the Kyber encapsulation as an argument, because that result is a draw. `bobCore` is
Bob's part, from the check of the base key to the derivation. Both return the key material that
they passed to the derivation, with the keys. The cores stop at the first error. `aliceCore` also
returns `AliceExit`, the last random call that the code of Alice's side reached: none, the
generation of her base key, or the Kyber encapsulation.

The file imports only the abstract model, and no extraction.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

/-- The carrier types of the model: curve25519 public and private keys, Kyber public and secret
keys, byte strings, Kyber ciphertexts, signatures, derived keys, errors, addresses, prekey IDs,
message versions, session records, and the fields of Bob's message that the steps read only
through the check of an existing session. -/
structure Types where
  /-- Curve25519 public keys. -/
  Pub : Type
  /-- Curve25519 private keys. -/
  Priv : Type
  /-- Kyber public keys. -/
  PK : Type
  /-- Kyber secret keys. -/
  SK : Type
  /-- Byte strings: serializations, Diffie-Hellman outputs and Kyber secrets. -/
  Bytes : Type
  /-- Kyber ciphertexts. -/
  CT : Type
  /-- Signatures. -/
  Sig : Type
  /-- Derived keys. -/
  Key : Type
  /-- Protocol errors. -/
  Err : Type
  /-- Addresses of the two parties. -/
  Addr : Type
  /-- Prekey IDs. -/
  Id : Type
  /-- Message versions. -/
  Ver : Type
  /-- Session records. -/
  Record : Type
  /-- The registration ID, the embedded message and the serialized bytes of Alice's message, which
  the check of an existing session may read. -/
  Tail : Type

/-- A curve25519 key pair: the public key and the private key. -/
abbrev EC (t : Types) := t.Pub × t.Priv

/-- A Kyber key pair: the public key and the secret key. -/
abbrev PQ (t : Types) := t.PK × t.SK

/-- The answer of a primitive: a value of `α`, or the error that the primitive returned. -/
abbrev Ans (t : Types) (α : Type) := Except t.Err α

/-- The keys of a handshake: the root key, the chain key with its chain index, and the key of the
post-quantum ratchet. -/
structure Keys (t : Types) where
  /-- The root key. -/
  root : t.Key
  /-- The chain key. -/
  chain : t.Key
  /-- The index of the chain key. -/
  index : Nat
  /-- The key of the post-quantum ratchet. -/
  pqr : t.Key

/-- Bob's bundle: his identity key, his signed prekey with its ID and signature, his Kyber prekey
with its ID and signature, and his one-time prekey with its ID. The key and the ID of the one-time
prekey are independent fields. -/
structure Bundle (t : Types) where
  /-- Bob's identity key. -/
  identity : t.Pub
  /-- Bob's signed prekey. -/
  signed : t.Pub
  /-- The ID of the signed prekey. -/
  signedId : t.Id
  /-- The signature of the signed prekey. -/
  signedSig : t.Sig
  /-- Bob's Kyber prekey. -/
  kyber : t.PK
  /-- The ID of the Kyber prekey. -/
  kyberId : t.Id
  /-- The signature of the Kyber prekey. -/
  kyberSig : t.Sig
  /-- Bob's one-time prekey, if the bundle has one. -/
  one : Option t.Pub
  /-- The ID of the one-time prekey, if the bundle names one. -/
  oneId : Option t.Id

/-- Alice's message to Bob: its version, the IDs of the one-time and signed prekeys, the Kyber
payload (the ID of the Kyber prekey with its ciphertext, if the message has one), her base key and
her identity key, and the remaining fields. -/
structure Wire (t : Types) where
  /-- The version of the message. -/
  version : t.Ver
  /-- The ID of the one-time prekey, if the message names one. -/
  oneId : Option t.Id
  /-- The ID of the signed prekey. -/
  signedId : t.Id
  /-- The Kyber payload: the ID of the Kyber prekey and the ciphertext, if the message has one. -/
  payload : Option (t.Id × t.CT)
  /-- Alice's base key. -/
  base : t.Pub
  /-- Alice's identity key. -/
  identity : t.Pub
  /-- The remaining fields of the message. -/
  tail : t.Tail

/-- The parameters of Alice's handshake. -/
structure AParams (t : Types) where
  /-- Alice's identity key pair. -/
  identity : EC t
  /-- Alice's base key pair. -/
  base : EC t
  /-- Bob's identity key. -/
  remote : t.Pub
  /-- Bob's signed prekey. -/
  signed : t.Pub
  /-- Bob's one-time prekey, if any. -/
  one : Option t.Pub
  /-- Bob's ratchet key. -/
  ratchet : t.Pub
  /-- Bob's Kyber prekey. -/
  kyber : t.PK
  /-- Whether the two identity keys belong to one account. -/
  sameAccount : Bool

/-- The parameters of Bob's handshake. -/
structure BParams (t : Types) where
  /-- Bob's identity key pair. -/
  identity : EC t
  /-- Bob's signed prekey pair. -/
  signed : EC t
  /-- Bob's one-time prekey pair, if any. -/
  one : Option (EC t)
  /-- Bob's Kyber prekey pair. -/
  kyber : PQ t
  /-- Alice's identity key. -/
  remote : t.Pub
  /-- Alice's base key. -/
  base : t.Pub
  /-- The Kyber ciphertext of Alice's message. -/
  ct : t.CT
  /-- Whether the two identity keys belong to one account. -/
  sameAccount : Bool

/-- The primitives and constants of the model. The fields `ecKeys` and `pqKeys` draw key pairs. The
fields `sign` and `aliceDraw` draw from the caller's coins: `sign` returns the signature or the
error, and `aliceDraw` returns Alice's base key pair and the Kyber encapsulation to a Kyber public
key, each as an answer. The other primitives are deterministic. The last three error values serve
the stores of the honest run on an ID that they do not hold. A store of another model supplies its
own errors. -/
structure Ops (t : Types) where
  /-- Draw a curve25519 key pair. -/
  ecKeys : ProbComp (EC t)
  /-- Draw a Kyber key pair. -/
  pqKeys : ProbComp (PQ t)
  /-- The Diffie-Hellman agreement of a private key with a public key. -/
  agree : t.Priv → t.Pub → Ans t t.Bytes
  /-- Whether a public key is canonical. -/
  canonical : t.Pub → Bool
  /-- The serialization of a curve25519 public key. -/
  encodeEC : t.Pub → t.Bytes
  /-- The serialization of a Kyber public key. -/
  encodePQ : t.PK → t.Bytes
  /-- Sign a message with a private key. -/
  sign : t.Priv → t.Bytes → ProbComp (Ans t t.Sig)
  /-- Whether a signature verifies. -/
  verify : t.Pub → t.Bytes → t.Sig → Bool
  /-- Draw Alice's base key pair and the Kyber encapsulation to a public key, in this order. -/
  aliceDraw : t.PK → ProbComp (Ans t (EC t) × Ans t (t.Bytes × t.CT))
  /-- The Kyber decapsulation. -/
  decaps : t.SK → t.CT → Ans t t.Bytes
  /-- The key derivation, on the three or four Diffie-Hellman outputs and the Kyber secret. -/
  derive : t.Bytes → t.Bytes → t.Bytes → Option t.Bytes → t.Bytes → Ans t (Keys t)
  /-- The check of whether two identity keys and addresses belong to one account. -/
  account : t.Pub → t.Addr → t.Pub → t.Addr → Ans t Bool
  /-- The check of an existing session against a message, with the record that it returns. -/
  reuse : Wire t → t.Record → Ans t Bool × t.Record
  /-- The fresh session record. -/
  fresh : t.Record
  /-- A test on a message version. Bob's step stops with the error `oldVersion` when it reaches
  this test and the test is `true`. The code's instance tests equality with one constant, the
  message version of the protocol before Kyber. -/
  preKyber : t.Ver → Bool
  /-- The error for an untrusted identity at an address. -/
  untrusted : t.Addr → t.Err
  /-- The error for a bad signature. -/
  badSignature : t.Err
  /-- The error for a base key that is not canonical. -/
  badBase : t.Err
  /-- The error that Bob's step raises when it reaches the test `preKyber` and the test is `true`
  on the message version. -/
  oldVersion : t.Err
  /-- The error for a message without the ID of a Kyber prekey. -/
  missingKyberId : t.Err
  /-- The error for a message without a Kyber ciphertext. -/
  missingCiphertext : t.Err
  /-- The error of the honest signed-prekey store on another ID. -/
  unknownSigned : t.Err
  /-- The error of the honest Kyber-prekey store on another ID. -/
  unknownKyber : t.Err
  /-- The error of the honest one-time-prekey store on another ID. -/
  unknownOne : t.Err

variable {t : Types}

/-- The key material that the two parties pass to the derivation: the three or four
Diffie-Hellman outputs and the Kyber secret. -/
abbrev KM (t : Types) := Protocols.Models.PQXDH.KeyMaterial t.Bytes t.Bytes

/-- The last random call that the code of Alice's side reached: none, the generation of her base
key, or the Kyber encapsulation. It holds no generator data. -/
inductive AliceExit where
  /-- No random call was reached. -/
  | start
  /-- The generation of the base key was reached, and the encapsulation was not. -/
  | generated
  /-- The Kyber encapsulation was reached. -/
  | encapsulated
  deriving DecidableEq

/-- An optional value as an answer: the value, or the given error. -/
def orError {ε α : Type} (e : ε) : Option α → Except ε α
  | some a => .ok a
  | none => .error e

/-- Alice's core, from her first agreement on, after the generation of her base key. It runs the
three or four agreements, takes the result `enc` of the Kyber encapsulation, and derives the keys.
It returns the keys, the ciphertext and the key material, or the first error, with the last random
call that it reached: `generated` if an agreement failed, and `encapsulated` otherwise. -/
def aliceCore (o : Ops t) (p : AParams t) (enc : Ans t (t.Bytes × t.CT)) :
    Ans t (Keys t × t.CT × KM t) × AliceExit :=
  (show ExceptT t.Err (StateM AliceExit) (Keys t × t.CT × KM t) from do
    let d₁ ← liftExcept (o.agree p.identity.2 p.signed)
    let d₂ ← liftExcept (o.agree p.base.2 p.remote)
    let d₃ ← liftExcept (o.agree p.base.2 p.signed)
    let d₄ ← p.one.mapM fun k => liftExcept (o.agree p.base.2 k)
    set AliceExit.encapsulated
    let (ss, ct) ← liftExcept enc
    let keys ← liftExcept (o.derive d₁ d₂ d₃ d₄ ss)
    pure (keys, ct, (d₁, d₂, d₃, d₄, ss))).run .generated

/-- Bob's core. It checks that the base key is canonical, runs the three or four agreements and the
decapsulation, and derives the keys. It returns the keys and the key material, or the first
error. -/
def bobCore (o : Ops t) (p : BParams t) : Ans t (Keys t × KM t) := do
  unless o.canonical p.base do throw o.badBase
  let d₁ ← o.agree p.signed.2 p.remote
  let d₂ ← o.agree p.identity.2 p.base
  let d₃ ← o.agree p.signed.2 p.base
  let d₄ ← p.one.mapM fun k => o.agree k.2 p.base
  let ss ← o.decaps p.kyber.2 p.ct
  let keys ← o.derive d₁ d₂ d₃ d₄ ss
  pure (keys, (d₁, d₂, d₃, d₄, ss))

end

end Protocols.Models.PQXDHGen

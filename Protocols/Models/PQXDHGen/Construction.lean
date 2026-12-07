/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Basic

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

end

end Protocols.Models.PQXDHGen

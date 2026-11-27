/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.Models.PQXDH.UAKE.Defs
import Protocols.Models.PQXDHGen.Caller

/-!
# A PQXDH model with fallible primitives as a unilaterally authenticated key exchange

`uakeInitiator` is the three-round UAKE scheme of `Protocols/Models/PQXDH/UAKE/Defs.lean`, built on
the operations `Ops t` of `Protocols/Models/PQXDHGen/Core.lean` in place of the abstract
primitives. As in that file, Bob is the authenticated party `T`, who speaks first with his
bundle and last with a confirmation message, and Alice is the party `U`. The synthetic AEAD, the
identifiers of the prekeys and the message type are those of the abstract model, and the exposed
key is the root key. The synthetic encryption key is the chain key, and the confirmation key is the
key of the post-quantum ratchet.

The parties run the cores of the previous files. Alice takes her base key pair and the Kyber
encapsulation from one draw of `Ops.aliceDraw`, runs `aliceCore` through `uakeExchangeA`, and
keeps the associated data and the key material in her state once she has sent her message. Bob
selects his one-time prekey by the identifier in Alice's message, runs `bobCore` through
`uakeExchangeB`, and keeps the associated data and the key material in his state once he has
accepted. A step that returns an error rejects. The states `AState` and `BState` hold these data,
so that the original-key partnering of `Protocols/Models/PQXDHGen/Partnering.lean` can read them.

Alice draws on each attempt that passes the three checks of the bundle: the identity key and the
two signatures. A rejected attempt keeps no generator state, so a later attempt draws again.
-/

open OracleSpec OracleComp AKE AKE.UAKE

namespace Protocols.Models.PQXDHGen

noncomputable section

variable {t : Types}

/-- The kind of Bob's Kyber prekey: a one-time prekey that he draws for each session, or a
last-resort prekey that he draws once. -/
inductive KyberPrekeyKind where
  /-- A one-time Kyber prekey. -/
  | oneTime
  /-- A last-resort Kyber prekey. -/
  | lastResort

/-- Bob's long-term state: his identity key pair, his signed prekey pair with its signature, and
his last-resort Kyber prekey pair with its signature. -/
structure LongBob (t : Types) where
  /-- Bob's identity key pair. -/
  ik : EC t
  /-- Bob's signed prekey pair. -/
  sp : EC t
  /-- The signature of the signed prekey. -/
  sig : Ans t t.Sig
  /-- Bob's last-resort Kyber prekey pair. -/
  last : PQ t
  /-- The signature of the last-resort Kyber prekey. -/
  lastSig : Ans t t.Sig

/-- Bob's state for one session: his identity key pair, his signed prekey pair, his one-time
prekey pair if the session has one, and his Kyber prekey pair. -/
structure LiveBob (t : Types) where
  /-- Bob's identity key pair. -/
  ik : EC t
  /-- Bob's signed prekey pair. -/
  sp : EC t
  /-- Bob's one-time prekey pair, if the session has one. -/
  one : Option (EC t)
  /-- Bob's Kyber prekey pair. -/
  pq : PQ t

/-- Alice's state. She has her identity key pair, the identity key of Bob that she pins, and her
message. After she sends her message she also has her view, the associated data of her message and
the key material of her handshake. After she accepts she has the same data without the message. -/
inductive AState (t : Types) (Msg : Type) where
  /-- Alice has not received Bob's bundle. -/
  | start (ik : EC t) (pin : t.Pub) (msg : Msg)
  /-- Alice has sent her message. -/
  | sent (v : AView t) (ad : t.Pub × t.Pub × t.PK) (km : KM t) (msg : Msg)
  /-- Alice has accepted Bob's confirmation. -/
  | done (v : AView t) (ad : t.Pub × t.Pub × t.PK) (km : KM t)

/-- Bob's state. He is dead if his long-term signatures are errors, waiting for Alice's message
with his keys for the session, or he has accepted her message, with his view, the associated data
and the key material. -/
inductive BState (t : Types) where
  /-- Bob has no valid bundle. -/
  | dead
  /-- Bob has sent his bundle. -/
  | awaiting (p : LiveBob t)
  /-- Bob has accepted Alice's message. -/
  | done (v : BView t) (ad : t.Pub × t.Pub × t.PK) (km : KM t)

variable {Msg C IdC IdK : Type}

/-- Alice's exchange on Bob's bundle `b`, with the results `g` and `e` of her draw of the base key
pair and the encapsulation: the view of her handshake and the key material, or the first error. -/
def uakeExchangeA (o : Ops t) (ik : EC t)
    (b : Protocols.Models.PQXDH.PreKeyBundle t.Pub t.PK t.Sig IdC IdK)
    (g : Ans t (EC t)) (e : Ans t (t.Bytes × t.CT)) : Ans t (AView t × KM t) := do
  let ek ← g
  let p : AParams t := ⟨ik, ek, b.ikB, b.spkB.1, b.opkB.map Prod.fst,
    b.spkB.1, b.pqpkB.1, false⟩
  let (k, ct, km) ← (aliceCore o p e).1
  pure (⟨p, k, ct⟩, km)

/-- Bob's exchange on the keys `ik`, `ek` and ciphertext `ct` of Alice's message and the three
identifiers that it names. It returns `none` if an identifier does not match Bob's keys or if
`bobCore` returns an error. Otherwise it returns the view of his handshake and the key material. -/
def uakeExchangeB [DecidableEq IdC] [DecidableEq IdK]
    (o : Ops t) (idEC : t.Pub → IdC) (idKEM : t.PK → IdK) (p : LiveBob t)
    (ik ek : t.Pub) (ct : t.CT) (signedId : IdC) (kyberId : IdK)
    (oneId : Option IdC) : Option (BView t × KM t) := do
  if signedId ≠ idEC p.sp.1 ∨ kyberId ≠ idKEM p.pq.1 then none else
    let op ← match oneId, p.one with
      | none, _ => some none
      | some i, some k => if idEC k.1 = i then some (some k) else none
      | some _, none => none
    let rp : BParams t := ⟨p.ik, p.sp, op, p.pq, ik, ek, ct, false⟩
    let (k, km) ← (bobCore o rp).toOption
    pure (⟨rp, k⟩, km)

/-- The three-round UAKE scheme in which Bob is the authenticated party. The setup draws the long
term keys of Alice and Bob and Bob's signatures. Alice rejects a bundle for another identity key
than the one that she pins, a bundle with a signature that does not verify, and a handshake that
returns an error. She draws her base key pair and the Kyber encapsulation once for the attempt, and
sends her message with the confirmation flag `false`. Bob rejects a message with an identifier that
does not match his keys, a handshake that returns an error, and a ciphertext that does not decrypt.
Otherwise he sends a confirmation with the key of the post-quantum ratchet and accepts. Both
parties expose the root key after completion. -/
def uakeInitiator [DecidableEq t.Pub] [DecidableEq Msg]
    [DecidableEq IdC] [DecidableEq IdK]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (idEC : t.Pub → IdC) (idKEM : t.PK → IdK) (msg : Msg)
    (hasOPK : Bool) (kind : KyberPrekeyKind) :
    UAKE.Scheme ProbComp t.Key (EC t × t.Pub × Msg) (LongBob t)
      (Protocols.Models.PQXDH.Message t.Pub t.PK t.CT t.Sig C IdC IdK) where
  rounds := 3
  setup := do
    let a ← o.ecKeys
    let b ← o.ecKeys
    let sp ← o.ecKeys
    let σ ← o.sign b.2 (o.encodeEC sp.1)
    let pq ← o.pqKeys
    let τ ← o.sign b.2 (o.encodePQ pq.1)
    return ((a, b.1, msg), ⟨b, sp, σ, pq, τ⟩)
  U := {
    State := AState t Msg
    init := fun (ik, pin, m) => pure (.waitForMsg (.start ik pin m))
    step := fun st w => do
      match st, w with
      | .start ik pin m, .bundle b =>
        if b.ikB ≠ pin then return .reject
        unless o.verify b.ikB (o.encodeEC b.spkB.1) b.spkSigB do return .reject
        unless o.verify b.ikB (o.encodePQ b.pqpkB.1) b.pqpkSigB do return .reject
        let (g, e) ← o.aliceDraw b.pqpkB.1
        let .ok (v, km) := uakeExchangeA o ik b g e | return .reject
        let ad := (ik.1, b.ikB, b.pqpkB.1)
        let body ← ae.encrypt v.keys.chain ad m
        return .acceptAndSend (.sent v ad km m)
          (.initial ⟨ik.1, v.params.base.1, v.ct, b.spkB.2, b.pqpkB.2,
            b.opkB.map Prod.snd, body⟩) false
      | .sent v ad km m, .confirmation body =>
        if ae.decrypt v.keys.pqr ad body = some m then return .complete (.done v ad km)
        return .reject
      | _, _ => return .reject
    output := fun st => pure (match st with
      | .done v _ _ => some (some v.keys.root)
      | _ => none) }
  T := {
    State := BState t
    init := fun idn => do
      let .ok σ := idn.sig | return .waitForMsg .dead
      let op ← if hasOPK then some <$> o.ecKeys else pure none
      let (pq, sig) ← match kind with
        | .lastResort => pure (idn.last, idn.lastSig)
        | .oneTime => do
          let k ← o.pqKeys
          let s ← o.sign idn.ik.2 (o.encodePQ k.1)
          pure (k, s)
      let .ok τ := sig | return .waitForMsg .dead
      let p : LiveBob t := ⟨idn.ik, idn.sp, op, pq⟩
      return .speakFirst (.awaiting p) (.bundle
        ⟨idn.ik.1, (idn.sp.1, idEC idn.sp.1), σ, (pq.1, idKEM pq.1), τ,
          op.map fun k => (k.1, idEC k.1)⟩)
    step := fun st w => do
      match st, w with
      | .awaiting p, .initial m =>
        let some (v, km) := uakeExchangeB o idEC idKEM p m.ikA m.ekA m.ct
          m.idSPK m.idPQPK m.idOPK | return .reject
        let ad := (m.ikA, p.ik.1, p.pq.1)
        let some m₀ := ae.decrypt v.keys.chain ad m.ctxt | return .reject
        let conf ← ae.encrypt v.keys.pqr ad m₀
        return .acceptAndSend (.done v ad km) (.confirmation conf) true
      | _, _ => return .reject
    output := fun st => pure (match st with
      | .done v _ _ => some (some v.keys.root)
      | _ => none) }

end

end Protocols.Models.PQXDHGen

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest
import Protocols.ToVCVio.CryptoFoundations.AEAD

/-!
# A PQXDH model with fallible primitives: the first message

After the handshake of `honestRun` in `Protocols/Models/PQXDHGen/Honest.lean`, Alice sends Bob a
first message. She encrypts the plaintext `m` with an AEAD scheme `ae`, under a key that she takes
from her handshake keys by the function `key`, with associated data built from her view. Bob
decrypts the ciphertext under the key that he takes from his handshake keys by the same function,
with associated data built from his view. The scheme `ae` is abstract: its plaintexts are `Msg`,
its keys `κ`, its associated data the triple of two curve25519 public keys and a Kyber public key,
and its ciphertexts `C`.

The associated data of Alice, `aliceAD a`, is the triple of her identity public key, Bob's identity
key and Bob's Kyber prekey, as her view records them. The associated data of Bob, `bobAD b`, is the
triple of Alice's identity key, his identity public key and the public half of his Kyber prekey
pair, as his view records them. Correctness of the scheme `ae` applies when the two parties use the
same associated data. The equation `aliceAD a = bobAD b` for the two views of a successful honest
run is not a premise of `pqxdh_correct`.

`firstMessage ae key m a b` encrypts `m` from the view `a` of Alice and decrypts the ciphertext
from the view `b` of Bob. It returns Alice's view, and Bob's view with the decrypted message if
decryption returns a message. `honestFirstMessageRun` runs `honestRun` and then `firstMessage` on
the two views that it returns, and returns `none` if the handshake returns `none`.
`firstMessageDelivered m` is the event that the run returned both views, that Bob decrypted `m`,
that the two views hold the same keys, and that the chain index is `0`.

`honestFirstMessageSendRun` is the sender's half of the same experiment. It repeats the handshake
of `honestRun` up to the step of Alice: Bob signs his signed prekey, draws and signs a Kyber key
pair, and publishes the bundle, and Alice runs `aliceStepDraw`. It then encrypts `m` from Alice's
view and returns that view and the ciphertext. It returns `none` if a signature or Alice's step
returned an error. It does not run Bob's step. So it is a different experiment from the delivery
run, with the same prefix up to Alice's view.

`honest_firstMessageSent` says that the sender's run returns a view and a ciphertext with
probability `1`. Its premises are only those of Alice's path: the predicates `PqKeysShape`,
`AliceDrawValid`, `SignValid`, `AgreeSymm` and `DeriveReturns`, the validity of the four key pairs
that Alice's path uses, and the forward account check. It does not take `PubCanonical`,
`FreshNoReuse`, the version check or the reverse account check, which are premises of Bob's step,
and it takes no correctness of the scheme `ae`.

`pqxdh_correct` says that Bob decrypts Alice's first message to the plaintext, with the same keys
and the chain index `0`, with probability at least `1 - δ`. It takes the premises of `honest_joint`
and the perfect correctness of `ae`, so a ciphertext that encryption returns decrypts to its
plaintext under every key and associated data. It adds no premise on Bob's decapsulation. The
statement is about correctness of the first message. It does not say that the first message is
secure, and it says nothing about the cipher of production.

The proofs of `honest_firstMessageSent` and `pqxdh_correct` are deferred. This file states them.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

variable {t : Types} {Msg κ C : Type}

/-- The associated data of Alice's first message: her identity public key, Bob's identity key and
Bob's Kyber prekey, as her view records them. -/
def aliceAD (a : AView t) : t.Pub × t.Pub × t.PK :=
  (a.params.identity.1, a.params.remote, a.params.kyber)

/-- The associated data that Bob builds to decrypt the first message: Alice's identity key, his
identity public key and the public half of his Kyber prekey pair, as his view records them. -/
def bobAD (b : BView t) : t.Pub × t.Pub × t.PK :=
  (b.params.remote, b.params.identity.1, b.params.kyber.1)

/-- The first message from the views `a` of Alice and `b` of Bob. Alice encrypts `m` under the key
of her handshake with her associated data, and Bob decrypts the ciphertext under the key of his
handshake with his associated data. The result is Alice's view, and Bob's view with the decrypted
message if decryption returns a message. -/
def firstMessage (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (m : Msg) (a : AView t) (b : BView t) :
    ProbComp (AView t × Option (BView t × Msg)) := do
  let body ← ae.encrypt (key a.keys) (aliceAD a) m
  return (a, (ae.decrypt (key b.keys) (bobAD b) body).map fun m' => (b, m'))

/-- One honest run of the two callers followed by the first message. The result is `none` if the
handshake returns `none`, and otherwise the result of `firstMessage` on the two views. -/
def honestFirstMessageRun (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (c : Inputs t) (m : Msg) :
    ProbComp (Option (AView t × Option (BView t × Msg))) :=
  honestRun o c >>= fun
    | none => pure none
    | some (a, b) => some <$> firstMessage ae key m a b

/-- The delivery event of the first message `m`: the run returned both views, Bob decrypted `m`,
the two views hold the same keys, and the chain index is `0`. -/
def firstMessageDelivered (m : Msg) : Option (AView t × Option (BView t × Msg)) → Prop
  | some (a, some (b, m')) => m' = m ∧ a.keys = b.keys ∧ b.keys.index = 0
  | _ => False

/-- The sender's half of the first message. It repeats the handshake of `honestRun` up to Alice's
step, encrypts `m` from her view and returns the view and the ciphertext. It returns `none` if a
signature or Alice's step returned an error. It does not run Bob's step. -/
def honestFirstMessageSendRun (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (c : Inputs t) (m : Msg) :
    ProbComp (Option (AView t × C)) := do
  let .ok σ₁ ← o.sign c.ikB.2 (o.encodeEC c.spk.1) | return none
  let pq ← o.pqKeys
  let .ok σ₂ ← o.sign c.ikB.2 (o.encodePQ pq.1) | return none
  let b : Bundle t := ⟨c.ikB.1, c.spk.1, c.signedId, σ₁, pq.1, c.kyberId, σ₂,
    c.opk.map Prod.fst, c.opk.map fun _ => c.oneId⟩
  let .ok av ← aliceStepDraw o c.a c.b (.ok true) (.ok c.ikA) (.ok none) b | return none
  let body ← ae.encrypt (key av.keys) (aliceAD av) m
  return some (av, body)

/-- Under the premises of Alice's path, the sender's run returns a view and a ciphertext with
probability `1`. The premises are the five predicates on the primitives that Alice's path uses,
the validity of the key pairs `ikA`, `ikB`, `spk` and the optional one-time prekey pair, and the
forward account check. The statement takes no premise on the scheme `ae`. -/
theorem honest_firstMessageSent (o : Ops t) (c : Inputs t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hDerive : DeriveReturns o good)
    (hikA : valid c.ikA) (hikB : valid c.ikB) (hspk : valid c.spk)
    (hopk : ∀ k ∈ c.opk, valid k)
    (hAcct : ∃ b, o.account c.ikA.1 c.a c.ikB.1 c.b = .ok b)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (key : Keys t → κ) (m : Msg) :
    Pr{let x ← honestFirstMessageSendRun o ae key c m}[x.isSome = true] = 1 := by
  sorry

/-- Correctness of the first message. Under the premises of `honest_joint`, with a perfectly
correct scheme `ae` and the `δ`-correctness of the Kyber operations, Bob decrypts the first
message to the plaintext `m`, with the same keys as Alice and the chain index `0`, with
probability at least `1 - δ`. -/
theorem pqxdh_correct [DecidableEq Msg] [SampleableType κ] (o : Ops t) (c : Inputs t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c)
    (ae : AEAD.Scheme ProbComp Msg κ (t.Pub × t.Pub × t.PK) C)
    (hAead : AEAD.PerfectlyCorrect ae) (key : Keys t → κ) (m : Msg)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestFirstMessageRun o ae key c m}[firstMessageDelivered m x] := by
  sorry

end

end Protocols.Models.PQXDHGen

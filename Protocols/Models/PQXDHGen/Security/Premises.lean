/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness.FirstMessage
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget
import Protocols.ToVCVio.CryptoFoundations.JointSignatureAlg

/-!
# Requirements, distributions and games for the UAKE bounds

The premises of the UAKE bounds are of three kinds.

**Requirements** are propositions about the primitives `o`, with no probability and no adversary:
- `EcKeysValid`: every drawn curve25519 key pair is valid;
- `AgreeGood`: whenever an agreement with a valid private key succeeds, it returns a good value;
- `AgreeErrorPublic`: whether an agreement with a valid private key succeeds depends only on the
  public key;
- `SignReturns`: signing with a valid key pair always returns a signature;
- `DecapsGood`: whenever a decapsulation with a drawn Kyber key succeeds, it returns a good secret;
- `EncodeSeparated`: at drawn keys, the serializations of curve25519 and Kyber public keys are
  injective and have disjoint images.

**Statistical premises** bound a distribution of `o`:
- `AliceAgreeUnpredictable o valid ε`, for the Diffie-Hellman bound: for any valid key pair and any
  fixed value, Alice's fresh base key produces that agreement value with probability at most `ε`;
- the point-mass bound on each drawn Kyber public key, for the post-quantum bound: `o.pqKeys` draws
  any given public key with probability at most `εpk`;
- `KemDeltaCorrect o δ` with a finite `δ`, for the post-quantum bound: `δ` bounds the correctness
  error of the Kyber operations.

**Computational premises** appear only as advantages of named reductions on the right-hand side of
a bound, never as hypotheses. The games are:
- **`sigOf o` in the joint unforgeability game of `JointSignatureAlg.lean`.** `sigOf o` is the
  signature scheme of `o`; an error signature never verifies.
- **`GenODH`, a one-sided oracle Diffie-Hellman game on `o.derive`.** It draws a curve25519 key
  pair `b`. The derivation oracle evaluates templates whose slots are good literals or agreements
  with `b`. It returns `err` on any error and `refused` on the challenge input. The challenge
  oracle draws Alice's base key pair and encapsulation with `o.aliceDraw` and returns the public
  key, the ciphertext, the Kyber secret, and either the derived keys or keys from `keysDist`. A
  challenge call is used up only by a successful answer: a failed draw, agreement, or derivation
  leaves the oracle available. The game outputs `false` in both worlds when the challenge input was
  evaluated before the challenge.
- **`GenINDCCA`, IND-CCA of the Kyber operations with Alice's base key pair handed out.** The
  challenge comes from `o.aliceDraw` on the game's key. The decapsulation oracle returns `refused`
  on the challenge ciphertext. The first challenge call consumes the one-shot flag even if
  `o.aliceDraw` fails, which is harmless, because the reductions call the challenge oracle only on
  the game's own drawn key.
- **`GenPRF`, pseudorandomness of `o.derive` keyed by its last input `enc k` for a uniform `k`.**
  The oracle returns `none` if any slot of the input is not good.

Both `GenODH` and `GenINDCCA` draw Alice's challenge through `o.aliceDraw` on purpose, so their
advantages are not plain oracle Diffie-Hellman or plain KEM IND-CCA advantages on independent draws,
and `AliceDrawSplits` in `Correctness/KeyAgreement.lean` is the bridge to the notions with split
draws.

**Bundles.** `ModelReqs` collects the ten requirements that both bounds share: the requirements
above other than `DecapsGood`, and `PqKeysShape`, `AliceDrawValid`, `AgreeSymm`, `DeriveReturns`
and `FreshNoReuse` of `Correctness/KeyAgreement.lean`. `DHReqs` extends it with `DecapsGood` and
`AliceAgreeUnpredictable`. `PQReqs` extends it with the premises of the post-quantum bound: a bound
on the probability of each drawn Kyber public key, `KemDeltaCorrect` with a finite `δ`, good
encodings, and a fresh-input function.

`keysDist` draws three independent uniform keys with chain index `0`, and `ssDist enc` draws
`enc k` for a uniform `k`.

`aliceEligible` is the conjunction of the public checks of Alice's step. The lemma
`aliceStep_ok_iff_eligible` in `Hops.lean` states its characterization under the requirements.
Suppose that Alice's identity key pair is valid, and that the Kyber key of the bundle is the public
half of a Kyber key pair of the right shape. Then an eligible step returns a view on every draw of
`o.aliceDraw`, and an ineligible step returns an error on every draw. Neither direction is claimed
for other Kyber keys, where the actual result of `aliceTry` on Alice's draw decides her step.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- Every curve25519 key pair that `o` draws is valid. -/
def EcKeysValid (o : Ops t) (valid : EC t → Prop) : Prop := ∀ k ∈ support o.ecKeys, valid k

/-- Whenever an agreement with a valid private key succeeds, it returns a good value. -/
def AgreeGood (o : Ops t) (valid : EC t → Prop) (good : t.Bytes → Prop) : Prop :=
  ∀ (x : EC t) (Y : t.Pub) (d : t.Bytes), valid x → o.agree x.2 Y = .ok d → good d

/-- For any two valid key pairs, agreement with a public key `Y` succeeds for one if and only if
it succeeds for the other. -/
def AgreeErrorPublic (o : Ops t) (valid : EC t → Prop) : Prop :=
  ∀ (x y : EC t) (Y : t.Pub), valid x → valid y →
    ((o.agree x.2 Y).isOk ↔ (o.agree y.2 Y).isOk)

/-- Signing with a valid key pair always returns a signature. -/
def SignReturns (o : Ops t) (valid : EC t → Prop) : Prop :=
  ∀ k, valid k → ∀ m, ∀ z ∈ support (o.sign k.2 m), ∃ σ, z = .ok σ

/-- At drawn keys, the serializations of curve25519 and Kyber public keys are injective, and
no serialization of one kind equals a serialization of the other kind. -/
def EncodeSeparated (o : Ops t) : Prop :=
  (∀ k ∈ support o.ecKeys, ∀ X, o.encodeEC X = o.encodeEC k.1 → X = k.1) ∧
  (∀ k ∈ support o.pqKeys, ∀ pk, o.encodePQ pk = o.encodePQ k.1 → pk = k.1) ∧
  (∀ k ∈ support o.ecKeys, ∀ pk, o.encodePQ pk ≠ o.encodeEC k.1) ∧
  (∀ k ∈ support o.pqKeys, ∀ X, o.encodeEC X ≠ o.encodePQ k.1)

/-- On every ciphertext, whenever decapsulation with the secret key of a drawn Kyber key pair
succeeds, it returns a good secret. -/
def DecapsGood (o : Ops t) (good : t.Bytes → Prop) : Prop :=
  ∀ k ∈ support o.pqKeys, ∀ ct ss, o.decaps k.2 ct = .ok ss → good ss

/-- For every Kyber public key, every valid key pair `b` and every value `d`, the probability
that Alice's draw returns a base key pair whose agreement with `b.1` is `d` is at most `ε`. -/
def AliceAgreeUnpredictable (o : Ops t) (valid : EC t → Prop) (ε : ℝ) : Prop :=
  ∀ (pk : t.PK) (b : EC t), valid b → ∀ d : t.Bytes,
    (Pr{let z ← o.aliceDraw pk}[∃ a, z.1 = .ok a ∧ o.agree a.2 b.1 = .ok d]).toReal ≤ ε

/-- Three independent uniform keys with chain index `0`. -/
def keysDist (t : Types) [SampleableType t.Key] : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let c ← $ᵗ t.Key
  let p ← $ᵗ t.Key
  pure ⟨r, c, 0, p⟩

/-- The encoding `enc k` of a uniform `k`. -/
def ssDist {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) : ProbComp t.Bytes :=
  enc <$> ($ᵗ κ)

/-- The signature scheme of `o`: key generation draws a curve25519 key pair, signing runs
`o.sign`, and a signature verifies when it is a value that `o.verify` accepts. -/
def sigOf (o : Ops t) : SignatureAlg ProbComp t.Bytes t.Pub t.Priv (Ans t t.Sig) where
  keygen := o.ecKeys
  sign _ sk m := o.sign sk m
  verify pk m σ := pure (match σ with
    | .ok s => o.verify pk m s
    | .error _ => false)

/-- The public checks of Alice's step on `B`: the trusted identity, both signatures, the
account check, and the agreements of her identity private key with Bob's identity key, signed
prekey and one-time prekey. -/
def aliceEligible [DecidableEq t.Pub] (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg)
    (B : Bundle t) : Bool :=
  decide (B.identity = uk.pin) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
    o.verify B.identity (o.encodePQ B.kyber) B.kyberSig &&
    (o.account uk.ik.1 prm.a B.identity prm.b).isOk && (o.agree uk.ik.2 B.signed).isOk &&
    (o.agree uk.ik.2 B.identity).isOk && B.one.all fun y => (o.agree uk.ik.2 y).isOk

/-- The Diffie-Hellman part of a derivation input: three values and an optional fourth. -/
abbrev GIn (t : Types) := t.Bytes × t.Bytes × t.Bytes × Option t.Bytes

/-- Every slot of a Diffie-Hellman part is good. -/
def goodIn (good : t.Bytes → Prop) (x : GIn t) : Prop :=
  good x.1 ∧ good x.2.1 ∧ good x.2.2.1 ∧ ∀ d ∈ x.2.2.2, good d

/-- The requirements on `o` that both UAKE bounds share. -/
structure ModelReqs (o : Ops t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop) : Prop where
  /-- Every drawn curve25519 key pair is valid. -/
  ecValid : EcKeysValid o valid
  /-- Every drawn Kyber key pair has the shape `shape`. -/
  pqShape : PqKeysShape o shape
  /-- On a Kyber key pair of shape `shape`, every draw of Alice returns a valid base key pair, a
  good secret and a ciphertext of shape `cipher`. -/
  aliceDrawValid : AliceDrawValid o valid shape good cipher
  /-- On two valid key pairs, the two agreements return the same good value. -/
  agreeSymm : AgreeSymm o valid good
  /-- A successful agreement with a valid private key returns a good value. -/
  agreeGood : AgreeGood o valid good
  /-- Whether an agreement with a valid private key succeeds depends only on the public key. -/
  agreeErrorPublic : AgreeErrorPublic o valid
  /-- On good inputs, the key derivation returns keys with the chain index `0`. -/
  deriveReturns : DeriveReturns o good
  /-- Signing with a valid key pair always returns a signature. -/
  signReturns : SignReturns o valid
  /-- The check of an existing session against the fresh record returns `false` and the fresh
  record. -/
  freshNoReuse : FreshNoReuse o
  /-- At drawn keys, the serializations of public keys are injective and the two kinds are
  disjoint. -/
  encodeSeparated : EncodeSeparated o

/-- The requirements of the Diffie-Hellman bound: the shared requirements, `DecapsGood`, and the
bound `εdh` of `AliceAgreeUnpredictable`. -/
structure DHReqs (o : Ops t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop) (εdh : ℝ) : Prop
    extends ModelReqs o valid shape good cipher where
  /-- A successful decapsulation with a drawn Kyber key returns a good secret. -/
  decapsGood : DecapsGood o good
  /-- Alice's fresh base key produces any fixed agreement value with probability at most
  `εdh`. -/
  agreeUnpredictable : AliceAgreeUnpredictable o valid εdh

/-- The requirements of the post-quantum bound: the shared requirements, the bound `εpk` on the
probability of each drawn Kyber public key, the correctness error `δ ≠ ⊤` of the Kyber
operations, good encodings `enc k`, and a fresh-input function `freshIn` for the budget `β`. -/
structure PQReqs (o : Ops t) {κ : Type} (enc : κ → t.Bytes)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εpk : ℝ) (δ : ℝ≥0∞) (β : AKE.UAKE.Budget)
    (freshIn : List (GIn t) → GIn t) : Prop
    extends ModelReqs o valid shape good cipher where
  /-- Each Kyber public key is drawn with probability at most `εpk`. -/
  pkUnpredictable : ∀ pk, (Pr{let y ← (Prod.fst <$> o.pqKeys)}[y = pk]).toReal ≤ εpk
  /-- `δ` bounds the correctness error of the Kyber operations. -/
  kemDeltaCorrect : KemDeltaCorrect o δ
  /-- The correctness error `δ` is finite. -/
  deltaNeTop : δ ≠ ⊤
  /-- Every encoding `enc k` is good. -/
  encGood : ∀ k : κ, good (enc k)
  /-- On every list of at most `β.ch.steps + β.po.steps + 1` inputs, `freshIn` returns a good
  input outside the list. -/
  freshInGood : ∀ L : List (GIn t), L.length ≤ β.ch.steps + β.po.steps + 1 →
    goodIn good (freshIn L) ∧ freshIn L ∉ L

/-- The number of Kyber keys that Alice's accepted bundle can carry: the openings of the
challenge stage for one-time keys, and `1` for a last-resort key. -/
def mult (kind : PrekeyKind) (β : AKE.UAKE.Budget) : ℕ :=
  match kind with
  | .oneTime => β.ch.opens
  | .lastResort => 1

/-- The collision term: `(β.ch.opens ^ 2 + β.po.opens) * εpk` for one-time keys, and `0` for a
last-resort key. -/
def collTerm (kind : PrekeyKind) (β : AKE.UAKE.Budget) (εpk : ℝ) : ℝ :=
  match kind with
  | .oneTime => ((β.ch.opens : ℝ) ^ 2 + β.po.opens) * εpk
  | .lastResort => 0

/-- Challenge-stage KEM guessing cap allowed by `β` for prekey kind `kind`
(`β.ch.opens` for `.oneTime`, `1` for `.lastResort`). -/
abbrev _root_.AKE.UAKE.Budget.numKemKeys (β : AKE.UAKE.Budget) (kind : PrekeyKind) : ℕ :=
  mult kind β

/-- Cross-stage KEM public-key collision bound allowed by `β` for prekey kind `kind`
(`(β.ch.opens² + β.po.opens) · ε_kemPub` for `.oneTime`, `0` for `.lastResort`). -/
abbrev _root_.AKE.UAKE.Budget.kemCollisionTerm (β : AKE.UAKE.Budget) (kind : PrekeyKind)
    (ε_kemPub : ℝ) : ℝ :=
  collTerm kind β ε_kemPub

/-- Total responder delivery steps allowed by `β` across both stages
(`β.ch.steps + β.po.steps`). -/
abbrev _root_.AKE.UAKE.Budget.totalRespSteps (β : AKE.UAKE.Budget) : ℕ :=
  β.ch.steps + β.po.steps

/-- The answer of the decapsulation oracle: refused on the challenge ciphertext, or the
decapsulation. -/
inductive GDecOut (t : Types)
  | refused
  | ans (r : Ans t t.Bytes)

/-- The oracles of `GenINDCCA`: uniform sampling, decapsulation, and the challenge. -/
abbrev GCCASpec (t : Types) :=
  unifSpec + ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))

/-- An adversary in `GenINDCCA`: from the Kyber public key, it outputs a bit. -/
structure GenCCAAdversary (_o : Ops t) where
  /-- The adversary's computation. -/
  run : t.PK → OracleComp (GCCASpec t) Bool

/-- The state of `GenINDCCA`: the challenge ciphertext, and whether the challenge was asked. -/
structure GCCAState (t : Types) where
  /-- The challenge ciphertext, once answered. -/
  chal : Option t.CT
  /-- Whether the challenge oracle was called. -/
  used : Bool

/-- The oracles of `GenINDCCA` for the key pair `(pk, sk)` and the world `real`. -/
def gccaImpl [DecidableEq t.CT] (o : Ops t) {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)
    (pk : t.PK) (sk : t.SK) (real : Bool) :
    QueryImpl ((t.CT →ₒ GDecOut t) + (Unit →ₒ Option (EC t × t.CT × t.Bytes)))
      (StateT (GCCAState t) ProbComp) :=
  (show QueryImpl (t.CT →ₒ GDecOut t) (StateT (GCCAState t) ProbComp) from fun ct => do
    let st ← get
    pure (if st.chal = some ct then .refused else .ans (o.decaps sk ct))) +
  (show QueryImpl (Unit →ₒ Option (EC t × t.CT × t.Bytes)) (StateT (GCCAState t) ProbComp)
    from fun _ => do
    let st ← get
    if st.used then pure none else do
      set { st with used := true }
      let (g, e) ← (o.aliceDraw pk : ProbComp _)
      match g, e with
      | .ok a, .ok (ss, ct) => do
          let k ← ((if real then pure ss else ssDist enc) : ProbComp t.Bytes)
          modify fun s => { s with chal := some ct }
          pure (some (a, ct, k))
      | _, _ => pure none)

/-- The experiment of `GenINDCCA` in the world `real`. -/
def GenINDCCAExp [DecidableEq t.CT] (o : Ops t) {κ : Type} [SampleableType κ]
    (enc : κ → t.Bytes) (A : GenCCAAdversary o) (real : Bool) : ProbComp Bool := do
  let (pk, sk) ← o.pqKeys
  (simulateQ (AEAD.withUnif (gccaImpl o enc pk sk real)) (A.run pk)).run' ⟨none, false⟩

/-- The advantage in `GenINDCCA`: the distance between the two worlds. -/
def genCCAAdvantage [DecidableEq t.CT] {o : Ops t} {κ : Type} [SampleableType κ]
    (enc : κ → t.Bytes) (A : GenCCAAdversary o) : ℝ :=
  |(Pr{let b ← GenINDCCAExp o enc A true}[b = true]).toReal -
    (Pr{let b ← GenINDCCAExp o enc A false}[b = true]).toReal|

/-- The oracles of `GenPRF`: uniform sampling and the derivation on a Diffie-Hellman part. -/
abbrev GPRFSpec (t : Types) := unifSpec + (GIn t →ₒ Option (Keys t))

/-- An adversary in `GenPRF`. -/
structure GenPRFAdversary (_o : Ops t) where
  /-- The adversary's computation. -/
  run : OracleComp (GPRFSpec t) Bool

open Classical in
/-- The oracle of `GenPRF` for the key `k` and the world `real`. Returns `none` if any slot of
the input is not good. The real world derives with `enc k`. The ideal world answers from a table
that draws from `keysDist` on each new input. -/
def gprfImpl [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t) (good : t.Bytes → Prop)
    {κ : Type} (enc : κ → t.Bytes) (k : κ) (real : Bool) :
    QueryImpl (GIn t →ₒ Option (Keys t)) (StateT (List (GIn t × Keys t)) ProbComp) :=
  fun x => do
    if goodIn good x then
      if real then pure (o.derive x.1 x.2.1 x.2.2.1 x.2.2.2 (enc k)).toOption
      else do
        let table ← get
        match table.lookup x with
        | some y => pure (some y)
        | none => do
            let y ← (keysDist t : ProbComp (Keys t))
            set (table ++ [(x, y)])
            pure (some y)
    else pure none

/-- The experiment of `GenPRF` in the world `real`. -/
def GenPRFExp [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t) (good : t.Bytes → Prop)
    {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (A : GenPRFAdversary o) (real : Bool) :
    ProbComp Bool := do
  let k ← $ᵗ κ
  (simulateQ (AEAD.withUnif (gprfImpl o good enc k real)) A.run).run' []

/-- The advantage in `GenPRF`: the distance between the two worlds. -/
def genPRFAdvantage [DecidableEq t.Bytes] [SampleableType t.Key] {o : Ops t}
    (good : t.Bytes → Prop) {κ : Type} [SampleableType κ] (enc : κ → t.Bytes)
    (A : GenPRFAdversary o) : ℝ :=
  |(Pr{let b ← GenPRFExp o good enc A true}[b = true]).toReal -
    (Pr{let b ← GenPRFExp o good enc A false}[b = true]).toReal|

/-- A slot of a `GenODH` template: a literal value, or the agreement of the game's private key
with a public key. -/
inductive GSlot (t : Types)
  | lit (v : t.Bytes)
  | agreeB (Y : t.Pub)

/-- A `GenODH` template: four Diffie-Hellman slots and a Kyber secret. -/
structure GTemplate (t : Types) where
  /-- The first slot. -/
  d₁ : GSlot t
  /-- The second slot. -/
  d₂ : GSlot t
  /-- The third slot. -/
  d₃ : GSlot t
  /-- The optional fourth slot. -/
  d₄ : Option (GSlot t)
  /-- The Kyber secret. -/
  ss : t.Bytes

/-- A `GenODH` challenge: a Kyber public key for the draw, Alice's first Diffie-Hellman value,
the public key of the second agreement, and the optional public key of the fourth. The third
value is the agreement of the drawn base key with the game's public key. -/
structure GChallenge (t : Types) where
  /-- The Kyber public key of the draw. -/
  pk : t.PK
  /-- The first Diffie-Hellman value. -/
  d₁ : t.Bytes
  /-- The public key of the second agreement. -/
  y₂ : t.Pub
  /-- The public key of the fourth agreement, if any. -/
  y₄ : Option t.Pub

/-- The answer of the derivation oracle: an error, a refusal, or the keys. -/
inductive GODHOut (t : Types)
  | err
  | refused
  | ok (k : Keys t)

/-- The answer of the challenge oracle: the drawn base public key, the ciphertext, the Kyber
secret and the keys. -/
structure GChalOut (t : Types) where
  /-- The drawn base public key. -/
  apub : t.Pub
  /-- The Kyber ciphertext. -/
  ct : t.CT
  /-- The Kyber secret. -/
  ss : t.Bytes
  /-- The real or random keys. -/
  keys : Keys t

/-- The oracles of `GenODH`: uniform sampling, derivation, and the challenge. -/
abbrev GODHSpec (t : Types) :=
  unifSpec + ((GTemplate t →ₒ GODHOut t) + (GChallenge t →ₒ Option (GChalOut t)))

/-- An adversary in `GenODH`: from the game's public key, it outputs a bit. -/
structure GenODHAdversary (_o : Ops t) where
  /-- The adversary's computation. -/
  run : t.Pub → OracleComp (GODHSpec t) Bool

/-- The state of `GenODH`: the inputs evaluated before the challenge, the challenge input, and
whether it was evaluated before the challenge. -/
structure GODHState (t : Types) where
  /-- The inputs evaluated before the challenge. -/
  log : List (KM t)
  /-- The challenge input, once answered. -/
  chal : Option (KM t)
  /-- Whether the challenge input is in `log`. -/
  hit : Bool

open Classical in
/-- The oracles of `GenODH` for the key pair `b` and the world `real`. -/
def godhImpl [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t) (good : t.Bytes → Prop)
    (b : EC t) (real : Bool) :
    QueryImpl ((GTemplate t →ₒ GODHOut t) + (GChallenge t →ₒ Option (GChalOut t)))
      (StateT (GODHState t) ProbComp) :=
  let slot : GSlot t → Option t.Bytes := fun
    | .lit v => if good v then some v else none
    | .agreeB Y => (o.agree b.2 Y).toOption
  (show QueryImpl (GTemplate t →ₒ GODHOut t) (StateT (GODHState t) ProbComp) from fun T => do
    let st ← get
    let inp? : Option (KM t) := do
      let d₁ ← slot T.d₁
      let d₂ ← slot T.d₂
      let d₃ ← slot T.d₃
      let d₄ ← T.d₄.mapM slot
      if good T.ss then some (d₁, d₂, d₃, d₄, T.ss) else none
    match inp? with
    | none => pure .err
    | some inp =>
        if st.chal = some inp then pure .refused
        else do
          if st.chal.isNone then set { st with log := st.log ++ [inp] }
          match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
          | .ok k => pure (.ok k)
          | .error _ => pure .err) +
  (show QueryImpl (GChallenge t →ₒ Option (GChalOut t)) (StateT (GODHState t) ProbComp)
    from fun c => do
    let st ← get
    if st.chal.isSome then pure none
    else do
      let (g, e) ← (o.aliceDraw c.pk : ProbComp _)
      match g, e with
      | .ok a, .ok (ss, ct) =>
          let inp? : Option (KM t) := do
            let d₁ ← if good c.d₁ then some c.d₁ else none
            let d₂ ← (o.agree a.2 c.y₂).toOption
            let d₃ ← (o.agree a.2 b.1).toOption
            let d₄ ← c.y₄.mapM fun Y => (o.agree a.2 Y).toOption
            some (d₁, d₂, d₃, d₄, ss)
          match inp? with
          | none => pure none
          | some inp =>
              match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
              | .error _ => pure none
              | .ok kr => do
                  let keys ← ((if real then pure kr else keysDist t) : ProbComp (Keys t))
                  set { st with chal := some inp, hit := decide (inp ∈ st.log) }
                  pure (some ⟨a.1, ct, ss, keys⟩)
      | _, _ => pure none)

/-- The experiment of `GenODH` in the world `real`. It outputs `false` when the challenge input
was evaluated before the challenge. -/
def GenODHExp [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t) (good : t.Bytes → Prop)
    (A : GenODHAdversary o) (real : Bool) : ProbComp Bool := do
  let b ← o.ecKeys
  let (out, st) ← (simulateQ (AEAD.withUnif (godhImpl o good b real)) (A.run b.1)).run
    ⟨[], none, false⟩
  pure (out && !st.hit)

/-- The advantage in `GenODH`: the distance between the two worlds. -/
def genODHAdvantage [DecidableEq t.Bytes] [SampleableType t.Key] {o : Ops t}
    (good : t.Bytes → Prop) (A : GenODHAdversary o) : ℝ :=
  |(Pr{let b ← GenODHExp o good A true}[b = true]).toReal -
    (Pr{let b ← GenODHExp o good A false}[b = true]).toReal|

/-- Preferred spelling for `PQReqs`: the KEM-route requirements (the route's signature reduction
is classical). -/
abbrev KEMReqs := @PQReqs

attribute [deprecated KEMReqs (since := "2026-12-29")] PQReqs

end

end Protocols.Models.PQXDHGen.UAKE

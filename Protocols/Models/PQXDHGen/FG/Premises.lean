/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Clean
import Protocols.Models.PQXDHGen.Security.Premises
import Protocols.ToVCVio.CryptoFoundations.KEMBinding

/-!
# Premises and standard-model ODH games for FG key indistinguishability

This file defines the requirement bundles and standard-model interactive Diffie–Hellman
games used by the Fiedler–Günther model theorems (`pqxdh_fg_secure_kem` and
`pqxdh_fg_secure_classic`):

* `DHNormSpec`: characterises agreement-equivalence normalisation `dhNorm : t.Pub → DHNorm`
  using `.toOption` so operational error variants never pollute partnering, plus injectivity
  on canonical public keys.
* `EcPubUnpredictable`: point-mass bound on normalised Diffie–Hellman public keys drawn by
  `o.ecKeys` and `o.aliceDraw`.
* `FGModelReqs`: extends `UAKE.ModelReqs` with `PubCanonical`, `DHNormSpec`, `DecapsGood`,
  `EcPubUnpredictable`, and `aliceDrawSuccess` (handling arbitrary submitted KEM keys).
* `FGThm52Reqs` (Theorem 5.2 shape, authentic KEM keys): extends `FGModelReqs` with
  `pkUnpredictable`, finite average-case `KemDeltaCorrect`, `encGood`, and `encInj` over
  explicit key space `κ` and encoding `enc : κ → t.Bytes`.
* `FGThm51Reqs` (Theorem 5.1 shape, classical hybrid): extends `FGThm52Reqs` with
  `AliceAgreeUnpredictable`.
* `FGSetting`: bundles the carrier types, instances, counts, operations, parameters, and
  primitive predicates of one model instance; `FGKemAssumptions` and `FGHybridAssumptions` restate
  `FGThm52Reqs` and `FGThm51Reqs` over it, and `KemKeygenFactor` records a factorisation of KEM
  key generation through explicit randomness.
* `genLeakBindAdvantage`: specialises the indexed `n`-user `KEMBinding.leakBindAdvantage` (a
  local generalization of the fixed-two-key `LEAK` game of Fiedler–Günther Fig. 5) to
  `o.pqKeys` and `o.decaps`.
* `GenSlotODHExp` / `genSlotODHAdvantage`: one-sided interactive ODH game on the real KDF
  `o.derive` with slot selector `DHSlotKind` (`.dh2` with signing oracle on `ik_B` for
  single-key reuse in `cleanELT`, `.dh3` matching `UAKE.GenODH`, and `.dh4` for `cleanEE`).
* `GenODH2Exp` / `genODH2Advantage`: two-sided interactive ODH game on `o.derive` for
  `d₁ = agree(a, b)` (`cleanLTSS`), with optional signing oracle on `a` (`withSignA`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.FG

noncomputable section

variable {t : Types}

/-- Agreement-equivalence specification of `dhNorm : t.Pub → DHNorm`. Using `.toOption` in
`agree_eq_of_norm` ensures operational error variants do not distinguish partnering classes. -/
structure DHNormSpec (o : Ops t) (valid : EC t → Prop) {DHNorm : Type}
    (dhNorm : t.Pub → DHNorm) : Prop where
  agree_eq_of_norm : ∀ x Y Z, valid x → dhNorm Y = dhNorm Z →
    (o.agree x.2 Y).toOption = (o.agree x.2 Z).toOption
  norm_eq_of_agree_ok : ∀ x Y Z d, valid x →
    o.agree x.2 Y = .ok d → o.agree x.2 Z = .ok d → dhNorm Y = dhNorm Z
  inj_canonical : ∀ Y Z, o.canonical Y = true → o.canonical Z = true →
    dhNorm Y = dhNorm Z → Y = Z

/-- Point-mass bound `ε_ecpk` on normalised Diffie–Hellman public keys drawn by `o.ecKeys`
and by the ephemeral key draw of `o.aliceDraw pk` for any `pk`. -/
structure EcPubUnpredictable (o : Ops t) {DHNorm : Type}
    (dhNorm : t.Pub → DHNorm) (ε_ecpk : ℝ) : Prop where
  ecKeys_le : ∀ Y : DHNorm, (Pr{let k ← o.ecKeys}[dhNorm k.1 = Y]).toReal ≤ ε_ecpk
  aliceDraw_le : ∀ (pk : t.PK) (Y : DHNorm),
    (Pr{let z ← o.aliceDraw pk}[∃ a, z.1 = .ok a ∧ dhNorm a.1 = Y]).toReal ≤ ε_ecpk

/-- Shared model requirements for the Fiedler–Günther theorems, extending `UAKE.ModelReqs`
with `PubCanonical`, `DHNormSpec`, `DecapsGood`, `EcPubUnpredictable`, and
`aliceDrawSuccess` (which covers arbitrary submitted KEM keys, not only shaped ones). -/
structure FGModelReqs (o : Ops t) {DHNorm : Type}
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (dhNorm : t.Pub → DHNorm) (ε_ecpk : ℝ) : Prop
    extends UAKE.ModelReqs o valid shape good cipher where
  pubCanonical : PubCanonical o valid
  dhNormSpec : DHNormSpec o valid dhNorm
  decapsGood : UAKE.DecapsGood o good
  ecPubUnpredictable : EcPubUnpredictable o dhNorm ε_ecpk
  aliceDrawSuccess : ∀ pk, ∀ z ∈ support (o.aliceDraw pk),
    ∀ a ss ct, z = (.ok a, .ok (ss, ct)) → valid a ∧ good ss

/-- Model requirements for the Theorem 5.2 shape (`pqxdh_fg_secure_kem`): adds KEM
public-key unpredictability, finite average-case `KemDeltaCorrect`, and an injective good
encoding `enc : κ → t.Bytes`. No Diffie–Hellman unpredictability premise is assumed. -/
structure FGThm52Reqs (o : Ops t) {DHNorm κ : Type} (enc : κ → t.Bytes)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (dhNorm : t.Pub → DHNorm) (ε_ecpk ε_pk : ℝ) (δ : ℝ≥0∞) : Prop
    extends FGModelReqs o valid shape good cipher dhNorm ε_ecpk where
  pkUnpredictable : ∀ pk, (Pr{let y ← (Prod.fst <$> o.pqKeys)}[y = pk]).toReal ≤ ε_pk
  kemDeltaCorrect : KemDeltaCorrect o δ
  deltaNeTop : δ ≠ ⊤
  encGood : ∀ k : κ, good (enc k)
  encInj : Function.Injective enc

/-- Model requirements for the Theorem 5.1 shape (`pqxdh_fg_secure_classic`): extends
`FGThm52Reqs` with `AliceAgreeUnpredictable`. -/
structure FGThm51Reqs (o : Ops t) {DHNorm κ : Type} (enc : κ → t.Bytes)
    (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (dhNorm : t.Pub → DHNorm) (ε_ecpk ε_pk ε_dh : ℝ) (δ : ℝ≥0∞) : Prop
    extends FGThm52Reqs o enc valid shape good cipher dhNorm ε_ecpk ε_pk δ where
  agreeUnpredictable : UAKE.AliceAgreeUnpredictable o valid ε_dh

/-- Model-side setting of the multi-party PQXDH key-indistinguishability bounds: carrier types,
decidability and sampling instances, party and epoch counts, primitive operations, protocol
parameters, Diffie–Hellman normalisation, primitive domain predicates, and the encoding of KEM
shared secrets. -/
structure FGSetting where
  /-- Carrier types of the PQXDH model. -/
  t : Types
  /-- Type of normalised Diffie–Hellman public keys. -/
  DHNorm : Type
  /-- Finite type of raw KEM shared secrets (`κ`). -/
  KeySpace : Type
  [decPub : DecidableEq t.Pub]
  [decPK : DecidableEq t.PK]
  [decCT : DecidableEq t.CT]
  [decBytes : DecidableEq t.Bytes]
  [decKey : DecidableEq t.Key]
  [decDHNorm : DecidableEq DHNorm]
  [sampleKey : SampleableType t.Key]
  [sampleKeySpace : SampleableType KeySpace]
  [fintypeKeySpace : Fintype KeySpace]
  /-- Number of parties (`n_p`). -/
  numParties : ℕ
  /-- Number of semi-static key batches per party (`n_ss`). -/
  numEpochs : ℕ
  /-- Fallible primitive operations. -/
  ops : Ops t
  /-- Public multi-party protocol parameters (addresses, version, wire tail, prekey ID maps). -/
  params : FGModelParams t numParties
  /-- Agreement-equivalence normalisation of Diffie–Hellman public keys. -/
  dhNorm : t.Pub → DHNorm
  /-- Validity predicate on Curve25519 key pairs. -/
  validEC : EC t → Prop
  /-- Shape predicate on KEM key pairs. -/
  validPQ : PQ t → Prop
  /-- Well-formedness predicate on byte strings passed to key derivation. -/
  goodBytes : t.Bytes → Prop
  /-- Shape predicate on KEM ciphertexts. -/
  validCT : t.CT → Prop
  /-- Encoding of raw KEM shared secrets as byte strings. -/
  encodeSS : KeySpace → t.Bytes

/-- Adversary type of an `FGSetting`. -/
abbrev FGSetting.Adversary (S : FGSetting) :=
  FGAdversary S.t S.numParties S.numEpochs

/-- Assumptions of the authentic-KEM key-indistinguishability bound: valid keys,
agreement-equivalence normalisation, unpredictable normalised DH public keys (`ε_dhPub`) and KEM
public keys (`ε_kemPub`), a finite upper bound `δ_kem` on average-case KEM decapsulation error,
and an injective good shared-secret encoding. Assumes no Diffie–Hellman or signature hardness. -/
abbrev FGKemAssumptions (S : FGSetting) (ε_dhPub ε_kemPub : ℝ) (δ_kem : ℝ≥0∞) : Prop :=
  FGThm52Reqs S.ops S.encodeSS S.validEC S.validPQ S.goodBytes S.validCT S.dhNorm
    ε_dhPub ε_kemPub δ_kem

/-- Assumptions of the classical-hybrid key-indistinguishability bound: extends `FGKemAssumptions`
with an upper bound `ε_dhAgree` on the probability that Alice's fresh ephemeral DH key hits any
fixed agreement value (`FGThm51Reqs`). -/
abbrev FGHybridAssumptions (S : FGSetting) (ε_dhPub ε_kemPub ε_dhAgree : ℝ) (δ_kem : ℝ≥0∞) :
    Prop :=
  FGThm51Reqs S.ops S.encodeSS S.validEC S.validPQ S.goodBytes S.validCT S.dhNorm
    ε_dhPub ε_kemPub ε_dhAgree δ_kem

/-- Explicit key-generation randomness factorisation `S.ops.pqKeys = keygen <$> dist`, used to
upgrade the binding term from `LEAK-BIND-SS-{CT,PK}` to `LEAK+r-BIND-SS-{CT,PK}`. -/
structure KemKeygenFactor (S : FGSetting) where
  /-- Type of raw key-generation coins. -/
  Rand : Type
  /-- Distribution of key-generation coins. -/
  dist : ProbComp Rand
  /-- Deterministic KEM key-generation map. -/
  keygen : Rand → PQ S.t
  /-- `S.ops.pqKeys` equals `keygen` pushed forward along `dist`. -/
  factors : S.ops.pqKeys = keygen <$> dist

/-- Indexed `n`-user `LEAK-BIND-SS-{CT,PK}` advantage specialised to `o.pqKeys` and `o.decaps`.
The game (`KEMBinding.leakBindExp`) is a local generalization of the fixed-two-key `LEAK` game
of Fiedler–Günther Fig. 5: the adversary chooses both key indices, possibly equal. -/
def genLeakBindAdvantage [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    (o : Ops t) (n : ℕ) (A : KEMBinding.LeakAdversary t.PK t.SK t.CT n) : ℝ :=
  KEMBinding.leakBindAdvantage o.pqKeys (fun sk ct => (o.decaps sk ct).toOption) n A

/-! ### `GenSlotODH`: one-sided interactive ODH on `o.derive` with slot selector and optional
signing oracle -/

/-- Diffie–Hellman slot selector for one-sided interactive ODH on `o.derive`. -/
inductive DHSlotKind
  | dh2
  | dh3
  | dh4
  deriving DecidableEq

/-- Challenge query for `GenSlotODH`, indexed by the challenge Diffie–Hellman slot.
In slot `.dh2`, `d₁` is a `UAKE.GSlot t` so self-sessions (`u = v`) can place `.agreeB` in
slot 1 while `agree(ek_A, b)` occupies slot 2. -/
inductive SlotChallenge (t : Types) : DHSlotKind → Type
  | dh2 (pk : t.PK) (d₁ : UAKE.GSlot t) (y₃ : t.Pub) (y₄ : Option t.Pub) :
      SlotChallenge t .dh2
  | dh3 (c : UAKE.GChallenge t) : SlotChallenge t .dh3
  | dh4 (pk : t.PK) (d₁ : t.Bytes) (y₂ y₃ : t.Pub) : SlotChallenge t .dh4

/-- Oracle specification for `GenSlotODH`: uniform sampling, derivation, challenge, and
optional signing under `b`. -/
abbrev SlotSpec (t : Types) (s : DHSlotKind) :=
  unifSpec +
    ((UAKE.GTemplate t →ₒ UAKE.GODHOut t) +
      ((SlotChallenge t s →ₒ Option (UAKE.GChalOut t)) +
       (t.Bytes →ₒ Option (Ans t t.Sig))))

/-- Adversary for `GenSlotODH`. -/
structure GenSlotODHAdversary (_o : Ops t) (s : DHSlotKind) (_withSign : Bool) where
  run : t.Pub → OracleComp (SlotSpec t s) Bool

open Classical in
/-- Oracle implementation for `GenSlotODH`, preserving the pre-challenge log, `.refused`
semantics on exact challenge input, single successful challenge, and optional `o.sign b.2`
oracle when `withSign = true`. -/
def slotODHImpl [DecidableEq t.Bytes] [SampleableType t.Key]
    (s : DHSlotKind) (withSign : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (b : EC t) (real : Bool) :
    QueryImpl
      ((UAKE.GTemplate t →ₒ UAKE.GODHOut t) +
        ((SlotChallenge t s →ₒ Option (UAKE.GChalOut t)) +
         (t.Bytes →ₒ Option (Ans t t.Sig))))
      (StateT (UAKE.GODHState t) ProbComp) :=
  let evalSlot : UAKE.GSlot t → Option t.Bytes := fun
    | .lit v => if good v then some v else none
    | .agreeB Y => (o.agree b.2 Y).toOption
  let deriveImpl : QueryImpl (UAKE.GTemplate t →ₒ UAKE.GODHOut t)
      (StateT (UAKE.GODHState t) ProbComp) := fun T => do
    let st ← get
    let inp? : Option (KM t) := do
      let d₁ ← evalSlot T.d₁
      let d₂ ← evalSlot T.d₂
      let d₃ ← evalSlot T.d₃
      let d₄ ← T.d₄.mapM evalSlot
      if good T.ss then some (d₁, d₂, d₃, d₄, T.ss) else none
    match inp? with
    | none => pure .err
    | some inp =>
        if st.chal = some inp then pure .refused
        else do
          if st.chal.isNone then set { st with log := st.log ++ [inp] }
          match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
          | .ok k => pure (.ok k)
          | .error _ => pure .err
  let chalImpl : QueryImpl (SlotChallenge t s →ₒ Option (UAKE.GChalOut t))
      (StateT (UAKE.GODHState t) ProbComp) := fun c => do
    let st ← get
    if st.chal.isSome then pure none
    else do
      let pk : t.PK := match c with
        | .dh2 pk _ _ _ => pk
        | .dh3 gc => gc.pk
        | .dh4 pk _ _ _ => pk
      let (g, e) ← (o.aliceDraw pk : ProbComp _)
      match g, e with
      | .ok a, .ok (ss, ct) =>
          let inp? : Option (KM t) := match c with
            | .dh2 _ d₁s y₃ y₄ => do
                let d₁ ← evalSlot d₁s
                let d₂ ← (o.agree a.2 b.1).toOption
                let d₃ ← (o.agree a.2 y₃).toOption
                let d₄ ← y₄.mapM fun Y => (o.agree a.2 Y).toOption
                some (d₁, d₂, d₃, d₄, ss)
            | .dh3 gc => do
                let d₁ ← if good gc.d₁ then some gc.d₁ else none
                let d₂ ← (o.agree a.2 gc.y₂).toOption
                let d₃ ← (o.agree a.2 b.1).toOption
                let d₄ ← gc.y₄.mapM fun Y => (o.agree a.2 Y).toOption
                some (d₁, d₂, d₃, d₄, ss)
            | .dh4 _ d₁v y₂ y₃ => do
                let d₁ ← if good d₁v then some d₁v else none
                let d₂ ← (o.agree a.2 y₂).toOption
                let d₃ ← (o.agree a.2 y₃).toOption
                let d₄ ← (o.agree a.2 b.1).toOption
                some (d₁, d₂, d₃, some d₄, ss)
          match inp? with
          | none => pure none
          | some inp =>
              match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
              | .error _ => pure none
              | .ok kr => do
                  let keys ← ((if real then pure kr else UAKE.keysDist t) : ProbComp (Keys t))
                  set { st with chal := some inp, hit := decide (inp ∈ st.log) }
                  pure (some ⟨a.1, ct, ss, keys⟩)
      | _, _ => pure none
  let signImpl : QueryImpl (t.Bytes →ₒ Option (Ans t t.Sig))
      (StateT (UAKE.GODHState t) ProbComp) := fun m => do
    if withSign then
      let σ ← (o.sign b.2 m : ProbComp (Ans t t.Sig))
      pure (some σ)
    else
      pure none
  deriveImpl + (chalImpl + signImpl)

/-- Experiment for `GenSlotODH` in world `real`. Outputs `false` whenever the challenge
input was evaluated prior to the challenge call. -/
def GenSlotODHExp [DecidableEq t.Bytes] [SampleableType t.Key]
    (s : DHSlotKind) (withSign : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (A : GenSlotODHAdversary o s withSign) (real : Bool) : ProbComp Bool := do
  let b ← o.ecKeys
  let (out, st) ←
    (simulateQ (AEAD.withUnif (slotODHImpl s withSign o good b real)) (A.run b.1)).run
      ⟨[], none, false⟩
  pure (out && !st.hit)

/-- Advantage in `GenSlotODH`: absolute difference between the real and random worlds. -/
def genSlotODHAdvantage [DecidableEq t.Bytes] [SampleableType t.Key]
    (s : DHSlotKind) (withSign : Bool) {o : Ops t} (good : t.Bytes → Prop)
    (A : GenSlotODHAdversary o s withSign) : ℝ :=
  |(Pr{let b ← GenSlotODHExp s withSign o good A true}[b = true]).toReal -
    (Pr{let b ← GenSlotODHExp s withSign o good A false}[b = true]).toReal|

/-! ### `GenODH2`: two-sided interactive ODH on `o.derive` for `d₁ = agree(a, b)` -/

/-- A slot of a `GenODH2` derivation template: a good literal, agreement with `a`, agreement
with `b`, or the joint agreement `agree(a, b)`. -/
inductive G2Slot (t : Types)
  | lit (v : t.Bytes)
  | agreeA (Y : t.Pub)
  | agreeB (Y : t.Pub)
  | agreeAB

/-- Derivation template for `GenODH2`. -/
structure G2Template (t : Types) where
  d₁ : G2Slot t
  d₂ : G2Slot t
  d₃ : G2Slot t
  d₄ : Option (G2Slot t)
  ss : t.Bytes

/-- Challenge query for `GenODH2` (initiator `a`, responder semi-static key `b`). Draws
`(ek_A, (ss, ct)) ← o.aliceDraw pk`, setting `d₁ = agree(a, b)`, `d₂ = agree(ek_A, y₂)`,
`d₃ = agree(ek_A, b)`, and `d₄ = y₄.mapM (agree ek_A)`. -/
structure G2Challenge (t : Types) where
  pk : t.PK
  y₂ : t.Pub
  y₄ : Option t.Pub

/-- Oracle specification for `GenODH2`: uniform sampling, two-sided derivation, challenge,
and optional signing oracle under `a`. -/
abbrev GODH2Spec (t : Types) :=
  unifSpec +
    ((G2Template t →ₒ UAKE.GODHOut t) +
      ((G2Challenge t →ₒ Option (UAKE.GChalOut t)) +
       (t.Bytes →ₒ Option (Ans t t.Sig))))

/-- Adversary for `GenODH2`, receiving both challenge public keys `(a.1, b.1)`. -/
structure GenODH2Adversary (_o : Ops t) (_withSignA : Bool) where
  run : t.Pub → t.Pub → OracleComp (GODH2Spec t) Bool

open Classical in
/-- Oracle implementation for `GenODH2`. -/
def godh2Impl [DecidableEq t.Bytes] [SampleableType t.Key]
    (withSignA : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (a b : EC t) (real : Bool) :
    QueryImpl
      ((G2Template t →ₒ UAKE.GODHOut t) +
        ((G2Challenge t →ₒ Option (UAKE.GChalOut t)) +
         (t.Bytes →ₒ Option (Ans t t.Sig))))
      (StateT (UAKE.GODHState t) ProbComp) :=
  let evalSlot : G2Slot t → Option t.Bytes := fun
    | .lit v => if good v then some v else none
    | .agreeA Y => (o.agree a.2 Y).toOption
    | .agreeB Y => (o.agree b.2 Y).toOption
    | .agreeAB => (o.agree a.2 b.1).toOption
  let deriveImpl : QueryImpl (G2Template t →ₒ UAKE.GODHOut t)
      (StateT (UAKE.GODHState t) ProbComp) := fun T => do
    let st ← get
    let inp? : Option (KM t) := do
      let d₁ ← evalSlot T.d₁
      let d₂ ← evalSlot T.d₂
      let d₃ ← evalSlot T.d₃
      let d₄ ← T.d₄.mapM evalSlot
      if good T.ss then some (d₁, d₂, d₃, d₄, T.ss) else none
    match inp? with
    | none => pure .err
    | some inp =>
        if st.chal = some inp then pure .refused
        else do
          if st.chal.isNone then set { st with log := st.log ++ [inp] }
          match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
          | .ok k => pure (.ok k)
          | .error _ => pure .err
  let chalImpl : QueryImpl (G2Challenge t →ₒ Option (UAKE.GChalOut t))
      (StateT (UAKE.GODHState t) ProbComp) := fun c => do
    let st ← get
    if st.chal.isSome then pure none
    else do
      let (g, e) ← (o.aliceDraw c.pk : ProbComp _)
      match g, e with
      | .ok ek, .ok (ss, ct) =>
          let inp? : Option (KM t) := do
            let d₁ ← (o.agree a.2 b.1).toOption
            let d₂ ← (o.agree ek.2 c.y₂).toOption
            let d₃ ← (o.agree ek.2 b.1).toOption
            let d₄ ← c.y₄.mapM fun Y => (o.agree ek.2 Y).toOption
            some (d₁, d₂, d₃, d₄, ss)
          match inp? with
          | none => pure none
          | some inp =>
              match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
              | .error _ => pure none
              | .ok kr => do
                  let keys ← ((if real then pure kr else UAKE.keysDist t) : ProbComp (Keys t))
                  set { st with chal := some inp, hit := decide (inp ∈ st.log) }
                  pure (some ⟨ek.1, ct, ss, keys⟩)
      | _, _ => pure none
  let signImpl : QueryImpl (t.Bytes →ₒ Option (Ans t t.Sig))
      (StateT (UAKE.GODHState t) ProbComp) := fun m => do
    if withSignA then
      let σ ← (o.sign a.2 m : ProbComp (Ans t t.Sig))
      pure (some σ)
    else
      pure none
  deriveImpl + (chalImpl + signImpl)

/-- Experiment for `GenODH2` in world `real`. -/
def GenODH2Exp [DecidableEq t.Bytes] [SampleableType t.Key]
    (withSignA : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (A : GenODH2Adversary o withSignA) (real : Bool) : ProbComp Bool := do
  let a ← o.ecKeys
  let b ← o.ecKeys
  let (out, st) ←
    (simulateQ (AEAD.withUnif (godh2Impl withSignA o good a b real)) (A.run a.1 b.1)).run
      ⟨[], none, false⟩
  pure (out && !st.hit)

/-- Advantage in `GenODH2`: absolute difference between the real and random worlds. -/
def genODH2Advantage [DecidableEq t.Bytes] [SampleableType t.Key]
    (withSignA : Bool) {o : Ops t} (good : t.Bytes → Prop)
    (A : GenODH2Adversary o withSignA) : ℝ :=
  |(Pr{let b ← GenODH2Exp withSignA o good A true}[b = true]).toReal -
    (Pr{let b ← GenODH2Exp withSignA o good A false}[b = true]).toReal|

end

end Protocols.Models.PQXDHGen.FG

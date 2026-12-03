/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Caller
import Protocols.ToVCVio.CryptoFoundations.KEMCorrectness

/-!
# A PQXDH model with fallible primitives: the honest run

`honestRun` is one honest run of the two callers of `Protocols/Models/PQXDHGen/Caller.lean`.
Bob signs his signed prekey with his identity key, draws a Kyber key pair and signs it, and
publishes the bundle. Alice runs `aliceStepDraw` on the bundle, with the trust answer `true`, her
identity key pair and no stored session. Bob receives Alice's message, built from the bundle and
from her run, and runs `bobStep` with the trust answer `true`, the stores `honestStores` and the
fresh session record. The run returns the two views, or `none` if a signature, Alice's step or
Bob's step returned an error, or if Bob's step returned no keys.

The statements about the run take their premises as data, so a premise is a proposition of the
model, and the file declares no constant for it. The predicates `PqKeysShape`, `AliceDrawValid`,
`SignValid`, `AgreeSymm`, `PubCanonical`, `DecapsReturns`, `DeriveReturns` and `FreshNoReuse` say
what the primitives return on valid inputs. Each of them is independent of the others. `Honest`
says that the inputs are valid, that the message version is not the pre-Kyber version, and that
the two account checks return. `kemOf o` is the KEM scheme of the Kyber operations of `o`.
`KemDeltaCorrect o δ` says that `δ` bounds the correctness error of `kemOf o`, the missing success
mass of its correctness experiment, under the `ProbComp` runtime. `kemOf_deltaCorrect_iff` says that
this holds if and only if the experiment `kemOK` returns `true` with probability at least `1 - δ`.
The experiment draws a Kyber key pair and runs `aliceDraw` on its public key. It returns `true`
when both draws of `aliceDraw`, Alice's base key pair and the encapsulation, return values, and the
decapsulation of the ciphertext with the secret key returns the encapsulated secret.

`honest_returnsKeys` says that, under these premises, the run returns both views with probability
`1`. It needs a good decapsulation result on every ciphertext of the right shape, because Bob's
secret may differ from Alice's. `honest_joint` says that the two views hold the same keys, and that
the chain index is `0`, with probability at least `1 - δ`. It needs no premise on decapsulation,
because on the event that `KemDeltaCorrect` counts, Bob's decapsulation returns Alice's secret.

Two more predicates are not premises of these statements. `DeriveSpec o enc spec` says that the key
derivation is the function `spec` on the values that `enc` encodes. `AliceDrawSplits o keyDist
encDist` says that on every Kyber key pair that `o` draws, `aliceDraw` is the product of a
distribution of the base key pair and a distribution of the encapsulation.
`pqxdh_keyAgreement_correct` combines `honest_returnsKeys` and `honest_joint`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

variable {t : Types}

/-- The fixed inputs of the honest run: the key pairs of Alice's and Bob's identities, Bob's signed
prekey pair and his optional one-time prekey pair, the two addresses, the IDs of Bob's three
prekeys, the version of Alice's message, and the remaining fields of her message. -/
structure Inputs (t : Types) where
  /-- Alice's identity key pair. -/
  ikA : EC t
  /-- Bob's identity key pair. -/
  ikB : EC t
  /-- Bob's signed prekey pair. -/
  spk : EC t
  /-- Bob's one-time prekey pair, if he publishes one. -/
  opk : Option (EC t)
  /-- Alice's address. -/
  a : t.Addr
  /-- Bob's address. -/
  b : t.Addr
  /-- The ID of Bob's signed prekey. -/
  signedId : t.Id
  /-- The ID of Bob's Kyber prekey. -/
  kyberId : t.Id
  /-- The ID of Bob's one-time prekey. -/
  oneId : t.Id
  /-- The version of Alice's message. -/
  version : t.Ver
  /-- The remaining fields of Alice's message. -/
  tail : t.Tail

open Classical in
/-- Bob's honest stores for the inputs `c` and his Kyber key pair `pq`: his identity key pair, and
under each of the three IDs of `c` the matching key pair. On every other ID a store returns the
error of `o` for that kind of key. -/
def honestStores (o : Ops t) (c : Inputs t) (pq : PQ t) : Stores t where
  identity := .ok c.ikB
  signed i := if i = c.signedId then .ok c.spk else .error o.unknownSigned
  kyber i := if i = c.kyberId then .ok pq else .error o.unknownKyber
  one i := if i = c.oneId then orError o.unknownOne c.opk else .error o.unknownOne

/-- One honest run of the two callers. Bob signs his signed prekey, draws and signs a Kyber key
pair, and publishes the bundle. Alice runs `aliceStepDraw`, and Bob runs `bobStep` on the message
built from the bundle and from her view. The result is both views, and `none` if a signature, a
step or the Kyber payload returned an error, or if Bob's step returned no keys. -/
def honestRun (o : Ops t) (c : Inputs t) : ProbComp (Option (AView t × BView t)) := do
  let .ok σ₁ ← o.sign c.ikB.2 (o.encodeEC c.spk.1) | return none
  let pq ← o.pqKeys
  let .ok σ₂ ← o.sign c.ikB.2 (o.encodePQ pq.1) | return none
  let b : Bundle t := ⟨c.ikB.1, c.spk.1, c.signedId, σ₁, pq.1, c.kyberId, σ₂,
    c.opk.map Prod.fst, c.opk.map fun _ => c.oneId⟩
  let .ok av ← aliceStepDraw o c.a c.b (.ok true) (.ok c.ikA) (.ok none) b | return none
  let m : Wire t := ⟨c.version, b.oneId, b.signedId, some (b.kyberId, av.ct),
    av.params.base.1, c.ikA.1, c.tail⟩
  let .ok (some bv) := (bobStep o c.a c.b (.ok true) (honestStores o c pq) m o.fresh).1
    | return none
  return some (av, bv)

/-- The joint event of the honest run: both views were returned, they hold the same keys, and the
chain index is `0`. -/
def joint : Option (AView t × BView t) → Prop
  | some (a, b) => a.keys = b.keys ∧ b.keys.index = 0
  | none => False

open Classical in
/-- The Kyber experiment: draw a Kyber key pair, then Alice's base key pair and the encapsulation
to its public key, and decapsulate. The result is whether both draws returned values and the
decapsulation returned the encapsulated secret. -/
def kemOK (o : Ops t) : ProbComp Bool := do
  let pq ← o.pqKeys
  let (g, e) ← o.aliceDraw pq.1
  let .ok _ := g | return false
  let .ok (ss, ct) := e | return false
  let .ok ss' := o.decaps pq.2 ct | return false
  return decide (ss' = ss)

/-- The Kyber operations of `o` as a KEM scheme whose secrets and ciphertexts are answers. Key
generation draws a Kyber key pair. Encapsulation to `pk` runs `o.aliceDraw pk`. It returns the
ciphertext and the secret of the encapsulation if both draws of `aliceDraw` return values. If a
draw returns an error, encapsulation returns the error of the first such draw as both the
ciphertext and the secret. Decapsulation of a ciphertext that is a value returns the decapsulation
of `o` on it, and decapsulation of a ciphertext that is an error returns `none`. -/
def kemOf (o : Ops t) :
    KEMScheme ProbComp (Ans t t.Bytes) t.PK t.SK (Ans t t.CT) where
  keygen := o.pqKeys
  encaps pk := do
    let (g, e) ← o.aliceDraw pk
    return match g, e with
      | .ok _, .ok (ss, ct) => (.ok ct, .ok ss)
      | .error x, _ => (.error x, .error x)
      | .ok _, .error x => (.error x, .error x)
  decaps sk c := pure (match c with
    | .ok ct => some (o.decaps sk ct)
    | .error _ => none)

open Classical in
/-- The correctness experiment of `kemOf o` is the Kyber experiment `kemOK o`. -/
private theorem kemOf_correctnessExperiment_eq (o : Ops t) :
    (kemOf o).correctnessExperiment = kemOK o := by
  unfold KEMScheme.correctnessExperiment kemOK kemOf
  simp only [bind_assoc]
  refine bind_congr fun pq => ?_
  refine bind_congr fun z => ?_
  rcases z with ⟨g | x, e | ⟨ss, ct⟩⟩
  · simp
  · simp
  · simp
  · rcases hd : o.decaps pq.2 ct with d | ss'
    · simp [hd]
    · simp [hd]

open Classical in
/-- The probability that the correctness experiment of `kemOf o` returns `true` under the
`ProbComp` runtime is the probability that the Kyber experiment `kemOK o` returns `true`. -/
theorem kemOf_correctnessExperiment (o : Ops t) :
    ProbCompRuntime.probComp.evalDist (kemOf o).correctnessExperiment {true} =
      Pr{let b ← kemOK o}[b = true] := by
  rw [kemOf_correctnessExperiment_eq, prEvent_eq_evalDist_singleton]
  rfl

open Classical in
/-- The scheme `kemOf o` is `δ`-correct under the `ProbComp` runtime if and only if the Kyber
experiment `kemOK o` returns `true` with probability at least `1 - δ`. -/
theorem kemOf_deltaCorrect_iff (o : Ops t) (δ : ℝ≥0∞) :
    (kemOf o).deltaCorrect ProbCompRuntime.probComp δ ↔
      1 - δ ≤ Pr{let b ← kemOK o}[b = true] := by
  rw [KEMScheme.deltaCorrect, KEMScheme.correctnessError, kemOf_correctnessExperiment]
  exact tsub_le_iff_tsub_le

open Classical in
/-- `δ`-correctness of the Kyber operations: `δ` bounds the correctness error of the scheme
`kemOf o` under the `ProbComp` runtime. By `kemOf_deltaCorrect_iff`, this holds if and only if the
experiment `kemOK` returns `true` with probability at least `1 - δ`. -/
def KemDeltaCorrect (o : Ops t) (δ : ℝ≥0∞) : Prop :=
  (kemOf o).deltaCorrect ProbCompRuntime.probComp δ

/-- The inputs `c` are honest for the primitives `o` and the validity predicate `valid` of
curve25519 key pairs: the key pairs of `c` are valid, the message version is not the pre-Kyber
version, and both account checks return. -/
def Honest (o : Ops t) (valid : EC t → Prop) (c : Inputs t) : Prop :=
  valid c.ikA ∧ valid c.ikB ∧ valid c.spk ∧ (∀ k ∈ c.opk, valid k) ∧
  o.preKyber c.version = false ∧
  (∃ b, o.account c.ikA.1 c.a c.ikB.1 c.b = .ok b) ∧
  (∃ b, o.account c.ikB.1 c.b c.ikA.1 c.a = .ok b)

/-- Every Kyber key pair that `o` draws has the shape `shape`. -/
def PqKeysShape (o : Ops t) (shape : PQ t → Prop) : Prop :=
  ∀ k ∈ support o.pqKeys, shape k

/-- On a Kyber key pair of the right shape, every draw of `aliceDraw` returns a valid base key pair
and an encapsulation with a good secret and a ciphertext of the right shape. -/
def AliceDrawValid (o : Ops t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop) : Prop :=
  ∀ k, shape k → ∀ z ∈ support (o.aliceDraw k.1),
    ∃ ek ss ct, z = (.ok ek, .ok (ss, ct)) ∧ valid ek ∧ good ss ∧ cipher ct

/-- On a valid key pair, every draw of `sign` returns a signature that verifies. -/
def SignValid (o : Ops t) (valid : EC t → Prop) : Prop :=
  ∀ k, valid k → ∀ m, ∀ z ∈ support (o.sign k.2 m),
    ∃ σ, z = .ok σ ∧ o.verify k.1 m σ = true

/-- On two valid key pairs, the two agreements return the same good value. -/
def AgreeSymm (o : Ops t) (valid : EC t → Prop) (good : t.Bytes → Prop) : Prop :=
  ∀ x y, valid x → valid y → ∃ d, good d ∧
    o.agree x.2 y.1 = .ok d ∧ o.agree y.2 x.1 = .ok d

/-- The public key of a valid key pair is canonical. -/
def PubCanonical (o : Ops t) (valid : EC t → Prop) : Prop :=
  ∀ k, valid k → o.canonical k.1 = true

/-- On a Kyber key pair of the right shape and a ciphertext of the right shape, the decapsulation
returns a good secret. -/
def DecapsReturns (o : Ops t) (shape : PQ t → Prop)
    (cipher : t.CT → Prop) (good : t.Bytes → Prop) : Prop :=
  ∀ k ct, shape k → cipher ct → ∃ ss, o.decaps k.2 ct = .ok ss ∧ good ss

/-- On good inputs, the key derivation returns keys with the chain index `0`. -/
def DeriveReturns (o : Ops t) (good : t.Bytes → Prop) : Prop :=
  ∀ d₁ d₂ d₃ d₄ ss, good d₁ → good d₂ → good d₃ →
    (∀ d ∈ d₄, good d) → good ss →
    ∃ k, o.derive d₁ d₂ d₃ d₄ ss = .ok k ∧ k.index = 0

/-- The check of an existing session against the fresh record returns `false` and the fresh
record. -/
def FreshNoReuse (o : Ops t) : Prop :=
  ∀ m, o.reuse m o.fresh = (.ok false, o.fresh)

/-- The key derivation is the function `spec` on the values that `enc` encodes, with the chain
index `0`. -/
def DeriveSpec (o : Ops t) {κ : Type} (enc : κ → t.Bytes)
    (spec : κ → κ → κ → Option κ → κ → t.Key × t.Key × t.Key) : Prop :=
  ∀ d₁ d₂ d₃ d₄ ss,
    o.derive (enc d₁) (enc d₂) (enc d₃) (d₄.map enc) (enc ss) =
      .ok ⟨(spec d₁ d₂ d₃ d₄ ss).1, (spec d₁ d₂ d₃ d₄ ss).2.1,
            0, (spec d₁ d₂ d₃ d₄ ss).2.2⟩

/-- On every Kyber key pair that `o` draws, `aliceDraw` is the product of the distribution `keyDist`
of the base key pair and the distribution `encDist` of the encapsulation to the public key. -/
def AliceDrawSplits (o : Ops t) (keyDist : ProbComp (EC t))
    (encDist : t.PK → ProbComp (t.Bytes × t.CT)) : Prop :=
  ∀ k ∈ support o.pqKeys, o.aliceDraw k.1 =ᵈ
    (do
      let ek ← keyDist
      let sc ← encDist k.1
      pure (Except.ok ek, Except.ok sc))

/-- If, for every possible result `a` of `mx`, `r` is at most the probability that `f a` returns
`True`, then `r` is at most the probability that `mx >>= f` returns `True`. -/
private theorem le_prEvent_bind_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    {r : ℝ≥0∞} (h : ∀ a ∈ support mx, r ≤ prEvent (f a)) : r ≤ prEvent (mx >>= f) :=
  le_evalDist_bind_apply_of_support mx f (measurableSet_singleton True) h

/-- Under the requirements on agreement, canonical keys, derivation and the fresh record, on honest
inputs `c`, with signatures `σ₁` and `σ₂` that verify under Bob's identity key on the encodings of
the public key of his signed prekey and of the Kyber public key of `pq`, a valid base key pair
`ek`, a good secret `ss`, a ciphertext `ct`, and Bob's decapsulation of `ct` returning a good
secret `ss'`: Alice's step on the draws `ek` and `(ss, ct)` returns a view with the ciphertext `ct`
and the base key pair `ek`, and Bob's step on the message built from `ct` and the public key of
`ek` returns a view with chain index `0`. If `ss'` is `ss`, the two views hold the same keys. -/
private theorem honest_steps (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (good : t.Bytes → Prop) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (pq : PQ t) (σ₁ σ₂ : t.Sig)
    (hσ₁ : o.verify c.ikB.1 (o.encodeEC c.spk.1) σ₁ = true)
    (hσ₂ : o.verify c.ikB.1 (o.encodePQ pq.1) σ₂ = true)
    (ek : EC t) (hek : valid ek) (ss : t.Bytes) (hss : good ss) (ct : t.CT)
    (ss' : t.Bytes) (hss' : good ss') (hdec : o.decaps pq.2 ct = .ok ss') :
    ∃ (av : AView t) (bv : BView t),
      (aliceStep o c.a c.b (.ok true) (.ok c.ikA) (.ok none)
        ⟨c.ikB.1, c.spk.1, c.signedId, σ₁, pq.1, c.kyberId, σ₂, c.opk.map Prod.fst,
          c.opk.map fun _ => c.oneId⟩
        (.ok ek) (.ok (ss, ct))).1 = .ok av ∧ av.ct = ct ∧ av.params.base = ek ∧
      (bobStep o c.a c.b (.ok true) (honestStores o c pq)
        ⟨c.version, c.opk.map fun _ => c.oneId, c.signedId, some (c.kyberId, ct), ek.1, c.ikA.1,
          c.tail⟩
        o.fresh).1 = .ok (some bv) ∧
      bv.keys.index = 0 ∧ (ss' = ss → av.keys = bv.keys) := by
  obtain ⟨hA, hB, hS, hO, hv, ⟨s, hs⟩, ⟨s', hs'⟩⟩ := hc
  obtain ⟨d₁, g₁, h₁, h₁'⟩ := hAgree c.ikA c.spk hA hS
  obtain ⟨d₂, g₂, h₂, h₂'⟩ := hAgree ek c.ikB hek hB
  obtain ⟨d₃, g₃, h₃, h₃'⟩ := hAgree ek c.spk hek hS
  have hcan := hCanonical ek hek
  cases hopk : c.opk with
  | none =>
    obtain ⟨keys, hk, -⟩ := hDerive d₁ d₂ d₃ none ss g₁ g₂ g₃ (by simp) hss
    obtain ⟨keys', hk', hi'⟩ := hDerive d₁ d₂ d₃ none ss' g₁ g₂ g₃ (by simp) hss'
    simp only [ExceptT.stM_eq, aliceStep, liftExcept, hσ₁, ↓reduceIte, hσ₂, aliceCore,
      Option.map_none, Option.mapM_none, bind_pure_comp, pure_bind, ExceptT.map_mk, hs, h₁, h₂, h₃,
      hk, map_pure, ExceptT.run_map, ExceptT.bind_throw, bobStep, hv, Bool.false_eq_true,
      honestStores, orError, hopk, ite_self, Option.map_some, bobCore, hcan, Except.pure_apply, hs',
      h₂', Except.bind_ok, hdec, h₁', h₃', hk', exists_and_left]
    refine ⟨_, rfl, rfl, rfl, ⟨⟨c.ikB, c.spk, none, pq, c.ikA.1, ek.1, ct, s'⟩, keys'⟩, ?_, hi',
      fun h => ?_⟩
    · simp only [ExceptT.run_bind, ExceptT.run_mk]
      simp [bind, StateT.bind, hFresh _]
      rfl
    subst h
    rw [hk] at hk'
    exact Except.ok.inj hk'
  | some k =>
    obtain ⟨d₄, g₄, h₄, h₄'⟩ := hAgree ek k hek (hO k (by simp [hopk]))
    obtain ⟨keys, hk, -⟩ := hDerive d₁ d₂ d₃ (some d₄) ss g₁ g₂ g₃ (by simpa using g₄) hss
    obtain ⟨keys', hk', hi'⟩ :=
      hDerive d₁ d₂ d₃ (some d₄) ss' g₁ g₂ g₃ (by simpa using g₄) hss'
    simp only [ExceptT.stM_eq, aliceStep, liftExcept, hσ₁, ↓reduceIte, hσ₂, aliceCore,
      Option.map_some, Option.mapM_some, bind_pure_comp, pure_bind, bind_map_left, ExceptT.map_mk,
      hs, h₁, h₂, h₃, h₄, hk, map_pure, ExceptT.run_map, ExceptT.bind_throw, bobStep, hv,
      Bool.false_eq_true, honestStores, orError, hopk, bobCore, hcan, Except.pure_apply, hs', h₂',
      Except.bind_ok, h₄', Except.map_ok, hdec, h₁', h₃', hk', exists_and_left]
    refine ⟨_, rfl, rfl, rfl, ⟨⟨c.ikB, c.spk, some k, pq, c.ikA.1, ek.1, ct, s'⟩, keys'⟩, ?_, hi',
      fun h => ?_⟩
    · simp only [ExceptT.run_bind, ExceptT.run_mk]
      simp [bind, StateT.bind, hFresh _]
      rfl
    subst h
    rw [hk] at hk'
    exact Except.ok.inj hk'

/-- Under the requirements on the Kyber key pairs, Alice's draws, signing, agreement, canonical
keys, derivation and the fresh record, on honest inputs `c`, the probability that the Kyber
experiment returns `true` is at most the probability of the joint event of the honest run. -/
private theorem kemOK_le_joint (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) :
    Pr{let b ← kemOK o}[b = true] ≤ Pr{let x ← honestRun o c}[joint x] := by
  unfold honestRun aliceStepDraw
  simp only [map_bind, bind_assoc]
  refine le_prEvent_bind_of_support _ _ fun r₁ hr₁ => ?_
  obtain ⟨σ₁, rfl, hσ₁⟩ := hSign c.ikB hc.2.1 _ r₁ hr₁
  dsimp only
  unfold kemOK
  simp only [map_bind, pure_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun pq hpq => ?_
  refine le_prEvent_bind_of_support _ _ fun r₂ hr₂ => ?_
  obtain ⟨σ₂, rfl, hσ₂⟩ := hSign c.ikB hc.2.1 _ r₂ hr₂
  dsimp only
  simp only [map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun z hz => ?_
  obtain ⟨ek, ss, ct, rfl, hek, hss, -⟩ := hDraw pq (hPQ pq hpq) z hz
  dsimp only
  rcases hdec : o.decaps pq.2 ct with e | ss'
  · simp
  · by_cases hs : ss' = ss
    · subst hs
      obtain ⟨av, bv, hA, hct', hbase, hB, hi, hk⟩ := honest_steps o c valid good hAgree
        hCanonical hDerive hFresh hc pq σ₁ σ₂ hσ₁ hσ₂ ek hek ss' hss ct ss' hss hdec
      dsimp only at hA hB ⊢
      rw [hA]
      dsimp only
      rw [hct', hbase, hB]
      simp [joint, hk rfl, hi]
    · simp [hs]

/-- **The honest run returns both keys.** Suppose that the primitives return on valid inputs as the
predicates say, that the Kyber decapsulation returns a good secret, and that the inputs are honest.
Then the honest run returns both views with probability `1`. -/
theorem honest_returnsKeys (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1 := by
  refine le_antisymm (prEvent_le_one _) ?_
  unfold honestRun aliceStepDraw
  simp only [map_bind, bind_assoc]
  refine le_prEvent_bind_of_support _ _ fun r₁ hr₁ => ?_
  obtain ⟨σ₁, rfl, hσ₁⟩ := hSign c.ikB hc.2.1 _ r₁ hr₁
  dsimp only
  simp only [map_bind, pure_bind]
  refine le_prEvent_bind_of_support _ _ fun pq hpq => ?_
  refine le_prEvent_bind_of_support _ _ fun r₂ hr₂ => ?_
  obtain ⟨σ₂, rfl, hσ₂⟩ := hSign c.ikB hc.2.1 _ r₂ hr₂
  dsimp only
  simp only [map_bind]
  refine le_prEvent_bind_of_support _ _ fun z hz => ?_
  obtain ⟨ek, ss, ct, rfl, hek, hss, hct⟩ := hDraw pq (hPQ pq hpq) z hz
  obtain ⟨ss', hdec, hss'⟩ := hDec pq ct (hPQ pq hpq) hct
  obtain ⟨av, bv, hA, hct', hbase, hB, -, -⟩ := honest_steps o c valid good hAgree hCanonical
    hDerive hFresh hc pq σ₁ σ₂ hσ₁ hσ₂ ek hek ss hss ct ss' hss' hdec
  dsimp only at hA hB ⊢
  rw [hA]
  dsimp only
  rw [hct', hbase, hB]
  simp

/-- **Joint keys of the honest run.** With the premises of `honest_returnsKeys` except the
decapsulation requirement, and with `δ`-correctness `KemDeltaCorrect o δ`, the honest run returns
both views with the same keys, and with chain index `0`, with probability at least `1 - δ`. -/
theorem honest_joint (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestRun o c}[joint x] :=
  ((kemOf_deltaCorrect_iff o δ).mp hδ).trans
    (kemOK_le_joint o c valid shape good cipher hPQ hDraw hSign hAgree hCanonical hDerive hFresh hc)

/-- **Key agreement of the PQXDH model with fallible primitives.** Assume the hypotheses of
`honest_returnsKeys` on the primitives and the honest inputs, and suppose `KemDeltaCorrect o δ`
holds. Under these hypotheses, the honest run `honestRun o c` returns both views with probability
`1`. With probability at least `1 - δ`, where `δ` is the bound of `KemDeltaCorrect o δ`, it returns
both views with the same keys and chain index `0`.
This combines `honest_returnsKeys` and `honest_joint`.
For the synchronous caller steps, `Protocols.PQXDH.callerReturnsKeys_extracted` and
`Protocols.PQXDH.callerJointKeyAgreement_extracted` transfer `honest_returnsKeys` and
`honest_joint` separately through `Protocols.Realization.refines_event`, from
`Protocols.PQXDH.callerRun_refines`, `Protocols.PQXDH.callerRun_noFault`,
`Protocols.PQXDH.code_requirements` and (for the joint bound) `Protocols.PQXDH.code_same_delta`.
That transfer does not call this bundled theorem or `Protocols.PQXDH.code_derive_spec`, which
stand beside it. -/
theorem pqxdh_keyAgreement_correct (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1 ∧
      1 - δ ≤ Pr{let x ← honestRun o c}[joint x] :=
  ⟨honest_returnsKeys o c valid shape good cipher hPQ hDraw hSign hAgree hCanonical hDerive hFresh
      hc hDec,
    honest_joint o c valid shape good cipher hPQ hDraw hSign hAgree hCanonical hDerive hFresh hc
      δ hδ⟩

end

end Protocols.Models.PQXDHGen

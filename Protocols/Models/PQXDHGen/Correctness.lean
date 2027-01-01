/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness.FirstMessage

/-!
# A PQXDH model with fallible primitives: correctness

This file states the three correctness theorems of the model. `pqxdh_keyAgreement_correct` (over
`CorrectnessSetting` and `KeyAgreementAssumptions`) combines `honest_returnsKeys` and
`honest_joint` of
`Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`: the honest run returns both views with
probability `1`, and with probability at least `1 - δ` it returns both views with the same keys and
chain index `0`.

`honest_firstMessageSent` says that the sender's run of the first message returns a view and a
ciphertext with probability `1`. `pqxdh_correct` (over `FirstMessageSetting` and
`FirstMessageAssumptions`) says that Bob decrypts Alice's first message to the
plaintext, with the same keys and the chain index `0`, with probability at least `1 - δ`. The
first-message experiments and `honestRun_ad` are in
`Protocols/Models/PQXDHGen/Correctness/FirstMessage.lean`.

For the synchronous extracted caller steps (`Protocols/PQXDH/Correctness.lean` and
`Protocols/PQXDH/Correctness/Refinement.lean`), `Protocols.PQXDH.callerReturnsKeys_extracted` and
`Protocols.PQXDH.callerJointKeyAgreement_extracted` transfer `honest_returnsKeys` and
`honest_joint` separately through `Protocols.Realization.refines_event` from `callerRun_refines`,
`callerRun_noFault`, `code_requirements`, and (for the joint bound) `code_same_delta`, rather than
calling `pqxdh_keyAgreement_correct` or `code_derive_spec`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

/-- Model-side setting of one honest PQXDH key-agreement run: carrier types, fallible primitive
operations, fixed honest inputs, and primitive domain predicates. -/
structure CorrectnessSetting where
  /-- Carrier types of the PQXDH model. -/
  t : Types
  /-- Fallible primitive operations. -/
  ops : Ops t
  /-- Fixed honest caller inputs (`ikA`, `ikB`, `spk`, optional `opk`, addresses, IDs, version). -/
  inputs : Inputs t
  /-- Validity predicate on Curve25519 key pairs. -/
  validEC : EC t → Prop
  /-- Shape predicate on KEM key pairs. -/
  validPQ : PQ t → Prop
  /-- Well-formedness predicate on byte strings passed to key derivation. -/
  goodBytes : t.Bytes → Prop
  /-- Shape predicate on KEM ciphertexts. -/
  validCT : t.CT → Prop

/-- Primitive and honest-input assumptions of model key-agreement correctness, with KEM
decapsulation-error upper bound `δ_kem`. -/
structure KeyAgreementAssumptions (S : CorrectnessSetting) (δ_kem : ℝ≥0∞) : Prop where
  pqShape : PqKeysShape S.ops S.validPQ
  aliceDrawValid : AliceDrawValid S.ops S.validEC S.validPQ S.goodBytes S.validCT
  signValid : SignValid S.ops S.validEC
  agreeSymm : AgreeSymm S.ops S.validEC S.goodBytes
  pubCanonical : PubCanonical S.ops S.validEC
  deriveReturns : DeriveReturns S.ops S.goodBytes
  freshNoReuse : FreshNoReuse S.ops
  honestInputs : Honest S.ops S.validEC S.inputs
  decapsReturns : DecapsReturns S.ops S.validPQ S.validCT S.goodBytes
  kemDeltaCorrect : KemDeltaCorrect S.ops δ_kem

/-- Probability that one honest model run returns both caller views (`Pr[honestRun.isSome]`). -/
def CorrectnessSetting.returnsKeysProb (S : CorrectnessSetting) : ℝ≥0∞ :=
  Pr{let x ← honestRun S.ops S.inputs}[x.isSome = true]

/-- Probability that one honest model run returns matching keys with chain index `0`
(`Pr[joint]`). -/
def CorrectnessSetting.jointAgreementProb (S : CorrectnessSetting) : ℝ≥0∞ :=
  Pr{let x ← honestRun S.ops S.inputs}[joint x]

/-- Honest key-agreement correctness in the abstract PQXDH model with fallible primitives
(Signal PQXDH handshake specification):
  `Pr[returnsKeys] = 1`  and  `1 - δ_kem ≤ Pr[jointAgreement]`
Here `returnsKeys` means both Alice and Bob output views in `honestRun S.ops S.inputs`,
`jointAgreement` means both views hold equal `(root, chain, pqr)` keys and chain index `0`, and
`δ_kem` upper-bounds the missing success mass of `kemOK` (via `KemDeltaCorrect`). `h` bundles
the nine primitive and honest-input premises (making honest runs return with probability `1`)
together with `KemDeltaCorrect`. Covers a single honest run with no adversary (proved without
`sorry`); see the module docstring and `Protocols/PQXDH/Correctness.lean` for code transfers. -/
theorem pqxdh_keyAgreement_correct
    (S : CorrectnessSetting) {δ_kem : ℝ≥0∞} (h : KeyAgreementAssumptions S δ_kem) :
    S.returnsKeysProb = 1 ∧ 1 - δ_kem ≤ S.jointAgreementProb :=
  ⟨honest_returnsKeys S.ops S.inputs S.validEC S.validPQ S.goodBytes S.validCT
      h.pqShape h.aliceDrawValid h.signValid h.agreeSymm h.pubCanonical h.deriveReturns
      h.freshNoReuse h.honestInputs h.decapsReturns,
    honest_joint S.ops S.inputs S.validEC S.validPQ S.goodBytes S.validCT
      h.pqShape h.aliceDrawValid h.signValid h.agreeSymm h.pubCanonical h.deriveReturns
      h.freshNoReuse h.honestInputs δ_kem h.kemDeltaCorrect⟩

section

variable {t : Types} {Msg κ C : Type}

/-- Alice's step returns a view when the two signatures verify, the key pair of her base key is
valid, the secret is good, and the primitives return as the predicates on agreement, derivation and
the account check say. -/
private theorem aliceStep_ok_aux (o : Ops t) (c : Inputs t) (valid : EC t → Prop)
    (good : t.Bytes → Prop) (hAgree : AgreeSymm o valid good) (hDerive : DeriveReturns o good)
    (hikA : valid c.ikA) (hikB : valid c.ikB) (hspk : valid c.spk)
    (hopk : ∀ k ∈ c.opk, valid k)
    (hAcct : ∃ b, o.account c.ikA.1 c.a c.ikB.1 c.b = .ok b)
    (pq : PQ t) (σ₁ σ₂ : t.Sig)
    (hσ₁ : o.verify c.ikB.1 (o.encodeEC c.spk.1) σ₁ = true)
    (hσ₂ : o.verify c.ikB.1 (o.encodePQ pq.1) σ₂ = true)
    (ek : EC t) (hek : valid ek) (ss : t.Bytes) (hss : good ss) (ct : t.CT) :
    ∃ av : AView t,
      (aliceStep o c.a c.b (.ok true) (.ok c.ikA) (.ok none)
        ⟨c.ikB.1, c.spk.1, c.signedId, σ₁, pq.1, c.kyberId, σ₂, c.opk.map Prod.fst,
          c.opk.map fun _ => c.oneId⟩ (.ok ek) (.ok (ss, ct))).1 = .ok av := by
  obtain ⟨s, hs⟩ := hAcct
  obtain ⟨d₁, g₁, h₁, -⟩ := hAgree c.ikA c.spk hikA hspk
  obtain ⟨d₂, g₂, h₂, -⟩ := hAgree ek c.ikB hek hikB
  obtain ⟨d₃, g₃, h₃, -⟩ := hAgree ek c.spk hek hspk
  cases hopk' : c.opk with
  | none =>
    obtain ⟨keys, hk, -⟩ := hDerive d₁ d₂ d₃ none ss g₁ g₂ g₃ (by simp) hss
    simp only [ExceptT.stM_eq, aliceStep, liftExcept, hσ₁, ↓reduceIte, hσ₂, aliceCore,
      Option.map_none, Option.mapM_none, bind_pure_comp, pure_bind, ExceptT.map_mk, hs, h₁, h₂, h₃,
      hk, map_pure, ExceptT.run_map, ExceptT.bind_throw]
    exact ⟨_, rfl⟩
  | some k =>
    obtain ⟨d₄, g₄, h₄, -⟩ := hAgree ek k hek (hopk k (by simp [hopk']))
    obtain ⟨keys, hk, -⟩ := hDerive d₁ d₂ d₃ (some d₄) ss g₁ g₂ g₃ (by simpa using g₄) hss
    simp only [ExceptT.stM_eq, aliceStep, liftExcept, hσ₁, ↓reduceIte, hσ₂, aliceCore,
      Option.map_some, Option.mapM_some, bind_pure_comp, pure_bind, bind_map_left, ExceptT.map_mk,
      hs, h₁, h₂, h₃, h₄, hk, map_pure, ExceptT.run_map, ExceptT.bind_throw]
    exact ⟨_, rfl⟩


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
  rw [OracleComp.prEvent_eq_one_iff]
  intro x hx
  unfold honestFirstMessageSendRun at hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨r₁, hr₁, hx⟩ := hx
  obtain ⟨σ₁, rfl, hσ₁⟩ := hSign c.ikB hikB _ r₁ hr₁
  dsimp only at hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨pq, hpq, hx⟩ := hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨r₂, hr₂, hx⟩ := hx
  obtain ⟨σ₂, rfl, hσ₂⟩ := hSign c.ikB hikB _ r₂ hr₂
  dsimp only at hx
  unfold aliceStepDraw at hx
  simp only [bind_assoc, mem_support_bind_iff] at hx
  obtain ⟨z, hz, r, hr, hx⟩ := hx
  obtain ⟨ek, ss, ct, rfl, hek, hss, -⟩ := hDraw pq (hPQ pq hpq) z hz
  obtain ⟨av, hav⟩ := aliceStep_ok_aux o c valid good hAgree hDerive hikA hikB hspk hopk hAcct pq
    σ₁ σ₂ hσ₁ hσ₂ ek hek ss hss ct
  rw [support_pure, Set.mem_singleton_iff] at hr
  rw [hav] at hr
  subst hr
  dsimp only at hx
  rw [mem_support_bind_iff] at hx
  obtain ⟨body, -, hx⟩ := hx
  simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  rfl


end

/-- Model-side setting of one honest PQXDH run followed by Alice's first AEAD-protected message. -/
structure FirstMessageSetting extends CorrectnessSetting where
  /-- Plaintext type of the first message. -/
  Msg : Type
  /-- AEAD key type extracted from the handshake keys. -/
  Key : Type
  /-- Ciphertext type of the first message. -/
  Cipher : Type
  [decMsg : DecidableEq Msg]
  [sampleKey : SampleableType Key]
  /-- AEAD scheme used for the first message. -/
  aead : AEAD.Scheme ProbComp Msg Key (t.Pub × t.Pub × t.PK) Cipher
  /-- Projection selecting the AEAD key from the handshake keys. -/
  keyOf : Keys t → Key

section FirstMessageTerms

attribute [local instance] FirstMessageSetting.decMsg FirstMessageSetting.sampleKey

/-- Primitive, honest-input, and AEAD assumptions of model first-message correctness, with KEM
correctness-error upper bound `δ_kem`. Omits `DecapsReturns` (not needed on the `kemOK` success
event bounded by `KemDeltaCorrect`). -/
structure FirstMessageAssumptions (S : FirstMessageSetting) (δ_kem : ℝ≥0∞) : Prop where
  pqShape : PqKeysShape S.ops S.validPQ
  aliceDrawValid : AliceDrawValid S.ops S.validEC S.validPQ S.goodBytes S.validCT
  signValid : SignValid S.ops S.validEC
  agreeSymm : AgreeSymm S.ops S.validEC S.goodBytes
  pubCanonical : PubCanonical S.ops S.validEC
  deriveReturns : DeriveReturns S.ops S.goodBytes
  freshNoReuse : FreshNoReuse S.ops
  honestInputs : Honest S.ops S.validEC S.inputs
  aeadCorrect : AEAD.PerfectlyCorrect S.aead
  kemDeltaCorrect : KemDeltaCorrect S.ops δ_kem

/-- Probability that one honest model run delivers plaintext `m` to Bob with matching handshake
keys and chain index `0` (`Pr[firstMessageDelivered m]`). -/
def FirstMessageSetting.firstMessageDeliveredProb (S : FirstMessageSetting) (m : S.Msg) : ℝ≥0∞ :=
  Pr{let x ← honestFirstMessageRun S.ops S.aead S.keyOf S.inputs m}[firstMessageDelivered m x]

end FirstMessageTerms

/-- Honest first-message correctness in the abstract PQXDH model with fallible primitives and a
perfectly correct AEAD (Signal PQXDH handshake specification):
  `1 - δ_kem ≤ Pr[firstMessageDelivered m]`
Here `firstMessageDelivered m` holds when Bob decrypts Alice's first message to `m`, both parties
hold equal `(root, chain, pqr)` keys, and the chain index is `0` in `honestFirstMessageRun`.
`δ_kem` upper-bounds the missing success mass of `kemOK` (via `KemDeltaCorrect`). `h` bundles the
primitive and honest-input premises with `AEAD.PerfectlyCorrect S.aead` and `KemDeltaCorrect`.
Covers a single honest run with no adversary (proved without `sorry`); see the module docstring. -/
theorem pqxdh_correct
    (S : FirstMessageSetting) {δ_kem : ℝ≥0∞} (h : FirstMessageAssumptions S δ_kem) (m : S.Msg) :
    1 - δ_kem ≤ S.firstMessageDeliveredProb m := by
  let _ := S.decMsg
  let _ := S.sampleKey
  refine le_trans (honest_joint S.ops S.inputs S.validEC S.validPQ S.goodBytes S.validCT
    h.pqShape h.aliceDrawValid h.signValid h.agreeSymm h.pubCanonical
    h.deriveReturns h.freshNoReuse h.honestInputs δ_kem h.kemDeltaCorrect) ?_
  unfold FirstMessageSetting.firstMessageDeliveredProb honestFirstMessageRun
  simp only [map_bind]
  rw [map_eq_bind_pure_comp (m := ProbComp)]
  refine prEvent_bind_mono_of_support _ _ _ fun r hr => ?_
  rcases r with _ | ⟨a, b⟩
  · simp [joint]
  · by_cases hj : joint (some (a, b))
    · obtain ⟨hk, hi⟩ := hj
      have hRHS : Pr{let x ← (some <$> firstMessage S.aead S.keyOf m a b)}[
          firstMessageDelivered m x] = 1 := by
        rw [OracleComp.prEvent_eq_one_iff]
        intro x hx
        rw [support_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        unfold firstMessage at hy
        rw [mem_support_bind_iff] at hy
        obtain ⟨body, hbody, hy⟩ := hy
        rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        obtain ⟨had, -⟩ := honestRun_ad S.ops S.inputs hr
        have hdec := (AEAD.perfectlyCorrect_iff.mp h.aeadCorrect) (S.keyOf a.keys) (aliceAD a) m
          body hbody
        have hdec' : S.aead.decrypt (S.keyOf b.keys) (bobAD b) body = some m := by
          rw [← hk, ← had]
          exact hdec
        simp only [firstMessageDelivered, hdec', Option.map_some]
        exact ⟨trivial, hk, hi⟩
      exact (prEvent_le_one _).trans hRHS.ge
    · simp [hj]

end

end Protocols.Models.PQXDHGen

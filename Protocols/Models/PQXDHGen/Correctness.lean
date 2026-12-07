/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness.FirstMessage

/-!
# A PQXDH model with fallible primitives: correctness

This file states the three correctness theorems of the model. `pqxdh_keyAgreement_correct` combines
`honest_returnsKeys` and `honest_joint` of
`Protocols/Models/PQXDHGen/Correctness/KeyAgreement.lean`: the honest run returns both views with
probability `1`, and with probability at least `1 - δ` it returns both views with the same keys and
chain index `0`.

`honest_firstMessageSent` says that the sender's run of the first message returns a view and a
ciphertext with probability `1`. `pqxdh_correct` says that Bob decrypts Alice's first message to the
plaintext, with the same keys and the chain index `0`, with probability at least `1 - δ`. The
first-message experiments and `honestRun_ad` are in
`Protocols/Models/PQXDHGen/Correctness/FirstMessage.lean`.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

noncomputable section

section

variable {t : Types}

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
  refine le_trans (honest_joint o c valid shape good cipher hPQ hDraw hSign hAgree hCanonical
    hDerive hFresh hc δ hδ) ?_
  unfold honestFirstMessageRun
  simp only [map_bind]
  rw [map_eq_bind_pure_comp (m := ProbComp)]
  refine prEvent_bind_mono_of_support _ _ _ fun r hr => ?_
  rcases r with _ | ⟨a, b⟩
  · simp [joint]
  · by_cases hj : joint (some (a, b))
    · obtain ⟨hk, hi⟩ := hj
      have hRHS : Pr{let x ← (some <$> firstMessage ae key m a b)}[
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
        obtain ⟨had, -⟩ := honestRun_ad o c hr
        have hdec := (AEAD.perfectlyCorrect_iff.mp hAead) (key a.keys) (aliceAD a) m body hbody
        have hdec' : ae.decrypt (key b.keys) (bobAD b) body = some m := by
          rw [← hk, ← had]
          exact hdec
        simp only [firstMessageDelivered, hdec', Option.map_some]
        exact ⟨trivial, hk, hi⟩
      exact (prEvent_le_one _).trans hRHS.ge
    · simp [hj]

end

end

end Protocols.Models.PQXDHGen

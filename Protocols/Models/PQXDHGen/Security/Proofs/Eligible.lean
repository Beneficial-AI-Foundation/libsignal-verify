/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Reductions

/-!
# Alice's step and the public checks `aliceEligible`

`aliceTry_ok_eq` computes whether Alice's step returns a view, on a drawn base key `a` and an
encapsulation `(ss, ct)`: the public checks of the bundle and the account, then her core with
the agreements of `a` and the derivation. `aliceTry_isOk_eq_eligible_core` compares this with
`aliceEligible`, which checks the agreements of her identity private key instead, for any
derivation function `d`: the agreements of `a` succeed exactly when those of the identity key do
(`hagree`), and `d` returns on the agreements that succeed (`hderive`).

`aliceStep_ok_iff_eligible_aux` is the statement of `aliceStep_ok_iff_eligible` in `Hops.lean`:
on a valid identity key pair and a Kyber key of the right shape, every draw of `o.aliceDraw` is
a valid base key and a good secret, so the two conditions hold. Only this direction of
`AliceDrawValid` is used. `aliceTry_dummyHalf_ok_of_eligible` covers the attempts of the
reductions that put Alice's identity private half in the base key and derive a constant: on an
eligible bundle they always return a view, with no requirement on the base public key.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Eligible

variable {t : Types} {Msg : Type}

/-- Alice's step on a drawn base key `a` and encapsulation `(ss, ct)`. -/
theorem aliceTry_ok_eq [DecidableEq t.Pub] (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg)
    (B : Bundle t) (a : EC t) (ss : t.Bytes) (ct : t.CT) :
    (aliceTry o prm uk B (.ok a) (.ok (ss, ct))).isOk =
      (decide (B.identity = uk.pin) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
        o.verify B.identity (o.encodePQ B.kyber) B.kyberSig &&
        (o.account uk.ik.1 prm.a B.identity prm.b).isOk &&
        (do
          let d₁ ← o.agree uk.ik.2 B.signed
          let d₂ ← o.agree a.2 B.identity
          let d₃ ← o.agree a.2 B.signed
          let d₄ ← B.one.mapM (o.agree a.2)
          o.derive d₁ d₂ d₃ d₄ ss : Ans t (Keys t)).isOk) := by
  unfold aliceTry trustOf
  by_cases hpin : B.identity = uk.pin
  swap
  · simp [aliceStep, liftExcept, hpin, Except.isOk, Except.toBool]; rfl
  have hd : decide (B.identity = uk.pin) = true := decide_eq_true hpin
  clear hpin
  by_cases h₁ : o.verify B.identity (o.encodeEC B.signed) B.signedSig = true
  swap
  · simp [aliceStep, liftExcept, hd, h₁, Except.isOk, Except.toBool]; rfl
  by_cases h₂ : o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true
  swap
  · simp [aliceStep, liftExcept, hd, h₁, h₂, Except.isOk, Except.toBool]; rfl
  rcases hacc : o.account uk.ik.1 prm.a B.identity prm.b with e | self
  · simp [aliceStep, liftExcept, hd, h₁, h₂, hacc, Except.isOk, Except.toBool]; rfl
  simp only [ExceptT.stM_eq, aliceStep, liftExcept, hd, h₁, h₂, hacc, ↓reduceIte,
    bind_pure_comp, ExceptT.map_mk, pure_bind, Bool.true_and]
  rcases hB1 : B.one with _ | y <;>
  rcases h1 : o.agree uk.ik.2 B.signed with _ | d₁ <;>
  rcases h2 : o.agree a.2 B.identity with _ | d₂ <;>
  rcases h3 : o.agree a.2 B.signed with _ | d₃ <;>
  simp [aliceCore, liftExcept, h1, h2, h3, Except.isOk, Except.toBool] <;>
  try rfl
  all_goals first
    | (rcases o.derive _ _ _ none ss with _ | k <;> simp <;> rfl)
    | (rcases o.agree a.2 _ with _ | d₄ <;> simp <;> (try rfl) <;>
        rcases o.derive _ _ _ (some _) ss with _ | k <;> simp <;> rfl)

/-- The comparison with `aliceEligible`, for any derivation function `d`. -/
theorem aliceTry_isOk_eq_eligible_core [DecidableEq t.Pub] (o : Ops t)
    (d : t.Bytes → t.Bytes → t.Bytes → Option t.Bytes → t.Bytes → Ans t (Keys t))
    (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t) (a : EC t) (ss : t.Bytes) (ct : t.CT)
    (hagree : ∀ Y, (o.agree a.2 Y).isOk = (o.agree uk.ik.2 Y).isOk)
    (hderive : ∀ d₁ d₂ d₃ d₄, o.agree uk.ik.2 B.signed = .ok d₁ → o.agree a.2 B.identity = .ok d₂ →
      o.agree a.2 B.signed = .ok d₃ → B.one.mapM (o.agree a.2) = .ok d₄ →
      ∃ k, d d₁ d₂ d₃ d₄ ss = .ok k) :
    (aliceTry { o with derive := d } prm uk B (.ok a) (.ok (ss, ct))).isOk =
      aliceEligible o prm uk B := by
  rw [aliceTry_ok_eq]
  simp only [aliceEligible, Bool.and_assoc]
  congr 1; congr 1; congr 1; congr 1
  rcases h1 : o.agree uk.ik.2 B.signed with e₁ | d₁
  · simp [h1, Except.isOk, Except.toBool]
  have h3 := hagree B.signed
  rw [h1] at h3
  rcases h3' : o.agree a.2 B.signed with e₃ | d₃
  · rw [h3'] at h3; simp [Except.isOk, Except.toBool] at h3
  have h2 := hagree B.identity
  rcases h2' : o.agree a.2 B.identity with e₂ | d₂
  · rw [h2'] at h2
    rcases h2'' : o.agree uk.ik.2 B.identity with e | _
    · simp [h1, h2', h2'', Except.isOk, Except.toBool]
    · rw [h2''] at h2; simp [Except.isOk, Except.toBool] at h2
  rw [h2'] at h2
  rcases h2'' : o.agree uk.ik.2 B.identity with e | _
  · rw [h2''] at h2; simp [Except.isOk, Except.toBool] at h2
  rcases hB1 : B.one with _ | y
  · obtain ⟨k, hk⟩ := hderive d₁ d₂ d₃ none h1 h2' h3' (by simp [hB1])
    simp [h1, h2', h3', h2'', hk, Except.isOk, Except.toBool]
  · have h4 := hagree y
    rcases h4' : o.agree a.2 y with e₄ | d₄
    · rw [h4'] at h4
      rcases h4'' : o.agree uk.ik.2 y with e | _
      · simp [h1, h2', h3', h2'', h4', h4'', Except.isOk, Except.toBool]
      · rw [h4''] at h4; simp [Except.isOk, Except.toBool] at h4
    · rw [h4'] at h4
      rcases h4'' : o.agree uk.ik.2 y with e | _
      · rw [h4''] at h4; simp [Except.isOk, Except.toBool] at h4
      obtain ⟨k, hk⟩ := hderive d₁ d₂ d₃ (some d₄) h1 h2' h3' (by simp [hB1, h4'])
      simp [h1, h2', h3', h2'', h4', h4'', hk, Except.isOk, Except.toBool]

/-- An attempt with Alice's identity private half in the base key and a constant derivation
returns a view on every eligible bundle, whatever the base public key `apub`. -/
theorem aliceTry_dummyHalf_ok_of_eligible [DecidableEq t.Pub] (o : Ops t) (prm : UParams t)
    (uk : AliceLT t Msg) (B : Bundle t) (apub : t.Pub) (ss : t.Bytes) (ct : t.CT) (ks : Keys t)
    (hB : aliceEligible o prm uk B = true) :
    (aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B (.ok (apub, uk.ik.2))
      (.ok (ss, ct))).isOk = true := by
  rw [aliceTry_isOk_eq_eligible_core o _ prm uk B (apub, uk.ik.2) ss ct (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ => ⟨ks, rfl⟩)]
  exact hB

/-- The statement of `aliceStep_ok_iff_eligible`: on a valid identity key pair and a Kyber key of
the right shape, Alice's step on every draw returns a view exactly when the bundle is
eligible. -/
theorem aliceStep_ok_iff_eligible_aux [DecidableEq t.Pub] (o : Ops t) (prm : UParams t)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hDraw : AliceDrawValid o valid shape good cipher) (hGood : AgreeGood o valid good)
    (hPub : AgreeErrorPublic o valid) (hDerive : DeriveReturns o good)
    (uk : AliceLT t Msg) (huk : valid uk.ik) (B : Bundle t) (k : PQ t) (hk : shape k)
    (hB : B.kyber = k.1) (z : Ans t (EC t) × Ans t (t.Bytes × t.CT))
    (hz : z ∈ support (o.aliceDraw B.kyber)) :
    (aliceTry o prm uk B z.1 z.2).isOk = aliceEligible o prm uk B := by
  rw [hB] at hz
  obtain ⟨a, ss, ct, rfl, ha, hss, -⟩ := hDraw k hk z hz
  have hagree : ∀ Y, (o.agree a.2 Y).isOk = (o.agree uk.ik.2 Y).isOk := fun Y =>
    Bool.eq_iff_iff.2 (hPub a uk.ik Y ha huk)
  exact aliceTry_isOk_eq_eligible_core o o.derive prm uk B a ss ct hagree
    fun d₁ d₂ d₃ d₄ h1 h2 h3 h4 => by
      obtain ⟨k', hk', -⟩ := hDerive d₁ d₂ d₃ d₄ ss (hGood _ _ _ huk h1) (hGood _ _ _ ha h2)
        (hGood _ _ _ ha h3) (fun d hd => by
          cases hB1 : B.one with
          | none => simp [hB1] at h4; subst h4; simp at hd
          | some y =>
            rcases hy : o.agree a.2 y with e | d'
            · simp [hB1, hy] at h4
            · simp [hB1, hy] at h4; subst h4; simp at hd; subst hd; exact hGood _ _ _ ha hy)
        hss
      exact ⟨k', hk'⟩

end Eligible

end Protocols.Models.PQXDHGen.UAKE

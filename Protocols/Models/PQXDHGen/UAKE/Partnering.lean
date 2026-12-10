/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.UAKE.Defs
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Partnering

/-!
# Original-key partnering

The identifier of a completed session is a pair. Its first component is the associated data of
the session: Alice's identity key, Bob's identity key, and Bob's Kyber prekey. Its second component
is the key material `km` that the session passed to the key derivation: the three or four
Diffie-Hellman values and the Kyber secret. `aliceSid` and `bobSid` recompute `km` from a view
using `aliceCore` and `bobCore`. `genPartnering` defines Alice and a session of Bob as partners
when both identifiers exist and are equal.

`aliceStep_km` and `bobStep_km` show that whenever a step returns a view, the corresponding core on
that view returns the view's keys together with some key material. Hence the recomputed `km` is the
key material that the step used.

The identifier contains neither the Kyber ciphertext nor the signatures nor the prekey IDs.

The definitions in this file are AI-written.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- Alice's identifier: the associated data and the key material of her completed session. -/
def aliceSid (o : Ops t) : AliceState t Msg Unit → Option ((t.Pub × t.Pub × t.PK) × KM t)
  | .done _ av enc _ => (aliceCore o av.params enc).1.toOption.map fun r => (aliceAD av, r.2.2)
  | _ => none

/-- Bob's identifier: the associated data and the key material of his completed session. -/
def bobSid (o : Ops t) : BobState t Unit Unit → Option ((t.Pub × t.Pub × t.PK) × KM t)
  | .done _ _ _ bv _ => (bobCore o bv.params).toOption.map fun r => (bobAD bv, r.2)
  | _ => none

/-- Original-key partnering: Alice and a session of Bob are partners when both identifiers
exist and are equal. -/
def genPartnering [DecidableEq t.Pub] [DecidableEq Msg] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) :
    AKE.UAKE.Partnering (uakeInitiator o ae prm msg hasOPK kind) where
  partner sa sb := ∃ s, aliceSid o sa = some s ∧ bobSid o sb = some s

/-- When Alice's step returns a view, her core on that view returns the view's keys and
ciphertext with some key material. -/
theorem aliceStep_km (o : Ops t) (a b : t.Addr) (trust : Ans t Bool) (identity : Ans t (EC t))
    (stored : Ans t (Option t.Record)) (B : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT)) (av : AView t)
    (h : (aliceStep o a b trust identity stored B key enc).1 = .ok av) :
    ∃ km, (aliceCore o av.params enc).1 = .ok (av.keys, av.ct, km) := by
  rcases trust with e | tr
  · cases h
  cases tr
  · cases h
  by_cases h₁ : o.verify B.identity (o.encodeEC B.signed) B.signedSig = true
  swap
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, Bool.false_eq_true, ↓reduceIte,
      bind_pure_comp, ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h
    cases h
  by_cases h₂ : o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true
  swap
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, Bool.false_eq_true,
      bind_pure_comp, ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h
    cases h
  rcases stored with e | s
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h; cases h
  rcases key with e | ek
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, ExceptT.bind_throw] at h; cases h
  rcases identity with e | ik
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, ExceptT.bind_throw] at h; cases h
  rcases hacc : o.account ik.1 a B.identity b with e | self
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h; cases h
  simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
    ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h
  generalize hx : aliceCore o _ enc = x at h
  obtain ⟨r, st⟩ := x
  rcases r with e | ⟨keys, ct, km⟩
  · cases h
  · injection h with h'
    subst h'
    exact ⟨km, by rw [hx]⟩

/-- A step of the state monad that returns a value runs its continuation on that value and
state. -/
private theorem mk_bind_ok_aux {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (a : α) (r' : σ) (h : f r = (.ok a, r')) :
    (ExceptT.mk f >>= k).run r = (k a).run r' := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

/-- A step of the state monad that returns an error stops with that error and its state. -/
private theorem mk_bind_error_aux {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (e : ε) (r' : σ) (h : f r = (.error e, r')) :
    (ExceptT.mk f >>= k).run r = (.error e, r') := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

/-- A value lifted into the state monad is `pure` of that value. -/
private theorem liftExcept_ok_aux {σ ε α : Type} (a : α) :
    (liftExcept (.ok a : Except ε α) : ExceptT ε (StateM σ) α) = pure a := rfl

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r` unchanged, then
binding `k` to the lifted answer `x` on `r` returns `x >>= K` and leaves `r` unchanged. -/
private theorem run_liftExcept_bind_aux {σ ε α β : Type} (x : Except ε α)
    (k : α → ExceptT ε (StateM σ) β)
    (K : α → Except ε β) (r : σ) (hk : ∀ a, (k a).run r = (K a, r)) :
    (liftExcept x >>= k).run r = (x >>= K, r) := by
  cases x with
  | error e => rfl
  | ok a => rw [liftExcept_ok_aux, pure_bind, hk]; rfl

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r` unchanged, then
binding `k` to `Option.mapM` of the lifted answers of `f` on `r` returns `o.mapM f >>= K` and
leaves `r` unchanged. -/
private theorem run_mapM_liftExcept_aux {σ ε α β γ : Type} (f : α → Except ε β)
    (o : Option α)
    (k : Option β → ExceptT ε (StateM σ) γ) (K : Option β → Except ε γ) (r : σ)
    (hk : ∀ a, (k a).run r = (K a, r)) :
    (o.mapM (fun i => liftExcept (f i)) >>= k).run r = (o.mapM f >>= K, r) := by
  cases o with
  | none => simp only [Option.mapM_none, pure_bind, hk]
  | some i =>
    cases h : f i with
    | error e => simp [Option.mapM_some, h]; rfl
    | ok b => simp [Option.mapM_some, h, liftExcept_ok_aux, hk]

/-- Rewrites `bobStep` as a case split on the trust answer, the session-reuse check, and the
version test, followed by the store lookups and account check as plain `Except` values. -/
private theorem bobStep_run_aux (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (s : Stores t) (m : Wire t) (r : t.Record) :
    bobStep o a b trust s m r =
      match trust with
      | .error e => (.error e, r)
      | .ok false => (.error (o.untrusted a), r)
      | .ok true =>
        match o.reuse m r with
        | (.error e, r') => (.error e, r')
        | (.ok true, r') => (.ok none, r')
        | (.ok false, r') =>
          (if o.preKyber m.version then .error o.oldVersion else
            (do
              let sp ← s.signed m.signedId
              let kid ← orError o.missingKyberId (m.payload.map Prod.fst)
              let kp ← s.kyber kid
              let ct ← orError o.missingCiphertext (m.payload.map Prod.snd)
              let op ← m.oneId.mapM s.one
              let ik ← s.identity
              let self ← o.account ik.1 b m.identity a
              let p : BParams t := ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩
              let (keys, _) ← bobCore o p
              pure (some ⟨p, keys⟩) : Except t.Err (Option (BView t))), r') := by
  rcases trust with e | _ | _
  · rfl
  · rfl
  · rcases h : o.reuse m r with ⟨e | _ | _, r'⟩
    · unfold bobStep
      simp only [liftExcept_ok_aux, pure_bind, ite_true]
      exact mk_bind_error_aux _ _ _ _ _ h
    · unfold bobStep
      simp only [liftExcept_ok_aux, pure_bind, ite_true]
      rw [mk_bind_ok_aux _ _ _ _ _ h]
      simp only [Bool.false_eq_true, ite_false]
      cases o.preKyber m.version
      · simp only [Bool.false_eq_true, ite_false]
        refine run_liftExcept_bind_aux _ _ _ _ (fun sp => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun kid => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun kp => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun ct => ?_)
        refine run_mapM_liftExcept_aux _ _ _ _ _ (fun op => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun ik => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun self => ?_)
        refine run_liftExcept_bind_aux _ _ _ _ (fun x => ?_)
        rfl
      · rfl
    · unfold bobStep
      simp only [liftExcept_ok_aux, pure_bind, ite_true]
      rw [mk_bind_ok_aux _ _ _ _ _ h]
      rfl

/-- When Bob's step returns a view, his core on that view returns the view's keys with some
key material. -/
theorem bobStep_km (o : Ops t) (a b : t.Addr) (trust : Ans t Bool) (s : Stores t) (m : Wire t)
    (r : t.Record) (bv : BView t) (h : (bobStep o a b trust s m r).1 = .ok (some bv)) :
    ∃ km, bobCore o bv.params = .ok (bv.keys, km) := by
  rw [bobStep_run_aux] at h
  rcases trust with e | _ | _
  · cases h
  · cases h
  rcases hr : o.reuse m r with ⟨e | ru, r'⟩
  · simp only [hr] at h; cases h
  cases ru
  swap
  · simp only [hr] at h; cases h
  simp only [hr] at h
  by_cases hv : o.preKyber m.version = true
  · simp only [hv, ite_true] at h; cases h
  simp only [hv] at h
  rcases hs : s.signed m.signedId with e | sp
  · simp only [hs] at h; cases h
  rcases hp : m.payload with _ | ⟨kid, ct⟩
  · simp [hs, hp, orError] at h
  rcases hkp : s.kyber kid with e | kp
  · simp [hs, hp, orError, hkp] at h
  rcases hop : m.oneId.mapM s.one with e | op
  · simp [hs, hp, orError, hkp, hop] at h
  rcases hi : s.identity with e | ik
  · simp [hs, hp, orError, hkp, hop, hi] at h
  rcases ha : o.account ik.1 b m.identity a with e | self
  · simp [hs, hp, orError, hkp, hop, hi, ha] at h
  rcases hc : bobCore o ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩ with e | ⟨keys, km⟩
  · simp [hs, hp, orError, hkp, hop, hi, ha, hc] at h
  simp only [ExceptT.stM_eq, Bool.false_eq_true, ↓reduceIte, hs, orError, hp, Option.map_some,
    hop, hi, Except.pure_apply, Except.bind_ok, ha, hkp, hc, Except.ok.injEq,
    Option.some.injEq] at h
  subst h
  exact ⟨km, hc⟩

end

end Protocols.Models.PQXDHGen.UAKE

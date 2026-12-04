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
run is not a premise of `pqxdh_correct`. Adding Bob's Kyber prekey `PQPK_B` to the associated data
follows the optional generic-KEM variant of the Signal PQXDH specification (§3.3 and §4.12), and the
triple is left unencoded, because the wire encoding of the associated data lies outside the model.

`firstMessage ae key m a b` encrypts `m` from the view `a` of Alice and decrypts the ciphertext
from the view `b` of Bob. It returns Alice's view, and Bob's view with the decrypted message if
decryption returns a message. `honestFirstMessageRun` runs `honestRun` and then `firstMessage` on
the two views that it returns, and returns `none` if the handshake returns `none`.
`firstMessageDelivered m` is the event that the run returned both views, that Bob decrypted `m`,
that the two views hold the same keys, and that the chain index is `0`.

`honestRun_ad` pins the associated data on every outcome of the honest run. For a pair of views in
the support of `honestRun o c`, the associated data of Alice and of Bob are equal, and both are the
triple of Alice's identity public key, Bob's identity public key and the Kyber key of Alice's view.
It takes no premise on the primitives, and it does not say that the two views hold the same keys.
`pqxdh_correct` uses it to replace Bob's associated data by Alice's.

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

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r`, then the
bind of `k` on the lifted answer `x`, run on `r`, returns `x >>= K` and leaves `r`. -/
private theorem run_liftExcept_bind_aux {σ ε α β : Type} (x : Except ε α) (k : α → ExceptT ε
    (StateM σ) β)
    (K : α → Except ε β) (r : σ) (hk : ∀ a, (k a).run r = (K a, r)) :
    (liftExcept x >>= k).run r = (x >>= K, r) := by
  cases x with
  | error e => rfl
  | ok a => rw [liftExcept_ok_aux, pure_bind, hk]; rfl

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r`, then the
bind of `k` on `Option.mapM` of the lifted answers of `f`, run on `r`, returns
`o.mapM f >>= K` and leaves `r`. -/
private theorem run_mapM_liftExcept_aux {σ ε α β γ : Type} (f : α → Except ε β) (o : Option α)
    (k : Option β → ExceptT ε (StateM σ) γ) (K : Option β → Except ε γ) (r : σ)
    (hk : ∀ a, (k a).run r = (K a, r)) :
    (o.mapM (fun i => liftExcept (f i)) >>= k).run r = (o.mapM f >>= K, r) := by
  cases o with
  | none => simp only [Option.mapM_none, pure_bind, hk]
  | some i =>
    cases h : f i with
    | error e => simp [Option.mapM_some, h]; rfl
    | ok b => simp [Option.mapM_some, h, liftExcept_ok_aux, hk]

/-- Bob's step as a case split on the trust answer, the check of an existing session and the
version test, followed by the answers of the stores and the account check as plain answers. -/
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

/-- If Bob's step on the trust answer `true` returns a view, then his identity store returned the
identity key pair of the view, the message names a Kyber prekey `kid`, the Kyber store returned
the key pair of the view under `kid`, and the view takes the remote key from the message. -/
private theorem bobStep_inv_aux (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r : t.Record) (bv : BView t)
    (h : (bobStep o a b (.ok true) s m r).1 = .ok (some bv)) :
    ∃ ik kid kp, s.identity = .ok ik ∧ m.payload.map Prod.fst = some kid ∧
      s.kyber kid = .ok kp ∧ bv.params.identity = ik ∧ bv.params.remote = m.identity ∧
      bv.params.kyber = kp := by
  rw [bobStep_run_aux] at h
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
  simp only [ExceptT.stM_eq, Bool.false_eq_true, ↓reduceIte, hs, orError, hp, Option.map_some, hop,
    hi, Except.pure_apply, Except.bind_ok, ha, hkp, hc, Except.ok.injEq, Option.some.injEq] at h
  subst h
  exact ⟨ik, kid, kp, rfl, rfl, hkp, rfl, rfl, rfl⟩


/-- If Alice's step on her identity key pair `ik` returns a view, then the view takes `ik`, the
identity key and the Kyber key of the bundle as the parameters of her handshake. -/
private theorem aliceStep_inv_aux (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (ik : EC t) (stored : Ans t (Option t.Record)) (bundle : Bundle t)
    (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) (av : AView t)
    (h : (aliceStep o a b trust (.ok ik) stored bundle key enc).1 = .ok av) :
    av.params.identity = ik ∧ av.params.remote = bundle.identity ∧
      av.params.kyber = bundle.kyber := by
  rcases trust with e | tr
  · cases h
  cases tr
  · cases h
  by_cases h₁ : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = true
  swap
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, Bool.false_eq_true, ↓reduceIte,
      bind_pure_comp, ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h
    cases h
  by_cases h₂ : o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig = true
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
  rcases hacc : o.account ik.1 a bundle.identity b with e | self
  · simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h; cases h
  simp only [ExceptT.stM_eq, aliceStep, liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
    ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h
  generalize aliceCore o _ enc = x at h
  obtain ⟨r, st⟩ := x
  rcases r with e | ⟨keys, ct, km⟩
  · cases h
  · injection h with h'
    subst h'
    exact ⟨rfl, rfl, rfl⟩


/-- **The associated data of the honest run.** For every pair of views in the support of the honest
run, the associated data of Alice and of Bob are equal, and both are the triple of Alice's identity
public key, Bob's identity public key and the Kyber key of Alice's view. The statement takes no
premise on the primitives: it holds on every outcome that returns both views, even when the two
views hold different keys. -/
theorem honestRun_ad (o : Ops t) (c : Inputs t) {a : AView t} {b : BView t}
    (h : some (a, b) ∈ support (honestRun o c)) :
    aliceAD a = bobAD b ∧ aliceAD a = (c.ikA.1, c.ikB.1, a.params.kyber) := by
  unfold honestRun at h
  rw [mem_support_bind_iff] at h
  obtain ⟨r₁, -, h⟩ := h
  rcases r₁ with e | σ₁
  · simp at h
  dsimp only at h
  rw [mem_support_bind_iff] at h
  obtain ⟨pq, -, h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨r₂, -, h⟩ := h
  rcases r₂ with e | σ₂
  · simp at h
  dsimp only at h
  unfold aliceStepDraw at h
  simp only [bind_assoc, mem_support_bind_iff] at h
  obtain ⟨z, -, r, hr, h⟩ := h
  rw [support_pure, Set.mem_singleton_iff] at hr
  rcases r with e | av
  · simp at h
  dsimp only at h
  split at h
  · rename_i bv hbob
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hi, hr1, hk⟩ := aliceStep_inv_aux o c.a c.b _ c.ikA _ _ z.1 z.2 a hr.symm
    obtain ⟨ik, kid, kp, hik, hkid, hkp, hb1, hb2, hb3⟩ := bobStep_inv_aux o c.a c.b _ _ _ b hbob
    simp only [honestStores, Except.ok.injEq] at hik
    subst hik
    simp only [Option.map_some, Option.some.injEq] at hkid
    subst hkid
    simp only [honestStores, ite_true, Except.ok.injEq] at hkp
    subst hkp
    simp only [aliceAD, bobAD, hi, hr1, hk, hb1, hb2, hb3, and_true]
  · simp at h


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

end Protocols.Models.PQXDHGen

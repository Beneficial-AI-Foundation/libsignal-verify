/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FirstMessage
import Protocols.PQXDH.CallerModel
import Protocols.Realization.FaultRefinement

/-!
# The callers' steps refine the PQXDH model with fallible primitives

`Protocols/PQXDH/CallerSteps.lean` runs the synchronous steps of the two callers on the extracted
code, with the answers of the stores as data. Bob's stores return prekey records, which his step
decodes with the extracted `key_pair`. `Protocols/PQXDH/CallerModel.lean` reads the extracted
code as an instance `codeOps P` of the model of `Protocols/Models/PQXDHGen/`. This file states that
the steps of the code refine the steps of the model, and draws the consequences for the honest run.

`aliceStep_refines` and `bobStep_refines` are statements for every input: no premise says that a
key pair, a message or an answer of a store is honest. In `aliceStep_refines`, the model's step
takes the results of Alice's two draws, which are the code's own draws `codeAliceDraw P pk R` on
her generator state `R`. Whenever the code's step returns a value, the model's step returns the
related value: the error or view mapped by `aliceRep`, and the code's generator state is
`stateAt P pk R` applied to the model's exit tag. A returned view also has Alice's base key pair
twice, in `ekA` and in the
parameter record, and the generator states `r₁` and `r'` of the view are the states that Alice's
draws returned. `aliceStep_refines_dist` is the statement on the distribution: with the generator
state drawn from `P.coins`, the code's step refines the model's step that draws with
`Ops.aliceDraw`. `bobStep_refines` relates the outcome of Bob's step, with its record, to the
model's step on the representation of his stores and his message.

`callerRun_refines` says that the honest run of the code refines the honest run of the model on the
representation of its inputs. `callerRun_noFault` says that under the contracts of the extracted
code and honest inputs, the run neither panics nor fails to terminate. The statements on the honest
run take the timestamps `tsS` and `tsK` of Bob's signed and Kyber prekey records, and two
premises on his curve25519 prekeys, `hspkC` and `hopkC`: the private key of his signed prekey and of
his one-time prekey is clamped (`ECKeyPairClamped`). By `signedPreKeyRecord_key_pair_new` and
`preKeyRecord_key_pair_new`, decoding a record built from a clamped pair returns that pair. A stored
record whose private bytes are not clamped, which libsignal accepts and clamps when it decodes it,
is outside these statements. `storesRep` gives the model's stores for Bob's stores: it decodes each
record, keeps a returned error, and uses `InvalidKeyAgreement` for a decoder that panics or does not
terminate. The two statements over the
honest draws, `callerReturnsKeys_extracted` and `callerJointKeyAgreement_extracted`, say that both
callers' runs return keys with probability `1`, and that the two joint key records agree with
probability at least `1 - δ`, where `δ` bounds the correctness error of the extracted Kyber
operations (`KyberDeltaCorrectAfterGenerate`). A rejection, a protocol error, a panic or
non-termination in any step before the observed calls counts as a failure. The proofs of
`aliceStep_refines`, `aliceStep_refines_dist`, `bobStep_refines`, `callerRun_refines`,
`callerRun_noFault`, `callerReturnsKeys_extracted`, `callerJointKeyAgreement_extracted` and
`pqxdh_keyAgreement_correct_extracted` are complete. `pqxdh_keyAgreement_correct_extracted` combines
`callerReturnsKeys_extracted` and `callerJointKeyAgreement_extracted`.

`callerFirstMessageSendRun` is the sender's side of the first message on the extracted code. It runs
the honest run of `callerRunWith` up to Alice's view, and then Alice encrypts the plaintext `m` with
`P.aead` under her key of `syntheticAeadRoles` on her joint key record, with the associated data of
her identity key, Bob's identity key and Bob's Kyber prekey. It returns her view and the
ciphertext, and `none` when signing returned an error or Alice's run returned `none`. Bob takes no
part in it. `callerFirstMessageSent_extracted` says that on the extracted entry points this run
returns a view and a ciphertext with probability `1`, under the hypotheses of Alice's path only:
the contracts `AgreementDerived` and `KyberEncapsBackend` in place of `CoreContracts`, no message
version, and the account check on Alice's call only. Its proof couples the run with the model's
`honestFirstMessageSendRun`, shows that the run does not fault, and applies the model's
`honest_firstMessageSent`.

`callerFirstMessageRun` is the delivery side. After the honest run `callerRun`, Alice encrypts the
plaintext `m` as above, and Bob decrypts the ciphertext under the initiator-message key
`(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice`, the chain key, of his own joint key
record, with the associated data of Alice's identity key, his identity key and his Kyber prekey from
his parameter record. `pqxdh_correct_extracted` says that, with a perfectly correct `P.aead`, Bob
recovers `m`, the two joint key records agree and the chain index is `0` with probability at least
`1 - δ`. `callerRun_ad` says that, whenever the honest run returns two views, the associated data of
Alice and of Bob are the same triple, whose first two coordinates are the identity public keys of
`c`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.Models.PQXDHGen

/-- A step of the model's state monad that returns a value runs its continuation on that value and
state. -/
private theorem stateM_mk_bind_ok {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (a : α) (r' : σ) (h : f r = (.ok a, r')) :
    (ExceptT.mk f >>= k).run r = (k a).run r' := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

/-- A step of the model's state monad that returns an error stops with that error and its state. -/
private theorem stateM_mk_bind_error {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (e : ε) (r' : σ) (h : f r = (.error e, r')) :
    (ExceptT.mk f >>= k).run r = (.error e, r') := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

/-- A value lifted into the model's state monad is `pure` of that value. -/
private theorem liftExcept_ok' {σ ε α : Type} (a : α) :
    (liftExcept (.ok a : Except ε α) : ExceptT ε (StateM σ) α) = pure a := rfl

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r`, then the bind
of `k` on the lifted answer `x`, run on `r`, returns `x >>= K` and leaves `r`, whatever the
answer. -/
private theorem run_liftExcept_bind {σ ε α β : Type} (x : Except ε α) (k : α → ExceptT ε
    (StateM σ) β)
    (K : α → Except ε β) (r : σ) (hk : ∀ a, (k a).run r = (K a, r)) :
    (liftExcept x >>= k).run r = (x >>= K, r) := by
  cases x with
  | error e => rfl
  | ok a => rw [liftExcept_ok', pure_bind, hk]; rfl

/-- If each continuation `k a`, run on the state `r`, returns `K a` and leaves `r`, then the bind
of `k` on `Option.mapM` of the lifted answers of `f` over `o`, run on `r`, returns
`o.mapM f >>= K` and leaves `r`. -/
private theorem run_mapM_liftExcept {σ ε α β γ : Type} (f : α → Except ε β) (o : Option α)
    (k : Option β → ExceptT ε (StateM σ) γ) (K : Option β → Except ε γ) (r : σ)
    (hk : ∀ a, (k a).run r = (K a, r)) :
    (o.mapM (fun i => liftExcept (f i)) >>= k).run r = (o.mapM f >>= K, r) := by
  cases o with
  | none => simp only [Option.mapM_none, pure_bind, hk]
  | some i =>
    cases h : f i with
    | error e => simp [Option.mapM_some, h]; rfl
    | ok b => simp [Option.mapM_some, h, liftExcept_ok', hk]

/-- The model's step for Bob, by the trust answer, the check of an existing session and the version
test. -/
private theorem bobStep_eq {t : Types} (o : Ops t) (a b : t.Addr) (trust : Ans t Bool)
    (s : Stores t) (m : Wire t)
    (r : t.Record) :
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
      simp only [liftExcept_ok', pure_bind, ite_true]
      exact stateM_mk_bind_error _ _ _ _ _ h
    · unfold bobStep
      simp only [liftExcept_ok', pure_bind, ite_true]
      rw [stateM_mk_bind_ok _ _ _ _ _ h]
      simp only [Bool.false_eq_true, ite_false]
      cases o.preKyber m.version
      · simp only [Bool.false_eq_true, ite_false]
        refine run_liftExcept_bind _ _ _ _ (fun sp => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun kid => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun kp => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun ct => ?_)
        refine run_mapM_liftExcept _ _ _ _ _ (fun op => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun ik => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun self => ?_)
        refine run_liftExcept_bind _ _ _ _ (fun x => ?_)
        rfl
      · rfl
    · unfold bobStep
      simp only [liftExcept_ok', pure_bind, ite_true]
      rw [stateM_mk_bind_ok _ _ _ _ _ h]
      rfl

/-- Bob's core on a base key that is not canonical. -/
private theorem bobCore_badBase {t : Types} (o : Ops t) (p : BParams t)
    (hc : o.canonical p.base = false) :
    bobCore o p = .error o.badBase := by
  simp [bobCore, hc]; rfl

/-- Bob's core when the first agreement returns an error. -/
private theorem bobCore_dh1 {t : Types} (o : Ops t) (p : BParams t) (e : t.Err)
    (hc : o.canonical p.base = true)
    (h1 : o.agree p.signed.2 p.remote = .error e) : bobCore o p = .error e := by
  simp [bobCore, hc, h1]

/-- Bob's core when the second agreement returns an error. -/
private theorem bobCore_dh2 {t : Types} (o : Ops t) (p : BParams t) (d1 : t.Bytes) (e : t.Err)
    (hc : o.canonical p.base = true) (h1 : o.agree p.signed.2 p.remote = .ok d1)
    (h2 : o.agree p.identity.2 p.base = .error e) : bobCore o p = .error e := by
  simp [bobCore, hc, h1, h2]

/-- Bob's core when the third agreement returns an error. -/
private theorem bobCore_dh3 {t : Types} (o : Ops t) (p : BParams t) (d1 d2 : t.Bytes) (e : t.Err)
    (hc : o.canonical p.base = true) (h1 : o.agree p.signed.2 p.remote = .ok d1)
    (h2 : o.agree p.identity.2 p.base = .ok d2)
    (h3 : o.agree p.signed.2 p.base = .error e) : bobCore o p = .error e := by
  simp [bobCore, hc, h1, h2, h3]

/-- Bob's core when the agreement with the one-time prekey returns an error. -/
private theorem bobCore_dh4 {t : Types} (o : Ops t) (p : BParams t) (d1 d2 d3 : t.Bytes) (e : t.Err)
    (hc : o.canonical p.base = true) (h1 : o.agree p.signed.2 p.remote = .ok d1)
    (h2 : o.agree p.identity.2 p.base = .ok d2) (h3 : o.agree p.signed.2 p.base = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree k.2 p.base) = .error e) : bobCore o p = .error e := by
  simp [bobCore, hc, h1, h2, h3, h4]

/-- Bob's core when the decapsulation returns an error. -/
private theorem bobCore_decaps {t : Types} (o : Ops t) (p : BParams t) (d1 d2 d3 : t.Bytes)
    (d4 : Option t.Bytes)
    (e : t.Err) (hc : o.canonical p.base = true) (h1 : o.agree p.signed.2 p.remote = .ok d1)
    (h2 : o.agree p.identity.2 p.base = .ok d2) (h3 : o.agree p.signed.2 p.base = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree k.2 p.base) = .ok d4)
    (hd : o.decaps p.kyber.2 p.ct = .error e) : bobCore o p = .error e := by
  simp [bobCore, hc, h1, h2, h3, h4, hd]

/-- Bob's core when every primitive returns a value. -/
private theorem bobCore_ok {t : Types} (o : Ops t) (p : BParams t) (d1 d2 d3 : t.Bytes)
    (d4 : Option t.Bytes)
    (ss : t.Bytes) (keys : Keys t) (hc : o.canonical p.base = true)
    (h1 : o.agree p.signed.2 p.remote = .ok d1)
    (h2 : o.agree p.identity.2 p.base = .ok d2) (h3 : o.agree p.signed.2 p.base = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree k.2 p.base) = .ok d4)
    (hd : o.decaps p.kyber.2 p.ct = .ok ss) (hk : o.derive d1 d2 d3 d4 ss = .ok keys) :
    bobCore o p = .ok (keys, (d1, d2, d3, d4, ss)) := by
  simp [bobCore, hc, h1, h2, h3, h4, hd, hk]

/-- The model's step for Bob after a check of an existing session that returned `false`. -/
private theorem bobStep_eq' {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false) :
    bobStep o a b (.ok true) s m r =
            ((do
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
  rw [bobStep_eq o a b (.ok true) s m r]
  simp only [hr, hv, Bool.false_eq_true, ite_false]

/-- The model's step for Bob when the signed-prekey store returns an error. -/
private theorem bobStep_signedErr {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (e : t.Err) (hs : s.signed m.signedId = .error e) :
    bobStep o a b (.ok true) s m r = (.error e, r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs]; rfl

/-- The model's step for Bob on a message without a Kyber payload. -/
private theorem bobStep_kidErr {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (sp : EC t) (hs : s.signed m.signedId = .ok sp) (hp : m.payload = none) :
    bobStep o a b (.ok true) s m r = (.error o.missingKyberId, r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs, hp]; rfl

/-- The model's step for Bob when the Kyber-prekey store returns an error. -/
private theorem bobStep_kyberErr {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (sp : EC t) (hs : s.signed m.signedId = .ok sp) (kid : t.Id) (ct : t.CT)
    (hp : m.payload = some (kid, ct)) (e : t.Err) (hk : s.kyber kid = .error e) :
    bobStep o a b (.ok true) s m r = (.error e, r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs, hp]; simp [orError, hk]

/-- The model's step for Bob when the one-time-prekey store returns an error. -/
private theorem bobStep_oneErr {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (sp : EC t) (hs : s.signed m.signedId = .ok sp) (kid : t.Id) (ct : t.CT)
    (hp : m.payload = some (kid, ct)) (kp : PQ t) (hk : s.kyber kid = .ok kp) (e : t.Err)
    (ho : m.oneId.mapM s.one = .error e) :
    bobStep o a b (.ok true) s m r = (.error e, r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs, hp]; simp [orError, hk, ho]

/-- The model's step for Bob when his identity store returns an error. -/
private theorem bobStep_identityErr {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t)
    (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (sp : EC t) (hs : s.signed m.signedId = .ok sp) (kid : t.Id) (ct : t.CT)
    (hp : m.payload = some (kid, ct)) (kp : PQ t) (hk : s.kyber kid = .ok kp)
    (op : Option (EC t)) (ho : m.oneId.mapM s.one = .ok op) (e : t.Err)
    (hi : s.identity = .error e) :
    bobStep o a b (.ok true) s m r = (.error e, r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs, hp]; simp [orError, hk, ho, hi]

/-- The model's step for Bob when every store and the account check return: his core. -/
private theorem bobStep_core {t : Types} (o : Ops t) (a b : t.Addr) (s : Stores t) (m : Wire t)
    (r r' : t.Record) (hr : o.reuse m r = (.ok false, r')) (hv : o.preKyber m.version = false)
    (sp : EC t) (hs : s.signed m.signedId = .ok sp) (kid : t.Id) (ct : t.CT)
    (hp : m.payload = some (kid, ct)) (kp : PQ t) (hk : s.kyber kid = .ok kp)
    (op : Option (EC t)) (ho : m.oneId.mapM s.one = .ok op) (ik : EC t)
    (hi : s.identity = .ok ik) (self : Bool) (ha : o.account ik.1 b m.identity a = .ok self) :
    bobStep o a b (.ok true) s m r =
      ((bobCore o ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩).map
        (fun x => some ⟨⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩, x.1⟩), r') := by
  rw [bobStep_eq' o a b s m r r' hr hv, hs, hp]
  simp [orError, hk, ho, hi, ha]
  cases bobCore o ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩ <;> rfl

/-- The model's step for Alice when the signature of the signed prekey does not verify. -/
private theorem aliceStep_badSig1 {t : Types} (o : Ops t) (a b : t.Addr) (identity : Ans t (EC t))
    (stored : Ans t (Option t.Record)) (bundle : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT))
    (h1 : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = false) :
    aliceStep o a b (.ok true) identity stored bundle key enc = (.error o.badSignature,
        .start) := by
  simp [aliceStep, liftExcept, h1]; rfl

/-- The model's step for Alice when the signature of the Kyber prekey does not verify. -/
private theorem aliceStep_badSig2 {t : Types} (o : Ops t) (a b : t.Addr) (identity : Ans t (EC t))
    (stored : Ans t (Option t.Record)) (bundle : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT))
    (h1 : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = true)
    (h2 : o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig = false) :
    aliceStep o a b (.ok true) identity stored bundle key enc = (.error o.badSignature,
        .start) := by
  simp [aliceStep, liftExcept, h1, h2]; rfl

/-- The model's step for Alice when her session store returns an error. -/
private theorem aliceStep_storedErr {t : Types} (o : Ops t) (a b : t.Addr) (identity : Ans t (EC t))
    (e : t.Err) (bundle : Bundle t) (key : Ans t (EC t))
    (enc : Ans t (t.Bytes × t.CT))
    (h1 : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = true)
    (h2 : o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig = true) :
    aliceStep o a b (.ok true) identity (.error e) bundle key enc = (.error e, .start) := by
  simp [aliceStep, liftExcept, h1, h2]; rfl

/-- The model's step for Alice when her identity store returns an error. -/
private theorem aliceStep_identityErr {t : Types} (o : Ops t) (a b : t.Addr) (e : t.Err)
    (session : Option t.Record) (bundle : Bundle t) (ek : EC t)
    (enc : Ans t (t.Bytes × t.CT))
    (h1 : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = true)
    (h2 : o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig = true) :
    aliceStep o a b (.ok true) (.error e) (.ok session) bundle (.ok ek) enc =
      (.error e, .generated) := by
  simp [aliceStep, liftExcept, h1, h2]; rfl

/-- The model's step for Alice when every store and the account check return: her core. -/
private theorem aliceStep_core {t : Types} (o : Ops t) (a b : t.Addr) (ik : EC t)
    (session : Option t.Record) (bundle : Bundle t) (ek : EC t)
    (enc : Ans t (t.Bytes × t.CT))
    (h1 : o.verify bundle.identity (o.encodeEC bundle.signed) bundle.signedSig = true)
    (h2 : o.verify bundle.identity (o.encodePQ bundle.kyber) bundle.kyberSig = true)
    (self : Bool) (ha : o.account ik.1 a bundle.identity b = .ok self) :
    aliceStep o a b (.ok true) (.ok ik) (.ok session) bundle (.ok ek) enc =
      let p : AParams t := ⟨ik, ek, bundle.identity, bundle.signed, bundle.one,
        bundle.signed, bundle.kyber, self⟩
      ((aliceCore o p enc).1.map (fun x => ⟨p, x.1, x.2.1⟩), (aliceCore o p enc).2) := by
  simp only [ExceptT.stM_eq, aliceStep, liftExcept, h1, ↓reduceIte, h2, bind_pure_comp,
    ExceptT.map_mk, pure_bind, ha, ExceptT.bind_throw, ExceptT.run_bind, ExceptT.run_mk]
  generalize aliceCore o _ enc = q
  rcases q with ⟨r, x⟩
  rfl

/-- Alice's core when the first agreement returns an error. -/
private theorem aliceCore_dh1 {t : Types} (o : Ops t) (p : AParams t) (enc : Ans t
    (t.Bytes × t.CT)) (e : t.Err)
    (h1 : o.agree p.identity.2 p.signed = .error e) :
    aliceCore o p enc = (.error e, .generated) := by
  simp [aliceCore, liftExcept, h1]; rfl

/-- Alice's core when the second agreement returns an error. -/
private theorem aliceCore_dh2 {t : Types} (o : Ops t) (p : AParams t) (enc : Ans t
    (t.Bytes × t.CT)) (e : t.Err)
    (d1 : t.Bytes) (h1 : o.agree p.identity.2 p.signed = .ok d1)
    (h2 : o.agree p.base.2 p.remote = .error e) :
    aliceCore o p enc = (.error e, .generated) := by
  simp [aliceCore, liftExcept, h1, h2]; rfl

/-- Alice's core when the third agreement returns an error. -/
private theorem aliceCore_dh3 {t : Types} (o : Ops t) (p : AParams t) (enc : Ans t
    (t.Bytes × t.CT)) (e : t.Err)
    (d1 d2 : t.Bytes) (h1 : o.agree p.identity.2 p.signed = .ok d1)
    (h2 : o.agree p.base.2 p.remote = .ok d2) (h3 : o.agree p.base.2 p.signed = .error e) :
    aliceCore o p enc = (.error e, .generated) := by
  simp [aliceCore, liftExcept, h1, h2, h3]; rfl

/-- Alice's core when the agreement with the one-time prekey returns an error. -/
private theorem aliceCore_dh4 {t : Types} (o : Ops t) (p : AParams t) (enc : Ans t
    (t.Bytes × t.CT)) (e : t.Err)
    (d1 d2 d3 : t.Bytes) (h1 : o.agree p.identity.2 p.signed = .ok d1)
    (h2 : o.agree p.base.2 p.remote = .ok d2) (h3 : o.agree p.base.2 p.signed = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree p.base.2 k) = .error e) :
    aliceCore o p enc = (.error e, .generated) := by
  rcases hone : p.one with _ | k
  · simp only [ExceptT.stM_eq, hone, Option.mapM_none, Except.pure_apply, reduceCtorEq] at h4
  · rw [hone] at h4
    rcases h : o.agree p.base.2 k with e' | d
    · simp only [ExceptT.stM_eq, Option.mapM_some, h, Except.map_error, Except.error.injEq] at h4
      subst h4
      simp [aliceCore, liftExcept, h1, h2, h3, hone, h]; rfl
    · simp only [ExceptT.stM_eq, Option.mapM_some, h, Except.map_ok, reduceCtorEq] at h4

/-- Alice's core when the encapsulation returned an error. -/
private theorem aliceCore_enc {t : Types} (o : Ops t) (p : AParams t) (e : t.Err)
    (d1 d2 d3 : t.Bytes) (d4 : Option t.Bytes) (h1 : o.agree p.identity.2 p.signed = .ok d1)
    (h2 : o.agree p.base.2 p.remote = .ok d2) (h3 : o.agree p.base.2 p.signed = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree p.base.2 k) = .ok d4) :
    aliceCore o p (.error e) = (.error e, .encapsulated) := by
  rcases hone : p.one with _ | k
  · simp [aliceCore, liftExcept, h1, h2, h3, hone]; rfl
  · rw [hone] at h4
    rcases h : o.agree p.base.2 k with e' | d
    · simp only [ExceptT.stM_eq, Option.mapM_some, h, Except.map_error, reduceCtorEq] at h4
    · simp [aliceCore, liftExcept, h1, h2, h3, hone, h]; rfl

/-- Alice's core when every primitive returns a value. -/
private theorem aliceCore_ok {t : Types} (o : Ops t) (p : AParams t) (ss : t.Bytes) (ct : t.CT)
    (keys : Keys t)
    (d1 d2 d3 : t.Bytes) (d4 : Option t.Bytes) (h1 : o.agree p.identity.2 p.signed = .ok d1)
    (h2 : o.agree p.base.2 p.remote = .ok d2) (h3 : o.agree p.base.2 p.signed = .ok d3)
    (h4 : p.one.mapM (fun k => o.agree p.base.2 k) = .ok d4)
    (hk : o.derive d1 d2 d3 d4 ss = .ok keys) :
    aliceCore o p (.ok (ss, ct)) = (.ok (keys, ct, (d1, d2, d3, d4, ss)), .encapsulated) := by
  rcases hone : p.one with _ | k
  · simp only [ExceptT.stM_eq, hone, Option.mapM_none, Except.pure_apply, Except.ok.injEq] at h4
    subst h4
    simp [aliceCore, liftExcept, h1, h2, h3, hone, hk]; rfl
  · rw [hone] at h4
    rcases h : o.agree p.base.2 k with e' | d
    · simp only [ExceptT.stM_eq, Option.mapM_some, h, Except.map_error, reduceCtorEq] at h4
    · simp only [ExceptT.stM_eq, Option.mapM_some, h, Except.map_ok, Except.ok.injEq] at h4
      subst h4
      simp [aliceCore, liftExcept, h1, h2, h3, hone, h, hk]; rfl

end Protocols.Models.PQXDHGen

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- A bind of `CallerM` that returns a value: what its first step returned. -/
private theorem callerM_bind_inv {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β) (s : σ)
    (v : Except error.SignalProtocolError β × σ) (h : (ExceptT.run (x >>= f)) s = .ok v) :
    ∃ r s₁, (ExceptT.run x) s = .ok (r, s₁) ∧
      match r with
      | .ok a => (ExceptT.run (f a)) s₁ = .ok v
      | .error e => v = (.error e, s₁) := by
  rw [ExceptT.run_bind] at h
  change StateT.run (ExceptT.run x >>= _) s = _ at h
  rw [StateT.run_bind] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h
  refine ⟨r, s₁, h1, ?_⟩
  cases r with
  | error e =>
    simp [pure_tc_eq] at h2
    exact h2.symm
  | ok a => exact h2

/-- A lifted `Result` that returns a value returned that value and left the state. -/
private theorem callerM_run_liftM_inv {σ α : Type} (x : Result α) (s : σ)
    (r : Except error.SignalProtocolError α) (s₁ : σ)
    (h : (ExceptT.run (liftM x : CallerM σ α)) s = .ok (r, s₁)) :
    ∃ a, x = .ok a ∧ r = .ok a ∧ s₁ = s := by
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk] at h
  change (StateT.map Except.ok (StateT.lift x)) s = _ at h
  simp only [StateT.map, StateT.lift, bind_tc_eq, pure_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := h
  obtain ⟨a', h3, h4⟩ := h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h2 h4
  obtain ⟨rfl, rfl⟩ := h4
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨a', h3, rfl, rfl⟩

/-- A step of `CallerM` that returns an error stops the run with that error and its state. -/
private theorem callerM_run_bind_error {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (e : error.SignalProtocolError) (hx : (ExceptT.run x) s = .ok (.error e, s₁)) :
    (ExceptT.run (x >>= f)) s = .ok (.error e, s₁) := by
  rw [ExceptT.run_bind]
  change StateT.run (ExceptT.run x >>= _) s = _
  rw [StateT.run_bind]
  have hx' : StateT.run (ExceptT.run x) s = .ok (.error e, s₁) := hx
  rw [hx']
  simp [bind_tc_eq]
  rfl

/-- A bind on a lifted `Result` that returns a value: the lifted computation returned. -/
private theorem callerM_bind_liftM_inv {σ α β : Type} (x : Result α) (f : α → CallerM σ β)
    (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : (ExceptT.run ((liftM x : CallerM σ α) >>= f)) s = .ok v) :
    ∃ a, x = .ok a ∧ (ExceptT.run (f a)) s = .ok v := by
  obtain ⟨r, s₁, h1, h2⟩ := callerM_bind_inv _ _ _ _ h
  obtain ⟨a, hx, rfl, rfl⟩ := callerM_run_liftM_inv _ _ _ _ h1
  exact ⟨a, hx, h2⟩

/-- A bind on `updateFromCall` that returns a value: what the call returned. -/
private theorem callerM_bind_update_inv {σ α β : Type} (g : σ → Result (Answer α × σ))
    (f : α → CallerM σ β) (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : (ExceptT.run (updateFromCall g >>= f)) s = .ok v) :
    ∃ res s₁, g s = .ok (res, s₁) ∧
      match res with
      | .Ok a => (ExceptT.run (f a)) s₁ = .ok v
      | .Err e => v = (.error e, s₁) := by
  obtain ⟨r, s₁, h1, h2⟩ := callerM_bind_inv _ _ _ _ h
  simp only [updateFromCall, ExceptT.run_mk, bind_eq_ok_iff] at h1
  obtain ⟨⟨res, s'⟩, hg, h3⟩ := h1
  have h3' : (answerExcept res, s') = (r, s₁) := by simpa [pure_tc_eq] using h3
  simp only [Prod.mk.injEq] at h3'
  obtain ⟨rfl, rfl⟩ := h3'
  refine ⟨res, s', hg, ?_⟩
  cases res <;> exact h2

/-- A bind on the answer `Ok a` runs the continuation on `a`. -/
private theorem callerM_bind_answer_ok {σ α β : Type} (a : α) (f : α → CallerM σ β)
    (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : (ExceptT.run (liftExcept (answerExcept (.Ok a : Answer α)) >>= f)) s = .ok v) :
    (ExceptT.run (f a)) s = .ok v := by
  rw [← h]
  exact (CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _)).symm

/-- A bind on the answer `Err e` returns the error `e` and leaves the state. -/
private theorem callerM_bind_answer_err {σ α β : Type} (e : error.SignalProtocolError)
    (f : α → CallerM σ β) (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : (ExceptT.run (liftExcept (answerExcept (.Err e : Answer α)) >>= f)) s = .ok v) :
    v = (.error e, s) := by
  have h' := callerM_run_bind_error (liftExcept (answerExcept (.Err e : Answer α)) : CallerM σ α)
    f s s e rfl
  rw [h'] at h
  simpa using h.symm

/-- `pure a` returns `a` and leaves the state. -/
private theorem callerM_run_pure_inv {σ α : Type} (a : α) (s : σ)
    (v : Except error.SignalProtocolError α × σ)
    (h : (ExceptT.run (pure a : CallerM σ α)) s = .ok v) : v = (.ok a, s) := by
  rw [CallerM.run_pure] at h
  have : ((Except.ok a, s) : Except error.SignalProtocolError α × σ) = v := by simpa using h
  exact this.symm

/-- What `reject_pre_kyber_version` returns when it returns. -/
private theorem reject_inv (m : protocol.PreKeySignalMessage)
    (r : core.result.Result Unit error.SignalProtocolError)
    (h : session_core.reject_pre_kyber_version m = .ok r) :
    (m.message_version = protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION ∧
      ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "X3DH no longer supported") =
        .ok s ∧ r = .Err (.InvalidMessage protocol.CiphertextMessageType.PreKey s)) ∨
    (m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION ∧ r = .Ok ()) := by
  by_cases hv : m.message_version = protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION
  · left
    refine ⟨hv, ?_⟩
    simp only [session_core.reject_pre_kyber_version,
      protocol.PreKeySignalMessage.impl.message_version, hv,
      bind_eq_ok_iff] at h
    obtain ⟨a, ha, h⟩ := h
    simp only [Result.ok.injEq] at ha
    subst ha
    simp only [↓reduceIte, bind_eq_ok_iff, Result.ok.injEq] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨s, hs, rfl⟩
  · right
    refine ⟨hv, ?_⟩
    rw [session_core.reject_pre_kyber_version_ok m hv] at h
    simpa using h.symm

/-- What `required_kyber_pre_key_id` returns when it returns. -/
private theorem kyberId_inv (m : protocol.PreKeySignalMessage)
    (r : core.result.Result state.kyber_prekey.KyberPreKeyId error.SignalProtocolError)
    (h : session_core.required_kyber_pre_key_id m = .ok r) :
    (m.kyber_payload = none ∧
      ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq pre-key ID") =
        .ok s ∧ r = .Err (.InvalidMessage protocol.CiphertextMessageType.PreKey s)) ∨
    (∃ p, m.kyber_payload = some p ∧ r = .Ok p.pre_key_id) := by
  rcases hp : m.kyber_payload with _ | p
  · left
    refine ⟨rfl, ?_⟩
    simp only [session_core.required_kyber_pre_key_id,
      protocol.PreKeySignalMessage.kyber_pre_key_id, hp, core.option.Option.as_ref,
      core.option.Option.map, bind_eq_ok_iff, Aeneas.Std.bind_ok] at h
    simp only [Result.ok.injEq] at h
    obtain ⟨s, hs, rfl⟩ := h
    exact ⟨s, hs, rfl⟩
  · right
    refine ⟨p, rfl, ?_⟩
    rw [session_core.required_kyber_pre_key_id_some m p hp] at h
    simpa using h.symm

/-- `wireFrom` inverts `wireRep`. -/
private theorem wireFrom_wireRep (m : protocol.PreKeySignalMessage) : wireFrom (wireRep m) = m := by
  rcases m with ⟨v, r, p, s, kp, b, ik, msg, ser⟩
  rcases kp with _ | ⟨i, c⟩ <;> rfl

/-- `returnedOr` reads a computation that returns. -/
private theorem returnedOr_eq_of_ok {α : Type} {x : Result α} {a fallback : α}
    (h : x = .ok a) : returnedOr x fallback = a := by
  subst h
  rfl

/-- `returnedOr` reads the image of a computation that returns. -/
private theorem returnedOr_map_eq_of_ok {α β : Type} (g : α → β) {x : Result α} {a : α}
    {fallback : β} (h : x = .ok a) : returnedOr (g <$> x) fallback = g a := by
  subst h
  rw [← bind_pure_comp, bind_tc_eq, Aeneas.Std.bind_ok, pure_tc_eq]
  rfl

/-- The instance's agreement on an agreement that returns a value. -/
private theorem codeOps_agree_ok (P : Params Rand Msg C IdC IdK) (sk : ECPriv) (pk : ECPub)
    (d : Slice U8) (h : curve.PrivateKey.calculate_agreement sk pk = .ok (.Ok d)) :
    (codeOps P).agree sk pk = .ok d :=
  returnedOr_map_eq_of_ok curveAnswer h

/-- The instance's agreement on an agreement that returns an error. -/
private theorem codeOps_agree_err (P : Params Rand Msg C IdC IdK) (sk : ECPriv) (pk : ECPub)
    (e : libsignal_core.curve.CurveError) (v : error.SignalProtocolError)
    (h : curve.PrivateKey.calculate_agreement sk pk = .ok (.Err e))
    (hv : error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v) :
    (codeOps P).agree sk pk = .error v := by
  have : (codeOps P).agree sk pk = .error (curveErr e) := returnedOr_map_eq_of_ok curveAnswer h
  rw [this, curveErr, returnedOr_eq_of_ok hv]

/-- The instance's decapsulation on a decapsulation that returns. -/
private theorem codeOps_decaps (P : Params Rand Msg C IdC IdK) (sk : PQPriv) (ct : Slice U8)
    (r : core.result.Result (Slice U8) error.SignalProtocolError)
    (h : kem.KeySecret.decapsulate sk ct = .ok r) :
    (codeOps P).decaps sk ct = answerExcept r :=
  returnedOr_map_eq_of_ok answerExcept h

/-- The instance's derivation when the input and the derivation return. -/
private theorem codeOps_derive (P : Params Rand Msg C IdC IdK) (d1 d2 d3 : Slice U8)
    (d4 : Option (Slice U8)) (ss km : Slice U8) (hk : HandshakeKeys)
    (hkdf : kdfInput d1 d2 d3 d4 ss = .ok km) (hder : pqxdh.HandshakeKeys.derive km = .ok hk) :
    (codeOps P).derive d1 d2 d3 d4 ss = .ok (keyRep hk) :=
  returnedOr_eq_of_ok (by simp only [hkdf, Aeneas.Std.bind_ok, hder, pure_tc_eq])

/-- The malformed-message error when `to_owned` returns. -/
private theorem invalidPreKeyMessage_eq (s : Str) (t : String)
    (h : Str.Insts.AllocBorrowToOwnedString.to_owned s = .ok t) :
    invalidPreKeyMessage s = .InvalidMessage protocol.CiphertextMessageType.PreKey t :=
  returnedOr_eq_of_ok (by simp only [h, Aeneas.Std.bind_ok, pure_tc_eq])

/-- The model's parameters for Bob's parameter record. -/
private abbrev bparams (rp : pqxdh.RecipientParameters) :
    Protocols.Models.PQXDHGen.BParams codeTypes :=
  ⟨idRep rp.our_identity_key_pair, ecRep rp.our_signed_pre_key_pair,
   rp.our_one_time_pre_key_pair.map ecRep, pqRep rp.our_kyber_pre_key_pair,
   rp.their_identity_key.public_key, rp.their_ephemeral_key, rp.their_kyber_ciphertext,
   rp.self_session⟩

/-- Bob's entry point and the model's core return related answers. -/
private theorem bobCore_of_accept (P : Params Rand Msg C IdC IdK) (rp : pqxdh.RecipientParameters)
    (res : core.result.Result pqxdh.HandshakeKeys error.SignalProtocolError)
    (h : pqxdh.pqxdh_accept rp = .ok res) :
    (answerExcept res).map keyRep =
      (Protocols.Models.PQXDHGen.bobCore (codeOps P) (bparams rp)).map Prod.fst := by
  rcases accept_cases rp res h with
    ⟨hb, s, hs, rfl⟩ | ⟨hb, e, v, h1, hv, rfl⟩ | ⟨hb, d1, e, v, h1, -, h2, hv, rfl⟩ |
    ⟨hb, d1, d2, e, v, h1, h2, -, h3, hv, rfl⟩ |
    ⟨hb, opk, d1, d2, d3, e, v, hopk, h1, h2, h3, -, h4, hv, rfl⟩ |
    ⟨hb, d1, d2, d3, d4, e, ⟨h1, h2, h3, h4⟩, -, hdec, rfl⟩ |
    ⟨hb, d1, d2, d3, d4, ss, km, hk, ⟨h1, h2, h3, h4⟩, hdec, hkdf, hder, rfl⟩
  · rw [Protocols.Models.PQXDHGen.bobCore_badBase _ _ (returnedOr_eq_of_ok hb)]
    change Except.error _ = Except.error (invalidPreKeyMessage _)
    rw [invalidPreKeyMessage_eq _ _ hs]
  · rw [Protocols.Models.PQXDHGen.bobCore_dh1 _ _ v (returnedOr_eq_of_ok hb)
      (codeOps_agree_err P _ _ e v h1 hv)]
    rfl
  · rw [Protocols.Models.PQXDHGen.bobCore_dh2 _ _ d1 v (returnedOr_eq_of_ok hb)
      (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_err P _ _ e v h2 hv)]
    rfl
  · rw [Protocols.Models.PQXDHGen.bobCore_dh3 _ _ d1 d2 v (returnedOr_eq_of_ok hb)
      (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
      (codeOps_agree_err P _ _ e v h3 hv)]
    rfl
  · have h4' : (bparams rp).one.mapM (fun k => (codeOps P).agree k.2 (bparams rp).base) =
        .error v := by
      simp only [hopk]
      erw [Option.map_some, Option.mapM_some, codeOps_agree_err P _ _ e v h4 hv]
      rfl
    rw [Protocols.Models.PQXDHGen.bobCore_dh4 _ _ d1 d2 d3 v (returnedOr_eq_of_ok hb)
      (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
      (codeOps_agree_ok P _ _ d3 h3) h4']
    rfl
  · have h4' : (bparams rp).one.mapM (fun k => (codeOps P).agree k.2 (bparams rp).base) =
        .ok d4 := by
      rcases hopk : rp.our_one_time_pre_key_pair with _ | opk
      · simp only [hopk] at h4
        subst h4
        simp only [hopk]
        rfl
      · simp only [hopk] at h4
        obtain ⟨d, h4, rfl⟩ := h4
        simp only [hopk]
        erw [Option.map_some, Option.mapM_some, codeOps_agree_ok P _ _ d h4]
        rfl
    rw [Protocols.Models.PQXDHGen.bobCore_decaps _ _ d1 d2 d3 d4 e (returnedOr_eq_of_ok hb)
      (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
      (codeOps_agree_ok P _ _ d3 h3) h4' (codeOps_decaps P _ _ _ hdec)]
    rfl
  · have h4' : (bparams rp).one.mapM (fun k => (codeOps P).agree k.2 (bparams rp).base) =
        .ok d4 := by
      rcases hopk : rp.our_one_time_pre_key_pair with _ | opk
      · simp only [hopk] at h4
        subst h4
        simp only [hopk]
        rfl
      · simp only [hopk] at h4
        obtain ⟨d, h4, rfl⟩ := h4
        simp only [hopk]
        erw [Option.map_some, Option.mapM_some, codeOps_agree_ok P _ _ d h4]
        rfl
    rw [Protocols.Models.PQXDHGen.bobCore_ok _ _ d1 d2 d3 d4 ss (keyRep hk)
      (returnedOr_eq_of_ok hb)
      (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
      (codeOps_agree_ok P _ _ d3 h3) h4' (codeOps_decaps P _ _ _ hdec)
      (codeOps_derive P d1 d2 d3 d4 ss km hk hkdf hder)]
    rfl

/-- If `required_kyber_ciphertext` returns on a message with the Kyber payload `p`, its result is
`Ok` of the ciphertext of `p`. -/
private theorem ct_inv (m : protocol.PreKeySignalMessage) (p : protocol.KyberPayload)
    (hp : m.kyber_payload = some p)
    (r : core.result.Result (Slice U8) error.SignalProtocolError)
    (h : session_core.required_kyber_ciphertext m = .ok r) : r = .Ok p.ciphertext := by
  have h' := h
  simp only [session_core.required_kyber_ciphertext, protocol.PreKeySignalMessage.kyber_ciphertext,
    hp, bind_eq_ok_iff, Aeneas.Std.bind_ok] at h'
  obtain ⟨s, hs, -⟩ := h'
  rw [session_core.required_kyber_ciphertext_some m p hp s hs] at h
  simpa using h.symm

/-- `Option.mapM` over lifted store answers leaves the state of `CallerM`. -/
private theorem callerM_run_mapM_answer {σ ι α : Type} (o : Option ι) (f : ι → Answer α)
    (s : σ) :
    (ExceptT.run (o.mapM fun i => liftExcept (answerExcept (f i)) : CallerM σ (Option α))) s =
      .ok (o.mapM (fun i => answerExcept (f i)), s) := by
  cases o with
  | none => rfl
  | some i =>
    change ExceptT.run (liftExcept (answerExcept (f i)) >>= fun a => pure (some a) :
      CallerM σ (Option α)) s = _
    cases hf : f i with
    | Ok a =>
      simp only [answerExcept]
      rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftExcept_ok _ _), CallerM.run_pure]
      simp [Option.mapM_some, hf]
    | Err e =>
      rw [callerM_run_bind_error _ _ _ _ e rfl]
      simp [Option.mapM_some, hf, answerExcept]

/-- The instance's untrusted-identity error when the clone of the address returns. -/
private theorem codeOps_untrusted (P : Params Rand Msg C IdC IdK)
    (a pa : libsignal_core.address.ProtocolAddress)
    (h : libsignal_core.address.ProtocolAddress.Insts.CoreCloneClone.clone a = .ok pa) :
    (codeOps P).untrusted a = .UntrustedIdentity pa :=
  returnedOr_eq_of_ok (by simp only [h, Aeneas.Std.bind_ok]; rfl)

/-- The instance's check of an existing session reads the extracted check on the message. -/
private theorem codeOps_reuse (P : Params Rand Msg C IdC IdK) (m : protocol.PreKeySignalMessage)
    (record r' : state.session.SessionRecord) (res : Answer Bool)
    (h : session_core.reuse_matching_session m record = .ok (res, r')) :
    (codeOps P).reuse (wireRep m) record = (answerExcept res, r') :=
  returnedOr_eq_of_ok (by
    simp only [wireFrom_wireRep, h, Aeneas.Std.bind_ok]; rfl)

/-- What `verify_bundle_signatures` returns when it returns. -/
private theorem verify_inv (B : state.bundle.PreKeyBundle)
    (r : core.result.Result Unit error.SignalProtocolError)
    (h : session_core.verify_bundle_signatures B.identity_key B = .ok r) :
    (∃ s, libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s ∧
      libsignal_core.curve.PublicKey.verify_signature B.identity_key.public_key s
        (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok false ∧
      r = .Err .SignatureValidationFailed) ∨
    (∃ s s₁, libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s ∧
      libsignal_core.curve.PublicKey.verify_signature B.identity_key.public_key s
        (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true ∧
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
        B.kyber_pre_key.public_key = .ok s₁ ∧
      libsignal_core.curve.PublicKey.verify_signature B.identity_key.public_key s₁
        (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok false ∧
      r = .Err .SignatureValidationFailed) ∨
    (∃ s s₁, libsignal_core.curve.PublicKey.serialize B.ec_signed_pre_key.public_key = .ok s ∧
      libsignal_core.curve.PublicKey.verify_signature B.identity_key.public_key s
        (alloc.vec.Vec.deref B.ec_signed_pre_key.signature) = .ok true ∧
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind
        B.kyber_pre_key.public_key = .ok s₁ ∧
      libsignal_core.curve.PublicKey.verify_signature B.identity_key.public_key s₁
        (alloc.vec.Vec.deref B.kyber_pre_key.signature) = .ok true ∧
      r = .Ok ()) := by
  simp only [session_core.verify_bundle_signatures, identity_key.IdentityKey.impl.public_key,
    state.bundle.PreKeyBundle.signed_pre_key_public, state.bundle.PreKeyBundle.kyber_pre_key_public,
    state.bundle.PreKeyBundle.signed_pre_key_signature,
    state.bundle.PreKeyBundle.kyber_pre_key_signature,
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref,
    core.result.Result.Insts.CoreOpsTry.branch, bind_eq_ok_iff, Aeneas.Std.bind_ok] at h
  obtain ⟨s, hs, b, hb, h⟩ := h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    exact Or.inl ⟨s, hs, hb, h.symm⟩
  · simp only [↓reduceIte, bind_eq_ok_iff] at h
    obtain ⟨s₁, hs₁, b₁, hb₁, h⟩ := h
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      exact Or.inr (Or.inl ⟨s, s₁, hs, hb, hs₁, hb₁, h.symm⟩)
    · simp only [↓reduceIte, Result.ok.injEq] at h
      exact Or.inr (Or.inr ⟨s, s₁, hs, hb, hs₁, hb₁, h.symm⟩)

/-- What `choose_initiator_keys` returns when it returns. -/
private theorem choose_inv (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (B : state.bundle.PreKeyBundle) (R s₁ : Rand)
    (res : Answer (ECKeyPair × ECPub × PQPub × Option state.prekey.PreKeyId))
    (h : session_core.choose_initiator_keys rng crng B R = .ok (res, s₁)) :
    ∃ kp, curve.KeyPair.generate rng crng R = .ok (kp, s₁) ∧
      res = .Ok (kp, B.ec_signed_pre_key.public_key, B.kyber_pre_key.public_key, B.pre_key_id) := by
  rw [session_core.choose_initiator_keys_eq] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨⟨kp, s'⟩, hg, h⟩ := h
  have h' : (core.result.Result.Ok (kp, B.ec_signed_pre_key.public_key, B.kyber_pre_key.public_key,
      B.pre_key_id), s') = (res, s₁) := by simpa using h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨kp, hg, rfl⟩

/-- `codeGenerate` reads a key generation that returns. -/
private theorem codeGenerate_eq (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (R s₁ : Rand) (kp : ECKeyPair) (h : curve.KeyPair.generate rng crng R = .ok (kp, s₁)) :
    codeGenerate rng crng R = (.ok (ecRep kp), s₁) :=
  returnedOr_eq_of_ok (by simp only [h, Aeneas.Std.bind_ok]; rfl)

/-- The model's parameters for Alice's parameter record. -/
private abbrev aparams (ip : pqxdh.InitiatorParameters) :
    Protocols.Models.PQXDHGen.AParams codeTypes :=
  ⟨idRep ip.our_identity_key_pair, ecRep ip.our_ephemeral_key_pair,
   ip.their_identity_key.public_key, ip.their_signed_pre_key, ip.their_one_time_pre_key,
   ip.their_ratchet_key, ip.their_kyber_pre_key, ip.self_session⟩

/-- `codeEncaps` reads an encapsulation that returns. -/
private theorem codeEncaps_eq (crng : rand_core_1.CryptoRng Rand) (pk : PQPub) (r r' : Rand)
    (res : core.result.Result (Slice U8 × Slice U8) error.SignalProtocolError)
    (h : kem.KeyPublic.encapsulate crng pk r = .ok (res, r')) :
    codeEncaps crng pk r = (answerExcept res, r') :=
  returnedOr_eq_of_ok (by simp only [h, Aeneas.Std.bind_ok]; rfl)

/-- Alice's entry point and the model's core return related answers and states. -/
private theorem aliceCore_of_initiate (P : Params Rand Msg C IdC IdK)
    (ip : pqxdh.InitiatorParameters) (r₁ r' : Rand)
    (res : core.result.Result InitiatorAgreement error.SignalProtocolError)
    (h : pqxdh.pqxdh_initiate P.rngInst P.cryptoRngInst ip r₁ = .ok (res, r')) :
    ∀ w, w = Protocols.Models.PQXDHGen.aliceCore (codeOps P) (aparams ip)
      (codeEncaps P.cryptoRngInst ip.their_kyber_pre_key r₁).1 →
    (answerExcept res).map (fun ag => (keyRep ag.keys, ag.kyber_ciphertext)) =
        w.1.map (fun x => (x.1, x.2.1)) ∧
      ((w.2 = .generated ∧ r' = r₁) ∨
        (w.2 = .encapsulated ∧ r' = (codeEncaps P.cryptoRngInst ip.their_kyber_pre_key r₁).2)) := by
  intro w hw0
  rcases initiate_cases P.cryptoRngInst P.rngInst ip r₁ r' res h with
    ⟨e, v, h1, hv, rfl, rfl⟩ | ⟨d1, e, v, h1, -, h2, hv, rfl, rfl⟩ |
    ⟨d1, d2, e, v, h1, h2, -, h3, hv, rfl, rfl⟩ |
    ⟨opk, d1, d2, d3, e, v, hopk, h1, h2, h3, -, h4, hv, rfl, rfl⟩ |
    ⟨d1, d2, d3, d4, e, ⟨h1, h2, h3, h4⟩, -, henc, rfl⟩ |
    ⟨d1, d2, d3, d4, ss, ct, km, hk, ⟨h1, h2, h3, h4⟩, henc, hkdf, hder, rfl⟩
  · have hw : w = (.error v, .generated) := hw0.trans <|
      Protocols.Models.PQXDHGen.aliceCore_dh1 (codeOps P) (aparams ip) _ v
          (codeOps_agree_err P _ _ e v h1 hv)
    rw [hw]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have hw : w = (.error v, .generated) := hw0.trans <|
      Protocols.Models.PQXDHGen.aliceCore_dh2 (codeOps P) (aparams ip) _ v d1
          (codeOps_agree_ok P _ _ d1 h1)
        (codeOps_agree_err P _ _ e v h2 hv)
    rw [hw]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have hw : w = (.error v, .generated) := hw0.trans <|
      Protocols.Models.PQXDHGen.aliceCore_dh3 (codeOps P) (aparams ip) _ v d1 d2
          (codeOps_agree_ok P _ _ d1 h1)
        (codeOps_agree_ok P _ _ d2 h2) (codeOps_agree_err P _ _ e v h3 hv)
    rw [hw]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have h4' : (aparams ip).one.mapM (fun k => (codeOps P).agree (aparams ip).base.2 k) =
        .error v := by
      simp only [hopk]
      erw [Option.mapM_some, codeOps_agree_err P _ _ e v h4 hv]
      rfl
    have hw : w = (.error v, .generated) := hw0.trans <|
      Protocols.Models.PQXDHGen.aliceCore_dh4 (codeOps P) (aparams ip) _ v d1 d2 d3
          (codeOps_agree_ok P _ _ d1 h1)
        (codeOps_agree_ok P _ _ d2 h2) (codeOps_agree_ok P _ _ d3 h3) h4'
    rw [hw]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have h4' : (aparams ip).one.mapM (fun k => (codeOps P).agree (aparams ip).base.2 k) =
        .ok d4 := by
      rcases hopk : ip.their_one_time_pre_key with _ | opk
      · simp only [hopk] at h4
        subst h4
        simp only [hopk]
        rfl
      · simp only [hopk] at h4
        obtain ⟨d, h4, rfl⟩ := h4
        simp only [hopk]
        erw [Option.mapM_some, codeOps_agree_ok P _ _ d h4]
        rfl
    have hce := codeEncaps_eq P.cryptoRngInst ip.their_kyber_pre_key r₁ r' _ henc
    have hw : w = (.error e, .encapsulated) := by
      rw [hw0, hce]
      exact Protocols.Models.PQXDHGen.aliceCore_enc (codeOps P) (aparams ip) e d1 d2 d3 d4
        (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
        (codeOps_agree_ok P _ _ d3 h3) h4'
    rw [hw, hce]
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    rfl
  · have h4' : (aparams ip).one.mapM (fun k => (codeOps P).agree (aparams ip).base.2 k) =
        .ok d4 := by
      rcases hopk : ip.their_one_time_pre_key with _ | opk
      · simp only [hopk] at h4
        subst h4
        simp only [hopk]
        rfl
      · simp only [hopk] at h4
        obtain ⟨d, h4, rfl⟩ := h4
        simp only [hopk]
        erw [Option.mapM_some, codeOps_agree_ok P _ _ d h4]
        rfl
    have hce := codeEncaps_eq P.cryptoRngInst ip.their_kyber_pre_key r₁ r' _ henc
    have hw : w = (.ok (keyRep hk, ct, (d1, d2, d3, d4, ss)), .encapsulated) := by
      rw [hw0, hce]
      exact Protocols.Models.PQXDHGen.aliceCore_ok (codeOps P) (aparams ip) ss ct (keyRep hk)
        d1 d2 d3 d4
        (codeOps_agree_ok P _ _ d1 h1) (codeOps_agree_ok P _ _ d2 h2)
        (codeOps_agree_ok P _ _ d3 h3) h4' (codeOps_derive P d1 d2 d3 d4 ss km hk hkdf hder)
    rw [hw, hce]
    refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
    rfl

/-- The instance's signature check reads a check that returns. -/
private theorem codeOps_verify (P : Params Rand Msg C IdC IdK) (pk : ECPub) (msg σ : Slice U8)
    (b : Bool) (h : libsignal_core.curve.PublicKey.verify_signature pk msg σ = .ok b) :
    (codeOps P).verify pk msg σ = b :=
  returnedOr_eq_of_ok h

/-- The instance's curve25519 encoding reads a serialization that returns. -/
private theorem codeOps_encodeEC (P : Params Rand Msg C IdC IdK) (pk : ECPub) (s : Slice U8)
    (h : libsignal_core.curve.PublicKey.serialize pk = .ok s) : (codeOps P).encodeEC pk = s :=
  returnedOr_eq_of_ok h

/-- The instance's Kyber encoding reads a serialization that returns. -/
private theorem codeOps_encodePQ (P : Params Rand Msg C IdC IdK) (pk : PQPub) (s : Slice U8)
    (h : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pk = .ok s) :
    (codeOps P).encodePQ pk = s :=
  returnedOr_eq_of_ok h

/-- Alice's step and the model's step return related values, with the facts of a returned view. -/
private theorem aliceStep_refines' (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand)
    (v : Except error.SignalProtocolError (AliceView Rand) × Rand)
    (hv : aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
      addrA addrB trusted ikpA stored B R = .ok v) :
    ExitRel aliceRep (stateAt P B.kyber_pre_key.public_key R) v
      (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)
        (codeAliceDraw P B.kyber_pre_key.public_key R).1
        (codeAliceDraw P B.kyber_pre_key.public_key R).2) ∧
    ∀ a, v.1 = .ok a →
      a.ekA = a.params.our_ephemeral_key_pair ∧
      a.r₁ = stateAt P B.kyber_pre_key.public_key R .generated ∧ a.r' = v.2 := by
  unfold aliceStep at hv
  have h0 : state.bundle.PreKeyBundle.impl.identity_key B = .ok (.Ok B.identity_key) := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h0 _)] at hv
  have h1 := callerM_bind_answer_ok _ _ _ _ hv
  clear hv
  rcases trusted with tr | e
  swap
  · have h2 := callerM_bind_answer_err e _ _ _ h1
    subst h2
    exact ⟨⟨rfl, rfl⟩, fun a ha => by simp at ha⟩
  have h2 := callerM_bind_answer_ok tr _ _ _ h1
  clear h1
  cases tr
  · obtain ⟨rt, hrt, h3⟩ := callerM_bind_liftM_inv _ _ _ _ h2
    clear h2
    simp only [session_core.require_trusted_identity, Bool.false_eq_true, ↓reduceIte,
      bind_eq_ok_iff, Result.ok.injEq] at hrt
    obtain ⟨pa, hpa, rfl⟩ := hrt
    have h4 := callerM_bind_answer_err _ _ _ _ h3
    subst h4
    refine ⟨⟨?_, rfl⟩, fun a ha => by simp at ha⟩
    change _ = (Except.error ((codeOps P).untrusted addrB))
    rw [codeOps_untrusted P addrB pa hpa]
    rfl
  change ExitRel _ _ _ (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (.ok true)
    _ _ _ _ _) ∧ _
  have h3 : session_core.require_trusted_identity true addrB = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h3 _)] at h2
  have h4 := callerM_bind_answer_ok () _ _ _ h2
  clear h2
  -- the bundle's signatures
  obtain ⟨rv, hrv, h5⟩ := callerM_bind_liftM_inv _ _ _ _ h4
  clear h4
  rcases verify_inv B rv hrv with ⟨s, hs, hb, rfl⟩ | ⟨s, s₁, hs, hb, hs₁, hb₁, rfl⟩ |
    ⟨s, s₁, hs, hb, hs₁, hb₁, rfl⟩
  · have h6 := callerM_bind_answer_err _ _ _ _ h5
    subst h6
    have hv1 : (codeOps P).verify (bundleRep B).identity ((codeOps P).encodeEC (bundleRep B).signed)
        (bundleRep B).signedSig = false := by
      rw [show (bundleRep B).signed = B.ec_signed_pre_key.public_key from rfl,
        codeOps_encodeEC P _ s hs]
      exact codeOps_verify P _ _ _ false hb
    rw [Protocols.Models.PQXDHGen.aliceStep_badSig1 (codeOps P) addrA addrB
      ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)
          (codeAliceDraw P B.kyber_pre_key.public_key R).1
      (codeAliceDraw P B.kyber_pre_key.public_key R).2 hv1]
    exact ⟨⟨rfl, rfl⟩, fun a ha => by simp at ha⟩
  · have h6 := callerM_bind_answer_err _ _ _ _ h5
    subst h6
    have hv1 : (codeOps P).verify (bundleRep B).identity ((codeOps P).encodeEC (bundleRep B).signed)
        (bundleRep B).signedSig = true := by
      rw [show (bundleRep B).signed = B.ec_signed_pre_key.public_key from rfl,
        codeOps_encodeEC P _ s hs]
      exact codeOps_verify P _ _ _ true hb
    have hv2 : (codeOps P).verify (bundleRep B).identity ((codeOps P).encodePQ (bundleRep B).kyber)
        (bundleRep B).kyberSig = false := by
      rw [show (bundleRep B).kyber = B.kyber_pre_key.public_key from rfl,
        codeOps_encodePQ P _ s₁ hs₁]
      exact codeOps_verify P _ _ _ false hb₁
    rw [Protocols.Models.PQXDHGen.aliceStep_badSig2 (codeOps P) addrA addrB
      ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)
          (codeAliceDraw P B.kyber_pre_key.public_key R).1
      (codeAliceDraw P B.kyber_pre_key.public_key R).2 hv1 hv2]
    exact ⟨⟨rfl, rfl⟩, fun a ha => by simp at ha⟩
  have h6 := callerM_bind_answer_ok () _ _ _ h5
  clear h5
  have hv1 : (codeOps P).verify (bundleRep B).identity ((codeOps P).encodeEC (bundleRep B).signed)
      (bundleRep B).signedSig = true := by
    rw [show (bundleRep B).signed = B.ec_signed_pre_key.public_key from rfl,
      codeOps_encodeEC P _ s hs]
    exact codeOps_verify P _ _ _ true hb
  have hv2 : (codeOps P).verify (bundleRep B).identity ((codeOps P).encodePQ (bundleRep B).kyber)
      (bundleRep B).kyberSig = true := by
    rw [show (bundleRep B).kyber = B.kyber_pre_key.public_key from rfl,
      codeOps_encodePQ P _ s₁ hs₁]
    exact codeOps_verify P _ _ _ true hb₁
  -- the stored session
  rcases stored with prev | e
  swap
  · have h7 := callerM_bind_answer_err _ _ _ _ h6
    subst h7
    change ExitRel _ _ _ (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (.ok true)
      _ (.error e) _ _ _) ∧ _
    rw [Protocols.Models.PQXDHGen.aliceStep_storedErr (codeOps P) addrA addrB
      ((answerExcept ikpA).map idRep) e (bundleRep B)
          (codeAliceDraw P B.kyber_pre_key.public_key R).1
      (codeAliceDraw P B.kyber_pre_key.public_key R).2 hv1 hv2]
    exact ⟨⟨rfl, rfl⟩, fun a ha => by simp at ha⟩
  have h7 := callerM_bind_answer_ok prev _ _ _ h6
  clear h6
  change ExitRel _ _ _ (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (.ok true)
    _ (.ok prev) _ _ _) ∧ _
  obtain ⟨-, -, h7⟩ := callerM_bind_liftM_inv _ _ _ _ h7
  -- key generation
  obtain ⟨res, s₁, hch, h8⟩ := callerM_bind_update_inv _ _ _ _ h7
  clear h7
  obtain ⟨kp, hgen, rfl⟩ := choose_inv _ _ B R s₁ res hch
  dsimp only at h8
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_get _)] at h8
  have hcg := codeGenerate_eq P.rngInst P.cryptoRngInst R s₁ kp hgen
  have hz : codeAliceDraw P B.kyber_pre_key.public_key R =
      (.ok (ecRep kp), (codeEncaps P.cryptoRngInst B.kyber_pre_key.public_key s₁).1) := by
    simp only [codeAliceDraw, hcg]
  have hsG : stateAt P B.kyber_pre_key.public_key R .generated = s₁ := by
    simp only [stateAt, hcg]
  have hsE : stateAt P B.kyber_pre_key.public_key R .encapsulated =
      (codeEncaps P.cryptoRngInst B.kyber_pre_key.public_key s₁).2 := by
    simp only [stateAt, hcg]
  rw [hz]
  -- the identity key pair
  rcases ikpA with ikp | e
  swap
  · have h9 := callerM_bind_answer_err _ _ _ _ h8
    subst h9
    change ExitRel _ _ _ (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (.ok true)
      (.error e) (.ok prev) _ _ _) ∧ _
    rw [Protocols.Models.PQXDHGen.aliceStep_identityErr (codeOps P) addrA addrB e prev (bundleRep B)
      (ecRep kp) (codeEncaps P.cryptoRngInst B.kyber_pre_key.public_key s₁).1 hv1 hv2]
    exact ⟨⟨rfl, hsG.symm⟩, fun a ha => by simp at ha⟩
  have h9 := callerM_bind_answer_ok ikp _ _ _ h8
  clear h8
  change ExitRel _ _ _ (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (.ok true)
    (.ok (idRep ikp)) (.ok prev) _ _ _) ∧ _
  have hcl := kem.Key.clone_eq kem.Public.Insts.Libsignal_protocolKemKeyKind
    B.kyber_pre_key.public_key
  have hik : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hcl _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hik _)] at h9
  obtain ⟨b, hb, h10⟩ := callerM_bind_liftM_inv _ _ _ _ h9
  clear h9
  have hpar : pqxdh.InitiatorParameters.new ikp kp B.identity_key B.ec_signed_pre_key.public_key
      B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key b =
      .ok { our_identity_key_pair := ikp, our_ephemeral_key_pair := kp
            their_identity_key := B.identity_key
            their_signed_pre_key := B.ec_signed_pre_key.public_key
            their_one_time_pre_key := none
            their_ratchet_key := B.ec_signed_pre_key.public_key
            their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := rfl
  have hpk : state.bundle.PreKeyBundle.impl.pre_key_public B = .ok (.Ok B.pre_key_public) := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpk _)] at h10
  have h11 := callerM_bind_answer_ok _ _ _ _ h10
  clear h10
  obtain ⟨params, hparams, h12⟩ := callerM_bind_liftM_inv _ _ _ _ h11
  clear h11
  have hpe : params =
      { our_identity_key_pair := ikp, our_ephemeral_key_pair := kp
        their_identity_key := B.identity_key
        their_signed_pre_key := B.ec_signed_pre_key.public_key
        their_one_time_pre_key := B.pre_key_public
        their_ratchet_key := B.ec_signed_pre_key.public_key
        their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } := by
    rcases hB : B.pre_key_public with _ | key
    · simp only [hB] at hparams
      have : (Result.ok _ : Result pqxdh.InitiatorParameters) = .ok params := hparams
      simp only [Result.ok.injEq] at this
      exact this.symm
    · simp only [hB] at hparams
      have : (Result.ok _ : Result pqxdh.InitiatorParameters) = .ok params := hparams
      simp only [Result.ok.injEq] at this
      exact this.symm
  subst hpe
  obtain ⟨res, r', hinit, h13⟩ := callerM_bind_update_inv _ _ _ _ h12
  clear h12
  have ha : (codeOps P).account (idRep ikp).1 addrA (bundleRep B).identity addrB = .ok b :=
    returnedOr_map_eq_of_ok Except.ok hb
  rw [Protocols.Models.PQXDHGen.aliceStep_core (codeOps P) addrA addrB (idRep ikp) prev
    (bundleRep B) (ecRep kp) (codeEncaps P.cryptoRngInst B.kyber_pre_key.public_key s₁).1
    hv1 hv2 b ha]
  dsimp only
  generalize hWdef : Protocols.Models.PQXDHGen.aliceCore (codeOps P)
    { identity := idRep ikp, base := ecRep kp, remote := (bundleRep B).identity,
      signed := (bundleRep B).signed, one := (bundleRep B).one, ratchet := (bundleRep B).signed,
      kyber := (bundleRep B).kyber, sameAccount := b }
    (codeEncaps P.cryptoRngInst B.kyber_pre_key.public_key s₁).1 = W
  have hcore := aliceCore_of_initiate P _ s₁ r' res hinit W hWdef.symm
  obtain ⟨hW1, hW2⟩ := hcore
  have hst : r' = stateAt P B.kyber_pre_key.public_key R W.2 := by
    rcases hW2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [h, hsG]
    · rw [h, hsE]
  rcases res with ag | e
  · dsimp only at h13
    rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_get _)] at h13
    rw [callerM_run_pure_inv _ _ _ h13]
    rcases W with ⟨we | ⟨keys, ct, km⟩, wx⟩
    · cases hW1
    · simp only [answerExcept, Except.map] at hW1
      injection hW1 with hW1
      injection hW1 with hk hc
      subst hk
      subst hc
      exact ⟨⟨rfl, hst⟩, fun a ha => by
        simp only [Except.ok.injEq] at ha
        subst ha
        exact ⟨rfl, hsG.symm, rfl⟩⟩
  · dsimp only at h13
    subst h13
    rcases W with ⟨we | ⟨keys, ct, km⟩, wx⟩
    · simp only [answerExcept, Except.map] at hW1
      injection hW1 with hW1
      subst hW1
      exact ⟨⟨rfl, hst⟩, fun a ha => by simp at ha⟩
    · cases hW1

/-- A bind on a lifted `Result` refines a model when each returned value does. -/
private theorem refines_liftResult_bind {α γ η : Type} (x : Result α)
    (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop) (y : ProbComp η)
    (h : ∀ a, x = .ok a → Refines (k a) S y) : Refines (liftResult x >>= k) S y := by
  have := refines_bind (liftResult x) (fun a (_ : Unit) => x = .ok a) (pure ()) k S (fun _ => y)
    (refines_step x _ () (fun a ha => ha)) (fun a _ ha => h a ha)
  simpa using this

/-- Two related values refine each other. -/
private theorem refines_pure {γ η : Type} (a : γ) (b : η) (S : γ → η → Prop) (h : S a b) :
    Refines (pure a : RustOracleComp unifSpec γ) S (pure b) := by
  have := refines_step (.ok a) S b (fun a' ha' => by
    simp only [Result.ok.injEq] at ha'
    subst ha'
    exact h)
  simpa using this

/-- Alice's step on a drawn generator state refines the model's step with Alice's draws. -/
private theorem aliceStep_refines_dist' (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) :
    Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB trusted ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  unfold Protocols.Models.PQXDHGen.aliceStepDraw
  refine refines_bind _ _ _ _ _ _
    (refines_draw P.coins (codeAliceDraw P B.kyber_pre_key.public_key)) ?_
  intro r z hz
  subst hz
  rcases hzr : codeAliceDraw P B.kyber_pre_key.public_key r with ⟨k, e⟩
  refine refines_step _ _ _ (fun v hv => ?_)
  have := (aliceStep_refines' P addrA addrB trusted ikpA stored B r v hv).1.1
  rw [hzr] at this
  exact this

/-- The model's message for the honest message. -/
private theorem honest_wireRep (c : CallerInputs) (kp : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (ek : ECKeyPair) (ct : Slice U8) :
    (⟨(inputsRep c).version, Option.map (fun _ => (inputsRep c).oneId) (inputsRep c).opk,
      (inputsRep c).signedId, some ((inputsRep c).kyberId, ct), (ecRep ek).1, (inputsRep c).ikA.1,
      (inputsRep c).tail⟩ : Protocols.Models.PQXDHGen.Wire codeTypes) =
      wireRep (honestMessage c (honestBundle c kp σ₁ σ₂) ek ct) := by
  obtain ⟨_, _, _, _ | _⟩ := c <;> rfl

/-- The model's bundle for the honest bundle. -/
private theorem honest_bundleRep (c : CallerInputs) (kp : PQKeyPair) (σ₁ σ₂ : Slice U8) :
    (⟨(inputsRep c).ikB.1, (inputsRep c).spk.1, (inputsRep c).signedId, σ₁, (pqRep kp).1,
      (inputsRep c).kyberId, σ₂, Option.map Prod.fst (inputsRep c).opk,
      Option.map (fun _ => (inputsRep c).oneId) (inputsRep c).opk⟩ :
      Protocols.Models.PQXDHGen.Bundle codeTypes) = bundleRep (honestBundle c kp σ₁ σ₂) := by
  have h1 : alloc.vec.Vec.deref ({ slice := σ₁ } : alloc.vec.Vec U8) = σ₁ := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have h2 : alloc.vec.Vec.deref ({ slice := σ₂ } : alloc.vec.Vec U8) = σ₂ := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  change _ = @Protocols.Models.PQXDHGen.Bundle.mk codeTypes _ _ _
    (alloc.vec.Vec.deref ({ slice := σ₁ } : alloc.vec.Vec U8)) _ _
    (alloc.vec.Vec.deref ({ slice := σ₂ } : alloc.vec.Vec U8)) _ _
  rw [h1, h2]
  obtain ⟨_, _, _, _ | _⟩ := c <;> rfl

/-- Extracted signing refines the instance's signing draw, with `curveAnswer` on the result. -/
private theorem refines_sign_bind {γ η : Type} (P : Params Rand Msg C IdC IdK) (sk : ECPriv)
    (m : Slice U8)
    (k : core.result.Result (Slice U8) libsignal_core.curve.CurveError →
      RustOracleComp unifSpec γ)
    (l : Except error.SignalProtocolError (Slice U8) → ProbComp η) (S : γ → η → Prop)
    (h : ∀ res, Refines (k res) S (l (curveAnswer res))) :
    Refines (signBytes P sk m >>= k) S ((codeOps P).sign sk m >>= l) := by
  unfold signBytes
  rw [bind_assoc]
  refine refines_bind _ _ _ _ _ _ (refines_draw P.coins (codeSignDraw P sk m)) ?_
  intro r z hz
  subst hz
  rw [bind_assoc]
  refine refines_liftResult_bind _ _ _ _ (fun p hp => ?_)
  obtain ⟨res, r'⟩ := p
  simp only [pure_bind]
  have hz : codeSignDraw P sk m r = curveAnswer res :=
    returnedOr_eq_of_ok (by simp only [hp, Aeneas.Std.bind_ok]; rfl)
  rw [hz]
  exact h res

/-- Alice's run on a drawn generator state refines the model's step with Alice's draws. -/
private theorem aliceSteps_refines_dist (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) :
    Refines ((liftM P.coins : RustOracleComp unifSpec Rand) >>= fun R =>
        liftResult (aliceSteps EntryPoints.extracted P.rngInst P.cryptoRngInst addrA addrB
          trusted ikpA stored B R))
      (fun ao w => ∃ v : Except error.SignalProtocolError (AliceView Rand) × Rand,
        ao = v.1.toOption ∧ w = v.1.map aliceRep ∧
        ∀ a, v.1 = .ok a → a.ekA = a.params.our_ephemeral_key_pair)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  unfold Protocols.Models.PQXDHGen.aliceStepDraw
  refine refines_bind _ _ _ _ _ _
    (refines_draw P.coins (codeAliceDraw P B.kyber_pre_key.public_key)) ?_
  intro r z hz
  subst hz
  rcases hzr : codeAliceDraw P B.kyber_pre_key.public_key r with ⟨kk, e⟩
  refine refines_step _ _ _ (fun ao hao => ?_)
  unfold aliceSteps at hao
  simp only [bind_eq_ok_iff] at hao
  obtain ⟨⟨v1, v2⟩, hv, hao⟩ := hao
  have hao' : v1.toOption = ao := by simpa [pure_tc_eq] using hao
  have := aliceStep_refines' P addrA addrB trusted ikpA stored B r (v1, v2) hv
  rw [hzr] at this
  obtain ⟨⟨h1, -⟩, h2⟩ := this
  exact ⟨(v1, v2), hao'.symm, h1.symm, fun a ha => (h2 a ha).1⟩

/-- **Alice's step refines the model's step, on every input.** On the answers of her stores and the
generator state `R`, whenever the code's step returns a value, it is the model's step on the
representations of the answers, the bundle and the results of the code's own draws on `R`, and the
code's generator state is `stateAt P pk R` applied to the model's exit tag. A returned view holds
Alice's base key pair in
`ekA` and in the parameter record, the state that key generation returned in `r₁`, and the state
that the step returned in `r'`. -/
theorem aliceStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) :
    let x := aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
      addrA addrB trusted ikpA stored B R
    let pk := B.kyber_pre_key.public_key
    let z := codeAliceDraw P pk R
    FaultsOr x (ExitRel aliceRep (stateAt P pk R))
      (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B) z.1 z.2) ∧
    ∀ a s, x = .ok (.ok a, s) →
      a.ekA = a.params.our_ephemeral_key_pair ∧
      a.r₁ = stateAt P pk R .generated ∧ a.r' = s := by
  exact ⟨fun v hv => (aliceStep_refines' P addrA addrB trusted ikpA stored B R v hv).1,
    fun a _ h => (aliceStep_refines' P addrA addrB trusted ikpA stored B R _ h).2 a rfl⟩

/-- **Alice's step refines the model's step on the distribution of her draws.** With the generator
state drawn from `P.coins`, the code's step on the answers of her stores refines the model's
`aliceStepDraw`, which draws with `Ops.aliceDraw` on the Kyber key of the bundle. The relation maps
the code's returned view or error by `aliceRep`. -/
theorem aliceStep_refines_dist (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) :
    Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB trusted ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B)) := by
  exact aliceStep_refines_dist' P addrA addrB trusted ikpA stored B

open libsignal_protocol.state in
/-- A bind of `CallerM` that returns a value: what its first step returned. -/
private theorem recordBind_inv {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β) (s : σ)
    (v : Except error.SignalProtocolError β × σ) (h : (ExceptT.run (x >>= f)) s = .ok v) :
    ∃ r s₁, (ExceptT.run x) s = .ok (r, s₁) ∧
      match r with
      | .ok a => (ExceptT.run (f a)) s₁ = .ok v
      | .error e => v = (.error e, s₁) := by
  rw [ExceptT.run_bind] at h
  change StateT.run (ExceptT.run x >>= _) s = _ at h
  rw [StateT.run_bind] at h
  simp only [bind_tc_eq, bind_eq_ok_iff] at h
  obtain ⟨⟨r, s₁⟩, h1, h2⟩ := h
  refine ⟨r, s₁, h1, ?_⟩
  cases r with
  | error e =>
    simp [pure_tc_eq] at h2
    exact h2.symm
  | ok a => exact h2

open libsignal_protocol.state in
/-- The model's signed prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_signed_of (S : BobStores) (i : state.signed_prekey.SignedPreKeyId)
    (spr : state.signed_prekey.SignedPreKeyRecord) (hi : S.signedPreKey i = .Ok spr)
    (a : Answer ECKeyPair)
    (h : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr = .ok a) :
    (storesRep S).signed i = (answerExcept a).map ecRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

open libsignal_protocol.state in
/-- The model's Kyber prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_kyber_of (S : BobStores) (i : state.kyber_prekey.KyberPreKeyId)
    (kpr : state.kyber_prekey.KyberPreKeyRecord) (hi : S.kyberPreKey i = .Ok kpr)
    (a : Answer PQKeyPair)
    (h : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr = .ok a) :
    (storesRep S).kyber i = (answerExcept a).map pqRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

open libsignal_protocol.state in
/-- The model's one-time prekey for a stored record that `key_pair` decodes to the answer `a`. -/
private theorem storesRep_one_of (S : BobStores) (i : state.prekey.PreKeyId)
    (opr : state.prekey.PreKeyRecord) (hi : S.preKey i = .Ok opr) (a : Answer ECKeyPair)
    (h : state.prekey.PreKeyRecord.key_pair opr = .ok a) :
    (storesRep S).one i = (answerExcept a).map ecRep := by
  simp only [storesRep, hi, answerExcept]
  change Except.map _ (returnedOr (answerExcept <$> _) _) = _
  erw [returnedOr_map_eq_of_ok answerExcept h]
  rfl

open libsignal_protocol.state in
/-- The one-time prekey step of `bobStep`, on a run that returned: the model's lookup of the
one-time prekey returns the corresponding error, or the corresponding decoded pair and the run
continues on it. -/
private theorem oneStep_inv {σ β : Type} (S : BobStores) (m : protocol.PreKeySignalMessage)
    (f : Option ECKeyPair → CallerM σ β) (s : σ) (v : Except error.SignalProtocolError β × σ)
    (h : ExceptT.run ((show CallerM σ (Option ECKeyPair) from
        m.pre_key_id.mapM fun i => do
          let opr ← liftExcept (answerExcept (S.preKey i))
          let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
          liftExcept (answerExcept v)) >>= f) s = .ok v) :
    (∃ e, (wireRep m).oneId.mapM (storesRep S).one = .error e ∧ v = (.error e, s)) ∨
    (∃ opk, (wireRep m).oneId.mapM (storesRep S).one = .ok (opk.map ecRep) ∧
      ExceptT.run (f opk) s = .ok v) := by
  cases hm : m.pre_key_id with
  | none =>
    right
    refine ⟨none, ?_, ?_⟩
    · change m.pre_key_id.mapM (storesRep S).one = _
      rw [hm]
      rfl
    · rw [hm] at h
      change ExceptT.run ((pure none : CallerM σ (Option ECKeyPair)) >>= f) s = .ok v at h
      rwa [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_pure _ _)] at h
  | some i =>
    rw [hm] at h
    change ExceptT.run (((do
        let opr ← liftExcept (answerExcept (S.preKey i))
        let v ← liftM (state.prekey.PreKeyRecord.key_pair opr)
        liftExcept (answerExcept v)) >>= fun a => pure (some a) : CallerM σ (Option ECKeyPair))
      >>= f) s = .ok v at h
    obtain ⟨r, s₁, h1, h2⟩ := recordBind_inv _ _ _ _ h
    obtain ⟨r', s₂, h3, h4⟩ := recordBind_inv _ _ _ _ h1
    have hmo : (wireRep m).oneId.mapM (storesRep S).one =
        (some <$> (storesRep S).one i : Except error.SignalProtocolError _) := by
      change m.pre_key_id.mapM (storesRep S).one = _
      rw [hm]
      rfl
    cases hi : S.preKey i with
    | Err e =>
      rw [hi] at h3
      have h5 := callerM_bind_answer_err _ _ _ _ h3
      simp only [Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      simp only at h4
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      left
      refine ⟨e, ?_, h2⟩
      rw [hmo]
      simp only [storesRep, hi, answerExcept]
      rfl
    | Ok rec =>
      rw [hi] at h3
      have h5 := callerM_bind_answer_ok _ _ _ _ h3
      obtain ⟨a, hkey, h6⟩ := callerM_bind_liftM_inv _ _ _ _ h5
      cases a with
      | Ok pair =>
        simp only [answerExcept] at h6
        rw [CallerM.run_liftExcept_ok] at h6
        simp only [Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        simp only at h4
        have h7 := callerM_run_pure_inv _ _ _ h4
        simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        right
        refine ⟨some pair, ?_, h2⟩
        rw [hmo, storesRep_one_of S i rec hi (.Ok pair) hkey]
        rfl
      | Err e =>
        simp only [answerExcept] at h6
        have h8 : ExceptT.run
            (liftExcept (Except.error e : Except error.SignalProtocolError ECKeyPair) :
              CallerM σ ECKeyPair) s = .ok (.error e, s) := rfl
        rw [h8] at h6
        simp only [Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        simp only [Prod.mk.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        left
        refine ⟨e, ?_, h2⟩
        rw [hmo, storesRep_one_of S i rec hi (.Err e) hkey]
        rfl

open libsignal_protocol.state in
/-- **Bob's step refines the model's step, on every input.** On the answers of his stores, which
return records, Alice's message and his session record, whenever the code's step returns a value,
the model's step on the representations returns the related value: the error or the view, mapped
by `bobRep`, with the same session record. The model's stores are `storesRep S`, which decode the
records. -/
theorem bobStep_refines (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    FaultsOr (bobStep (EntryPoints.extracted : EntryPoints Rand)
        addrA addrB trusted S m record)
      (fun v w => (v.1.map (Option.map bobRep), v.2) = w)
      (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (answerExcept trusted)
        (storesRep S) (wireRep m) record) := by
  intro v hv
  have hE := Protocols.Models.PQXDHGen.bobStep_eq (codeOps P) addrA addrB (answerExcept trusted)
    (storesRep S) (wireRep m) record
  unfold bobStep at hv
  rcases trusted with tr | e
  swap
  · have h0 := callerM_bind_answer_err e _ _ _ hv
    subst h0
    rw [hE]
    rfl
  have h0 := callerM_bind_answer_ok tr _ _ _ hv
  clear hv
  cases tr
  · obtain ⟨rt, hrt, h1⟩ := callerM_bind_liftM_inv _ _ _ _ h0
    clear h0
    simp only [session_core.require_trusted_identity, Bool.false_eq_true, ↓reduceIte,
      bind_eq_ok_iff, Result.ok.injEq] at hrt
    obtain ⟨pa, hpa, rfl⟩ := hrt
    have h2 := callerM_bind_answer_err _ _ _ _ h1
    subst h2
    rw [hE]
    simp only [answerExcept, codeOps_untrusted P addrA pa hpa]
    rfl
  clear hE
  change _ = Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (.ok true) (storesRep S)
    (wireRep m) record
  have h1 : session_core.require_trusted_identity true addrA = .ok (.Ok ()) := by
    simp [session_core.require_trusted_identity]
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ h1 _)] at h0
  have h2 := callerM_bind_answer_ok () _ _ _ h0
  clear h0
  obtain ⟨res, r', hreuse, h3⟩ := callerM_bind_update_inv _ _ _ _ h2
  clear h2
  have hE := Protocols.Models.PQXDHGen.bobStep_eq (codeOps P) addrA addrB (.ok true)
    (storesRep S) (wireRep m) record
  rw [codeOps_reuse P m record r' res hreuse] at hE
  rcases res with reused | e
  swap
  · subst h3
    exact hE.symm
  dsimp only at h3
  cases reused
  swap
  · simp only [↓reduceIte] at h3
    rw [callerM_run_pure_inv _ _ _ h3]
    exact hE.symm
  simp only [Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨rr, hrr, h4⟩ := callerM_bind_liftM_inv _ _ _ _ h3
  clear h3
  rcases reject_inv m rr hrr with ⟨hver, s, hs, rfl⟩ | ⟨hver, rfl⟩
  · have h5 := callerM_bind_answer_err _ _ _ _ h4
    subst h5
    have hpk : (codeOps P).preKyber (wireRep m).version = true := by
      simp [codeOps, wireRep, hver]
    have hold : (codeOps P).oldVersion = .InvalidMessage protocol.CiphertextMessageType.PreKey s :=
      invalidPreKeyMessage_eq _ _ hs
    rw [hE]
    simp only [answerExcept, hpk, ↓reduceIte, hold]
    rfl
  clear hE
  have h5 := callerM_bind_answer_ok () _ _ _ h4
  clear h4
  have hpk : (codeOps P).preKyber (wireRep m).version = false := by
    simp [codeOps, wireRep, hver]
  have hR : (codeOps P).reuse (wireRep m) record = (.ok false, r') :=
    codeOps_reuse P m record r' (.Ok false) hreuse
  -- signed prekey record, then its decoder
  rcases hsp : S.signedPreKey m.signed_pre_key_id with spr | e
  swap
  · rw [hsp] at h5
    have h6 := callerM_bind_answer_err _ _ _ _ h5
    subst h6
    rw [Protocols.Models.PQXDHGen.bobStep_signedErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk e (by simp only [storesRep, wireRep, hsp]; rfl)]
    rfl
  rw [hsp] at h5
  have h6 := callerM_bind_answer_ok spr _ _ _ h5
  clear h5
  obtain ⟨ds, hds, h6'⟩ := callerM_bind_liftM_inv _ _ _ _ h6
  clear h6
  rcases ds with spk | e
  swap
  · have h6'' := callerM_bind_answer_err _ _ _ _ h6'
    subst h6''
    rw [Protocols.Models.PQXDHGen.bobStep_signedErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk e
      (by rw [show (wireRep m).signedId = m.signed_pre_key_id from rfl,
        storesRep_signed_of S _ spr hsp _ hds]; rfl)]
    rfl
  have h6 := callerM_bind_answer_ok spk _ _ _ h6'
  clear h6'
  have hms : (storesRep S).signed (wireRep m).signedId = .ok (ecRep spk) := by
    rw [show (wireRep m).signedId = m.signed_pre_key_id from rfl,
      storesRep_signed_of S _ spr hsp _ hds]
    rfl
  -- Kyber prekey ID
  obtain ⟨rk, hrk, h7⟩ := callerM_bind_liftM_inv _ _ _ _ h6
  clear h6
  rcases kyberId_inv m rk hrk with ⟨hp, s, hs, rfl⟩ | ⟨pl, hp, rfl⟩
  · have h8 := callerM_bind_answer_err _ _ _ _ h7
    subst h8
    rw [Protocols.Models.PQXDHGen.bobStep_kidErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms (by simp only [wireRep, hp]; rfl)]
    change _ = (Except.error (invalidPreKeyMessage _), r')
    rw [invalidPreKeyMessage_eq _ _ hs]
    rfl
  have h8 := callerM_bind_answer_ok _ _ _ _ h7
  clear h7
  have hpay : (wireRep m).payload = some (pl.pre_key_id, pl.ciphertext) := by
    simp only [wireRep, hp]; rfl
  -- Kyber prekey record, then its decoder
  rcases hkp : S.kyberPreKey pl.pre_key_id with kpr | e
  swap
  · rw [hkp] at h8
    have h9 := callerM_bind_answer_err _ _ _ _ h8
    subst h9
    rw [Protocols.Models.PQXDHGen.bobStep_kyberErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay e (by simp only [storesRep, hkp]; rfl)]
    rfl
  rw [hkp] at h8
  have h9 := callerM_bind_answer_ok kpr _ _ _ h8
  clear h8
  obtain ⟨dk, hdk, h9'⟩ := callerM_bind_liftM_inv _ _ _ _ h9
  clear h9
  rcases dk with kpk | e
  swap
  · have h9'' := callerM_bind_answer_err _ _ _ _ h9'
    subst h9''
    rw [Protocols.Models.PQXDHGen.bobStep_kyberErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay e
      (by rw [storesRep_kyber_of S _ kpr hkp _ hdk]; rfl)]
    rfl
  have h9 := callerM_bind_answer_ok kpk _ _ _ h9'
  clear h9'
  have hmk : (storesRep S).kyber pl.pre_key_id = .ok (pqRep kpk) := by
    rw [storesRep_kyber_of S _ kpr hkp _ hdk]
    rfl
  -- ciphertext
  obtain ⟨rc, hrc, h10⟩ := callerM_bind_liftM_inv _ _ _ _ h9
  clear h9
  rw [ct_inv m pl hp rc hrc] at h10
  have h11 := callerM_bind_answer_ok _ _ _ _ h10
  clear h10
  -- one-time prekey record, then its decoder
  rcases oneStep_inv S m _ r' v h11 with ⟨e, hmo, h12⟩ | ⟨opk, hmo, h12⟩
  · subst h12
    rw [Protocols.Models.PQXDHGen.bobStep_oneErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk e hmo]
    rfl
  clear h11
  -- identity
  rcases hik : S.identityKeyPair with ikp | e
  swap
  · rw [hik] at h12
    have h13 := callerM_bind_answer_err _ _ _ _ h12
    subst h13
    rw [Protocols.Models.PQXDHGen.bobStep_identityErr (codeOps P) addrA addrB (storesRep S)
      (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk _ hmo e
      (by simp only [storesRep, hik]; rfl)]
    rfl
  rw [hik] at h12
  have h13 := callerM_bind_answer_ok ikp _ _ _ h12
  clear h12
  have hmi : (storesRep S).identity = .ok (idRep ikp) := by simp only [storesRep, hik]; rfl
  have hident : protocol.PreKeySignalMessage.impl.identity_key m = .ok m.identity_key := rfl
  have hbase : protocol.PreKeySignalMessage.impl.base_key m = .ok m.base_key := rfl
  have hclone := BoxSlice.Insts.CoreCloneClone.clone_u8 pl.ciphertext
  have hikp : identity_key.IdentityKeyPair.impl.identity_key ikp = .ok ikp.identity_key := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hident _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hbase _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hclone _),
    CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hikp _)] at h13
  obtain ⟨b, hb, h14⟩ := callerM_bind_liftM_inv _ _ _ _ h13
  clear h13
  have hpar : pqxdh.RecipientParameters.new ikp spk opk kpk m.identity_key m.base_key
      pl.ciphertext b =
      .ok { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
            our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kpk
            their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
            their_kyber_ciphertext := pl.ciphertext, self_session := b } := rfl
  rw [CallerM.run_bind_ok _ _ _ _ _ (CallerM.run_liftM _ _ hpar _)] at h14
  obtain ⟨res, hacc, h15⟩ := callerM_bind_liftM_inv _ _ _ _ h14
  clear h14
  have ha : (codeOps P).account (idRep ikp).1 addrB (wireRep m).identity addrA = .ok b :=
    returnedOr_map_eq_of_ok Except.ok hb
  rw [Protocols.Models.PQXDHGen.bobStep_core (codeOps P) addrA addrB (storesRep S)
    (wireRep m) record r' hR hpk _ hms _ _ hpay _ hmk _ hmo _ hmi b ha]
  set bp : Protocols.Models.PQXDHGen.BParams codeTypes :=
    ⟨idRep ikp, ecRep spk, opk.map ecRep, pqRep kpk, m.identity_key.public_key, m.base_key,
      pl.ciphertext, b⟩ with hbp
  have hcore0 := bobCore_of_accept P
    { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
      our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kpk
      their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
      their_kyber_ciphertext := pl.ciphertext, self_session := b } res hacc
  have hcore : (answerExcept res).map keyRep =
      (Protocols.Models.PQXDHGen.bobCore (codeOps P) bp).map Prod.fst := hcore0
  change _ = ((Protocols.Models.PQXDHGen.bobCore (codeOps P) bp).map
    (fun x => some (⟨bp, x.1⟩ : Protocols.Models.PQXDHGen.BView codeTypes)), r')
  rcases hbc : Protocols.Models.PQXDHGen.bobCore (codeOps P) bp with e' | ⟨keys, km⟩
  · rw [hbc] at hcore
    rcases res with hk | e
    · simp [answerExcept, Except.map] at hcore
    · have h16 := callerM_bind_answer_err _ _ _ _ h15
      subst h16
      simp only [answerExcept, Except.map] at hcore
      injection hcore with hcore
      subst hcore
      rfl
  · rw [hbc] at hcore
    rcases res with hk | e
    · have h16 := callerM_bind_answer_ok hk _ _ _ h15
      rw [callerM_run_pure_inv _ _ _ h16]
      simp only [answerExcept, Except.map] at hcore
      injection hcore with hcore
      subst hcore
      rfl
    · simp [answerExcept, Except.map] at hcore

open libsignal_protocol.state in
/-- A draw refines the model that maps `f` over it, along the graph of `f`, and the drawn value is
in the support of the draw. -/
private theorem refines_draw_support {α β : Type} (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => a ∈ support x ∧ b = f a) (f <$> x) := by
  unfold Refines
  rw [ExceptT.run_liftM]
  exact OracleComp.ProgramLogic.Relational.relTriple_map
    (OracleComp.ProgramLogic.Relational.relTriple_refl_of_mem_support x fun a ha => ⟨ha, rfl⟩)

open libsignal_protocol.state in
/-- The model's stores for Bob's honest stores with the records that the constructors built are the
model's honest stores: the decoder returns the pairs that built the records. -/
private theorem honest_storesRep_records (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (kp : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (hDS : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok c.spkB))
    (hDK : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok kp))
    (hDO : (match (generalizing := false) opr, c.opkB with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False)) :
    storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr) =
      Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp) := by
  classical
  have hsig : ∀ i : state.signed_prekey.SignedPreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).signed i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).signed i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    by_cases h : i = c.signedPreKeyId
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).signedPreKey i =
          .Ok spr := by simp [honestBobStores, honestBundle, h]
      rw [storesRep_signed_of _ i spr hi _ hDS,
        ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).signedId from h)]
      rfl
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).signedPreKey i =
          .Err .InvalidSignedPreKeyId := by simp [honestBobStores, honestBundle, h]
      rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).signedId from h)]
      simp only [storesRep, hi, answerExcept]
      rfl
  have hky : ∀ i : state.kyber_prekey.KyberPreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).kyber i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).kyber i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    by_cases h : i = c.kyberPreKeyId
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).kyberPreKey i =
          .Ok kpr := by simp [honestBobStores, honestBundle, h]
      rw [storesRep_kyber_of _ i kpr hi _ hDK,
        ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).kyberId from h)]
      rfl
    · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr).kyberPreKey i =
          .Err .InvalidKyberPreKeyId := by simp [honestBobStores, honestBundle, h]
      rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).kyberId from h)]
      simp only [storesRep, hi, answerExcept]
      rfl
  have hone : ∀ i : state.prekey.PreKeyId,
      (storesRep (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr opr)).one i =
        (Protocols.Models.PQXDHGen.honestStores (codeOps P) (inputsRep c) (pqRep kp)).one i := by
    intro i
    simp only [Protocols.Models.PQXDHGen.honestStores]
    change _ = if @Eq codeTypes.Id i (inputsRep c).oneId then
        Protocols.Models.PQXDHGen.orError (codeOps P).unknownOne (c.opkB.map ecRep)
      else .error (codeOps P).unknownOne
    rcases hc : c.opkB with _ | k
    · rw [hc] at hDO
      cases opr with
      | some r => exact absurd hDO (by simp)
      | none =>
        have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr none).preKey i =
            .Err .InvalidPreKeyId := by simp [honestBobStores, honestBundle, hc]
        simp only [storesRep, hi, answerExcept]
        by_cases h : @Eq codeTypes.Id i (inputsRep c).oneId
        · rw [ite_eq_left h]
          rfl
        · rw [ite_eq_right h]
          rfl
    · rw [hc] at hDO
      cases opr with
      | none => exact absurd hDO (by simp)
      | some r =>
        by_cases h : i = c.preKeyId
        · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr (some r)).preKey i =
              .Ok r := by simp [honestBobStores, honestBundle, hc, h]
          rw [storesRep_one_of _ i r hi _ hDO,
            ite_eq_left (show @Eq codeTypes.Id i (inputsRep c).oneId from h)]
          rfl
        · have hi : (honestBobStores c (honestBundle c kp σ₁ σ₂) spr kpr (some r)).preKey i =
              .Err .InvalidPreKeyId := by
            simp [honestBobStores, honestBundle, hc, Ne.symm h]
          rw [ite_eq_right (show ¬ @Eq codeTypes.Id i (inputsRep c).oneId from h)]
          simp only [storesRep, hi, answerExcept]
          rfl
  change Protocols.Models.PQXDHGen.Stores.mk _ _ _ _ = Protocols.Models.PQXDHGen.Stores.mk _ _ _ _
  congr 1
  · funext i; exact hsig i
  · funext i; exact hky i
  · funext i; exact hone i

open libsignal_protocol.state in
/-- **The honest run of the callers, with records in Bob's stores, refines the honest run of the
model.** Suppose `P.pqKeygen` draws Kyber1024-shaped pairs and the private keys of Bob's signed
prekey and of his one-time prekey are clamped. On the extracted entry points, the timestamps `tsS`
and `tsK`, and the representation of the inputs `c`, the run `callerRun` refines the model's
`honestRun`, with its returned pair of views mapped by `aliceRep` and `bobRep`. -/
theorem callerRun_refines (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerRun P EntryPoints.extracted c tsS tsK)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
  unfold callerRun callerRunWith Protocols.Models.PQXDHGen.honestRun
  simp only [encodeEC, signedKyberPrekey, encodeKEM, bind_assoc, pure_bind]
  refine refines_liftResult_bind _ _ _ _ (fun spkBytes hspk => ?_)
  have hEC : (codeOps P).encodeEC (inputsRep c).spk.1 = spkBytes := returnedOr_eq_of_ok hspk
  rw [hEC]
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₁ | e₁
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  refine refines_bind _ _ _ _ _ _ (refines_draw_support P.pqKeygen pqRep) ?_
  intro kp pq hpq
  obtain ⟨hmem, rfl⟩ := hpq
  refine refines_liftResult_bind _ _ _ _ (fun kbytes hkb => ?_)
  have hPQ' : (codeOps P).encodePQ (pqRep kp).1 = kbytes := returnedOr_eq_of_ok hkb
  rw [hPQ']
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₂ | e₂
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  rw [honest_bundleRep c kp σ₁ σ₂]
  have hA := aliceSteps_refines_dist P c.addrA c.addrB (.Ok true) (.Ok (identityKeyPairOf c.ikA))
    (.Ok none) (honestBundle c kp σ₁ σ₂)
  rw [← bind_assoc]
  refine refines_bind _ _ _ _ _ _ hA ?_
  rintro ao w ⟨⟨v1, v2⟩, rfl, rfl, hek⟩
  rcases v1 with e | a
  · exact refines_pure _ _ _ rfl
  have hek' := hek a rfl
  dsimp only [Except.toOption, Except.map]
  refine refines_liftResult_bind _ _ _ _ (fun spr hspr => ?_)
  refine refines_liftResult_bind _ _ _ _ (fun kpr hkpr => ?_)
  refine refines_liftResult_bind _ _ _ _ (fun opr hopr => ?_)
  obtain ⟨spr', kpr', opr', hnS, hnK, hnO, hDS, hDK, hDO⟩ :=
    honestRecordWitness c tsS tsK kp σ₁ σ₂ hspkC hopkC (hPQ kp hmem)
  rw [hnS, Result.ok.injEq] at hspr
  rw [hnK, Result.ok.injEq] at hkpr
  rw [hnO, Result.ok.injEq] at hopr
  subst hspr hkpr hopr
  rw [show state.session.SessionRecord.new_fresh =
    .ok { current_session := none, previous_sessions := alloc.vec.Vec.new (alloc.vec.Vec U8) }
    from rfl, liftResult_ok, pure_bind]
  refine refines_liftResult_bind _ _ _ _ (fun bo hbo => ?_)
  unfold bobSteps at hbo
  simp only [bind_eq_ok_iff] at hbo
  obtain ⟨⟨w1, w2⟩, hw, hbo⟩ := hbo
  have hbo' : w1.toOption.join = bo := by simpa [pure_tc_eq] using hbo
  subst hbo'
  have hb := bobStep_refines P c.addrA c.addrB (.Ok true) (honestBobStores c
      (honestBundle c kp σ₁ σ₂) spr' kpr' opr')
    (honestMessage c (honestBundle c kp σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
    { current_session := none, previous_sessions := alloc.vec.Vec.new (alloc.vec.Vec U8) }
    (w1, w2) hw
  rw [honest_storesRep_records P c kp σ₁ σ₂ spr' kpr' opr' hDS hDK hDO,
    ← honest_wireRep c kp σ₁ σ₂ a.ekA, hek'] at hb
  have hb1 := congrArg Prod.fst hb
  dsimp only at hb1
  rcases w1 with e | _ | b
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      cases h2
    · exact refines_pure _ _ _ rfl
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      cases h2
    · exact refines_pure _ _ _ rfl
  · dsimp only [Except.toOption, Option.join, Option.bind, id]
    split
    · rename_i bv heq
      have h2 := hb1.trans heq
      injection h2 with h2
      injection h2 with h2
      subst h2
      exact refines_pure _ _ _ rfl
    · rename_i x heq
      exact (heq (bobRep b) hb1.symm).elim

/-- `signBytes` never stops with a fault under the signing contract `SignTotal`, when both views of
the generator are total on `Dom` and the states that `P.coins` can draw are in `Dom`: on such a
state the signing call returns, and its result is returned. -/
private theorem signBytes_noError (P : Params Rand Msg C IdC IdK) (hST : SignTotal)
    (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (sk : ECPriv) (m : Slice U8) :
    ∀ e, Except.error e ∉ support (signBytes P sk m).run := by
  unfold signBytes
  refine noError_bind _ _ (noError_liftM _) ?_
  intro r hr
  have hrc : r ∈ support P.coins := by simpa [ExceptT.support_liftM] using hr
  obtain ⟨⟨res, r'⟩, hsig, -⟩ :=
    exists_ok_of_spec (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng sk m r (hCoins r hrc))
  refine noError_bind _ _ (noError_liftResult _ _ hsig) ?_
  intro p hp
  obtain ⟨res', r''⟩ := p
  exact noError_pure _

/-- A possible result of `signBytes` is the first component of the pair that the signing call
returns on a state that `P.coins` can draw. It holds for either constructor of the result. -/
private theorem signBytes_support (P : Params Rand Msg C IdC IdK) (sk : ECPriv) (m : Slice U8)
    (res : core.result.Result (Slice U8) libsignal_core.curve.CurveError)
    (h : res ∈ support (signBytes P sk m)) :
    ∃ r ∈ support P.coins, ∃ r',
      curve.PrivateKey.calculate_signature P.cryptoRngInst P.rngInst sk m r = .ok (res, r') := by
  unfold signBytes at h
  rw [mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  rw [mem_support_bind_iff] at h
  obtain ⟨⟨res', r'⟩, hp, h⟩ := h
  have hrc : r ∈ support P.coins := by simpa [ExceptT.support_liftM] using hr
  have hsig := (mem_support_liftResult _ _).mp hp
  simp only [MonadAttach.support_pure, Set.mem_singleton_iff] at h
  subst h
  exact ⟨r, hrc, r', hsig⟩

open libsignal_protocol.state in
/-- **The honest run of the callers, with records in Bob's stores, does not fault.** Under the
contracts of the extracted code, valid curve25519 key pairs in `c` whose signed and one-time prekeys
have clamped private keys, Kyber1024-shaped pairs from `P.pqKeygen`, a message version other than
the pre-Kyber one, and an account check that returns on the two calls of the run, the run
`callerRun` on the extracted entry points neither panics nor fails to terminate, for all timestamps
`tsS` and `tsK`. -/
theorem callerRun_noFault (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    rustRuntime.prFail (callerRun P EntryPoints.extracted c tsS tsK) = 0 := by
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerRun callerRunWith
  simp only [signedKyberPrekey, bind_assoc, pure_bind]
  obtain ⟨s₀, hs₀, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec c.spkB.public_key)
  refine noError_bind _ _ (noError_liftResult _ s₀ hs₀) ?_
  intro spkBytes hspkBytes
  have hser₁ : libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok spkBytes :=
    (mem_support_liftResult _ _).mp hspkBytes
  refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
  intro sig₁ hsig₁
  cases sig₁ with
  | Err e' => exact noError_pure _
  | Ok σ₁ =>
    obtain ⟨q₁, -, q₁', hcalc₁⟩ := signBytes_support P _ _ _ hsig₁
    refine noError_bind _ _ (noError_liftM _) ?_
    intro kp hkp
    have hpq := hPQ kp (by simpa [ExceptT.support_liftM] using hkp)
    have hlen : kp.public_key.key_data.data.length < Usize.max := by
      obtain ⟨-, -, hl, -⟩ := hpq
      rw [hl]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;>
        scalar_tac
    obtain ⟨kbytes₀, hkb₀, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key hlen)
    refine noError_bind _ _ (noError_liftResult _ kbytes₀ hkb₀) ?_
    intro kbytes hkbytes
    have hser₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key =
        .ok kbytes := (mem_support_liftResult _ _).mp hkbytes
    refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
    intro sig₂ hsig₂
    cases sig₂ with
    | Err e' => exact noError_pure _
    | Ok σ₂ =>
      obtain ⟨q₂, -, q₂', hcalc₂⟩ := signBytes_support P _ _ _ hsig₂
      refine noError_bind _ _ (noError_liftM _) ?_
      intro R hR
      have hRd : Dom R := hCoins R (by simpa [ExceptT.support_liftM] using hR)
      obtain ⟨a, fresh, b, -, -, spr, kpr, opr, hnewS, hnewK, hnewO, hAlice, -, -, -, hfresh,
          hBob, -, -⟩ :=
        callerSteps_joint_ok hC hSV hG H hH P.rngInst P.cryptoRngInst Dom hRng hSigRng c tsS tsK
          kp σ₁ σ₂ R hikA hikB hspkB hopkB hspkC hopkC hpq ⟨spkBytes, q₁, q₁', hser₁, hcalc₁⟩
          ⟨kbytes, q₂, q₂', hser₂, hcalc₂⟩ hv hRd hAcctA hAcctB
      rw [hAlice]
      simp only [liftResult_ok, pure_bind]
      rw [hnewS]
      simp only [liftResult_ok, pure_bind]
      rw [hnewK]
      simp only [liftResult_ok, pure_bind]
      rw [hnewO]
      simp only [liftResult_ok, pure_bind]
      rw [hfresh]
      simp only [liftResult_ok, pure_bind]
      rw [hBob]
      simp only [liftResult_ok, pure_bind]
      exact noError_pure _

/-- The model's inputs for honest caller inputs are honest. -/
private theorem inputsRep_honest (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    Protocols.Models.PQXDHGen.Honest (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (inputsRep c) := by
  obtain ⟨b₁, h₁⟩ := hAcctA
  obtain ⟨b₂, h₂⟩ := hAcctB
  refine ⟨hikA, hikB, hspkB, ?_, ?_, ⟨b₁, ?_⟩, ⟨b₂, ?_⟩⟩
  · intro k hk
    have hk' : c.opkB.map ecRep = some k := hk
    obtain ⟨kp, hkp, hkeq⟩ := Option.map_eq_some_iff.mp hk'
    subst hkeq
    exact hopkB kp hkp
  · simpa [codeOps, inputsRep] using hv
  · change returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
      (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB) _ = _
    rw [h₁, show (Result.ok b₁ : Result Bool) = pure b₁ from rfl, map_pure]
    simp [returnedOr, pure]
  · change returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
      (identityKeyOf c.ikB) c.addrB (identityKeyOf c.ikA) c.addrA) _ = _
    rw [h₂, show (Result.ok b₂ : Result Bool) = pure b₂ from rfl, map_pure]
    simp [returnedOr, pure]

/-- The model's keys of two handshakes are equal exactly when their joint key records are. -/
private theorem keyRep_eq_iff (k₁ k₂ : HandshakeKeys) :
    keyRep k₁ = keyRep k₂ ↔
      JointKeys.ofHandshakeKeys k₁ = JointKeys.ofHandshakeKeys k₂ := by
  constructor
  · intro h
    have h1 := congrArg Protocols.Models.PQXDHGen.Keys.root h
    have h2 := congrArg Protocols.Models.PQXDHGen.Keys.chain h
    have h3 := congrArg Protocols.Models.PQXDHGen.Keys.index h
    have h4 := congrArg Protocols.Models.PQXDHGen.Keys.pqr h
    simp only [keyRep] at h1 h2 h3 h4
    revert h1 h2 h3 h4
    generalize JointKeys.ofHandshakeKeys k₁ = j₁
    generalize JointKeys.ofHandshakeKeys k₂ = j₂
    cases j₁
    cases j₂
    intro h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    rw [h1, h2, h4, UScalar.eq_of_val_eq h3]
  · intro h
    simp only [keyRep, h]

/-- The model's chain index of a handshake is `0` exactly when that of its joint key record is. -/
private theorem keyRep_index_eq_zero_iff (k : HandshakeKeys) :
    (keyRep k).index = 0 ↔ (JointKeys.ofHandshakeKeys k).chainIndex = 0#u32 := by
  simp only [keyRep]
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (by simpa using h)
  · intro h
    rw [h]
    rfl

/-- The code's joint event and the model's `joint` agree on related values of the run. -/
private theorem callerJoint_iff_joint (v : Option (AliceView Rand × BobView)) :
    (match v with
      | some (a, b) =>
          decide (JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
            (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
      | none => false) = true ↔
    Protocols.Models.PQXDHGen.joint (v.map fun ab => (aliceRep ab.1, bobRep ab.2)) := by
  rcases v with _ | ⟨a, b⟩
  · simp [Protocols.Models.PQXDHGen.joint]
  · simp only [Option.map_some, Protocols.Models.PQXDHGen.joint, decide_eq_true_eq, aliceRep,
      bobRep, keyRep_eq_iff, keyRep_index_eq_zero_iff]

open libsignal_protocol.state in
/-- **Both callers return keys, with records in Bob's stores.** In the honest run `callerRun` on the
extracted entry points, both callers' runs return keys with probability `1`, for all timestamps
`tsS` and `tsK`. The hypotheses are the core contracts, the HKDF contract for some MAC interface
`H`, the signing and signature-completeness contracts, the contract `GenerateTotal` on Core's key
generation, valid curve25519 key pairs in `c` whose signed and one-time prekeys have clamped private
keys, Kyber1024-shaped pairs from `P.pqKeygen`, a message version other than the pre-Kyber one, both
views of the generator total on a domain that contains every state drawn from `P.coins`, and that
the account check returns on the two calls of the run. -/
theorem callerReturnsKeys_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, hDec, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_returnsKeys (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) hDec
  have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
    hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC)
    (fun v => v.isSome = true) (fun w => w.isSome = true)
    (by rintro v w rfl; cases v <;> simp)).2
  rw [hM, hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerReturnsKeysExp
  rw [bind_pure_comp, prEvent_map]
  exact le_antisymm (prEvent_le_one _) hT

open libsignal_protocol.state in
/-- **Joint key-record agreement at the level of the callers, with records in Bob's stores.** Under
the hypotheses of `callerReturnsKeys_extracted` and the bound `δ` on the Kyber correctness error
after key generation, for all timestamps `tsS` and `tsK`, in the honest run `callerRun` on the
extracted entry points both callers' runs return keys, the two joint key records agree and the chain
index is `0`, with probability at least `1 - δ`. -/
theorem callerJointKeyAgreement_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤
      rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.honest_joint (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) δ (code_same_delta P δ hδ)
  have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
    hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
  have hT := (refines_event _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) _
    Protocols.Models.PQXDHGen.joint (by rintro v w rfl; exact callerJoint_iff_joint v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerJointKeyExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

open libsignal_protocol.state in
/-- **Key agreement of PQXDH on the extracted callers' steps, with records in Bob's stores.** Under
the hypotheses of `callerJointKeyAgreement_extracted`, for all timestamps `tsS` and `tsK` of Bob's
signed and Kyber prekey records, both callers return keys with probability `1` in one honest run on
the extracted entry points, and with probability at least `1 - δ` their joint key records agree and
the chain index is `0`. -/
theorem pqxdh_keyAgreement_correct_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- the account check returns
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} :=
  ⟨callerReturnsKeys_extracted P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
      hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB,
    callerJointKeyAgreement_extracted P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
      hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB δ hδ⟩

/-! ## The first message sent by Alice -/

noncomputable section

/-- The sender's run of the first message on the entry points `E`. Up to Alice's view it is the
honest run `callerRunWith`: Bob signs his signed prekey, draws his Kyber key pair from `P.pqKeygen`
and signs it, and Alice draws her generator state from `P.coins` and runs `aliceSteps` on
`honestBundle` with the trust answer `true`, her identity key pair and no stored session. Alice then
encrypts `m` with `P.aead` under her key of `syntheticAeadRoles` on her joint key record, with the
associated data of her identity key, Bob's identity key and Bob's Kyber prekey from her parameter
record. The result is her view and the ciphertext, and `none` when signing returned an error or
Alice's run returned `none`. -/
def callerFirstMessageSendRun (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (m : Msg) : RustOracleComp unifSpec (Option (AliceView Rand × C)) := do
  let spkBytes ← encodeEC c.spkB.public_key
  let sig₁ ← signBytes P c.ikB.private_key spkBytes
  let .Ok σ₁ := sig₁ | return none
  let (pqpkB, sig₂) ← signedKyberPrekey P c.ikB.private_key
  let .Ok σ₂ := sig₂ | return none
  let B := honestBundle c pqpkB σ₁ σ₂
  let R ← (liftM P.coins : RustOracleComp unifSpec Rand)
  let some a ← liftResult (aliceSteps E P.rngInst P.cryptoRngInst c.addrA c.addrB
    (.Ok true) (.Ok (identityKeyPairOf c.ikA)) (.Ok none) B R) | return none
  let adA : ECPub × ECPub × PQPub :=
    (a.params.our_identity_key_pair.identity_key.public_key,
     a.params.their_identity_key.public_key, a.params.their_kyber_pre_key)
  let body ← (liftM (P.aead.encrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice adA m) :
    RustOracleComp unifSpec C)
  return some (a, body)

/-- The event that the sender's run of the first message returned Alice's view and a
ciphertext. -/
def callerFirstMessageSentExp (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (m : Msg) : RustOracleComp unifSpec Bool := do
  let x ← callerFirstMessageSendRun P E c m
  return x.isSome

end

/-- The sender's run on the extracted entry points refines the model's sender's run. The run
repeats the honest run up to Alice's view, with both early exits, and encrypts the plaintext under
Alice's key of `syntheticAeadRoles`, which is the chain key of `keyRep`, with her associated data,
which is `aliceAD` of her view. The code's view and ciphertext are related to the model's by
`aliceRep` on the view. -/
private theorem callerFirstMessageSend_refines (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (m : Msg) :
    Refines (callerFirstMessageSendRun P EntryPoints.extracted c m)
      (fun v w => v.map (fun p => (aliceRep p.1, p.2)) = w)
      (Protocols.Models.PQXDHGen.honestFirstMessageSendRun (codeOps P) P.aead
        Protocols.Models.PQXDHGen.Keys.chain (inputsRep c) m) := by
  unfold callerFirstMessageSendRun Protocols.Models.PQXDHGen.honestFirstMessageSendRun
  simp only [encodeEC, signedKyberPrekey, encodeKEM, bind_assoc, pure_bind]
  refine refines_liftResult_bind _ _ _ _ (fun spkBytes hspk => ?_)
  have hEC : (codeOps P).encodeEC (inputsRep c).spk.1 = spkBytes := returnedOr_eq_of_ok hspk
  rw [hEC]
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₁ | e₁
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  refine refines_bind _ _ _ _ _ _ (refines_draw P.pqKeygen pqRep) ?_
  intro kp pq hpq
  subst hpq
  refine refines_liftResult_bind _ _ _ _ (fun kbytes hkb => ?_)
  have hPQ : (codeOps P).encodePQ (pqRep kp).1 = kbytes := returnedOr_eq_of_ok hkb
  rw [hPQ]
  refine refines_sign_bind P _ _ _ _ _ (fun res => ?_)
  rcases res with σ₂ | e₂
  swap
  · exact refines_pure _ _ _ rfl
  simp only [curveAnswer]
  rw [honest_bundleRep c kp σ₁ σ₂]
  have hA := aliceSteps_refines_dist P c.addrA c.addrB (.Ok true) (.Ok (identityKeyPairOf c.ikA))
    (.Ok none) (honestBundle c kp σ₁ σ₂)
  rw [← bind_assoc]
  refine refines_bind _ _ _ _ _ _ hA ?_
  rintro ao w ⟨⟨v1, v2⟩, rfl, rfl, hek⟩
  rcases v1 with e | a
  · exact refines_pure _ _ _ rfl
  dsimp only [Except.toOption, Except.map]
  have h := refines_draw (P.aead.encrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice
    (a.params.our_identity_key_pair.identity_key.public_key,
      a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) m) id
  rw [id_map] at h
  refine refines_bind _ _ _ _ _ _ h ?_
  intro body body' hb
  subst hb
  exact refines_pure _ _ _ rfl

/-- **The sender's run does not fault.** Under the hypotheses of Alice's path, the sender's run
on the extracted entry points neither panics nor fails to terminate. The proof follows the signing
and serialization prefix of `callerRun_noFault` and takes Alice's view from
`callerAliceSteps_ok`. -/
private theorem callerFirstMessageSend_noFault (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (m : Msg)
    (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × C)) := ⊤
    rustRuntime.prFail (callerFirstMessageSendRun P EntryPoints.extracted c m) = 0 := by
  let : MeasurableSpace (Option (AliceView Rand × C)) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerFirstMessageSendRun
  simp only [signedKyberPrekey, bind_assoc, pure_bind]
  obtain ⟨s₀, hs₀, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec c.spkB.public_key)
  refine noError_bind _ _ (noError_liftResult _ s₀ hs₀) ?_
  intro spkBytes hspkBytes
  have hser₁ : libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok spkBytes :=
    (mem_support_liftResult _ _).mp hspkBytes
  refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
  intro sig₁ hsig₁
  cases sig₁ with
  | Err e' => exact noError_pure _
  | Ok σ₁ =>
    obtain ⟨q₁, -, q₁', hcalc₁⟩ := signBytes_support P _ _ _ hsig₁
    refine noError_bind _ _ (noError_liftM _) ?_
    intro kp hkp
    have hpq := hPQ kp (by simpa [ExceptT.support_liftM] using hkp)
    have hlen : kp.public_key.key_data.data.length < Usize.max := by
      obtain ⟨-, -, hl, -⟩ := hpq
      rw [hl]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;>
        scalar_tac
    obtain ⟨kbytes₀, hkb₀, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key hlen)
    refine noError_bind _ _ (noError_liftResult _ kbytes₀ hkb₀) ?_
    intro kbytes hkbytes
    have hser₂ : kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind kp.public_key =
        .ok kbytes := (mem_support_liftResult _ _).mp hkbytes
    refine noError_bind _ _ (signBytes_noError P hST Dom hRng hSigRng hCoins _ _) ?_
    intro sig₂ hsig₂
    cases sig₂ with
    | Err e' => exact noError_pure _
    | Ok σ₂ =>
      obtain ⟨q₂, -, q₂', hcalc₂⟩ := signBytes_support P _ _ _ hsig₂
      refine noError_bind _ _ (noError_liftM _) ?_
      intro R hR
      have hRd : Dom R := hCoins R (by simpa [ExceptT.support_liftM] using hR)
      obtain ⟨a, hAlice⟩ :=
        callerAliceSteps_ok hAgree hEnc hSV hG H hH P.rngInst P.cryptoRngInst Dom hRng hSigRng c kp
          σ₁ σ₂ R hikA hikB hspkB hopkB hpq ⟨spkBytes, q₁, q₁', hser₁, hcalc₁⟩
          ⟨kbytes, q₂, q₂', hser₂, hcalc₂⟩ hRd hAcctA
      rw [hAlice]
      simp only [liftResult_ok, pure_bind]
      refine noError_bind _ _ (noError_liftM _) ?_
      intro body _
      exact noError_pure _

/-- **Alice sends the first message on the extracted entry points.** Assume the contracts
`AgreementDerived` and `KyberEncapsBackend`, the HKDF contract for a MAC interface `H`, the signing
and signature-completeness contracts, and `GenerateTotal` for Core's key generation. Suppose the
curve25519 key pairs in `c` are valid, `P.pqKeygen` draws Kyber1024-shaped pairs, both views of the
generator are total on a domain containing every state drawn from `P.coins`, and the account check
returns on Alice's call. Then, for every plaintext `m`, the sender's run
`callerFirstMessageSendRun` on the extracted entry points returns Alice's view and a ciphertext with
probability `1`. The statement takes no hypothesis on Bob's step: no message version, no account
check on Bob's call and no decapsulation contract. The proof couples the run with
`Protocols.Models.PQXDHGen.honestFirstMessageSendRun` through `callerFirstMessageSend_refines`,
shows by `callerAliceSteps_ok` that it does not fault, and transfers
`Protocols.Models.PQXDHGen.honest_firstMessageSent` at the requirements of
`code_alice_requirements`. -/
theorem callerFirstMessageSent_extracted (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (m : Msg)
    (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b) :
    rustRuntime.evalDist (callerFirstMessageSentExp P EntryPoints.extracted c m) {true} = 1 := by
  obtain ⟨hPQs, hDraw, hSign, hAgreeS, hDer⟩ :=
    code_alice_requirements P hAgree hEnc hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  obtain ⟨b₁, h₁⟩ := hAcctA
  have hM := Protocols.Models.PQXDHGen.honest_firstMessageSent (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgreeS hDer hikA hikB hspkB
    (by
      intro k hk
      have hk' : c.opkB.map ecRep = some k := hk
      obtain ⟨kp, hkp, hkeq⟩ := Option.map_eq_some_iff.mp hk'
      subst hkeq
      exact hopkB kp hkp)
    ⟨b₁, by
      change returnedOr (Except.ok <$> identity_key.IdentityKey.is_same_account
        (identityKeyOf c.ikA) c.addrA (identityKeyOf c.ikB) c.addrB) _ = _
      rw [h₁, show (Result.ok b₁ : Result Bool) = pure b₁ from rfl, map_pure]
      simp [returnedOr, pure]⟩
    P.aead Protocols.Models.PQXDHGen.Keys.chain m
  have hF := callerFirstMessageSend_noFault P c m hAgree hEnc hST hSV hG H hH hPQ Dom hRng
    hSigRng hCoins hikA hikB hspkB hopkB ⟨b₁, h₁⟩
  let : MeasurableSpace (Option (AliceView Rand × C)) := ⊤
  have hT := (refines_event _ _ _ (callerFirstMessageSend_refines P c m) (fun v => v.isSome = true)
    (fun w => w.isSome = true) (by rintro v w rfl; cases v <;> simp)).2
  rw [hM, hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerFirstMessageSentExp
  rw [bind_pure_comp, prEvent_map]
  exact le_antisymm (prEvent_le_one _) hT

noncomputable section

/-! ## The first message -/

/-- The honest run `callerRun` followed by the first message. When both callers' runs returned
views `a` and `b`, Alice encrypts `m` with `P.aead` under her key of `syntheticAeadRoles` on her
joint key record, with the associated data of her identity key, Bob's identity key and Bob's Kyber
prekey from her parameter record. Bob decrypts the ciphertext with `P.aead` under the
initiator-message key `(syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice`, the chain
key, of his own joint key record, with the associated data of Alice's identity key, his identity key
and his Kyber prekey from his parameter record. The result is `none` when the honest run returned
`none`; Alice's view and `none` when decryption returned `none`; and Alice's view with Bob's view
and the decrypted plaintext otherwise. -/
def callerFirstMessageRun (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg) :
    RustOracleComp unifSpec (Option (AliceView Rand × Option (BobView × Msg))) := do
  let some (a, b) ← callerRun P E c tsS tsK | return none
  let adA : ECPub × ECPub × PQPub :=
    (a.params.our_identity_key_pair.identity_key.public_key,
     a.params.their_identity_key.public_key, a.params.their_kyber_pre_key)
  let adB : ECPub × ECPub × PQPub :=
    (b.params.their_identity_key.public_key,
     b.params.our_identity_key_pair.identity_key.public_key,
     b.params.our_kyber_pre_key_pair.public_key)
  let body ← (liftM (P.aead.encrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice adA m) :
    RustOracleComp unifSpec C)
  let recovered := P.aead.decrypt
    (syntheticAeadRoles (JointKeys.ofHandshakeKeys b.keys)).alice adB body
  return some (a, recovered.map fun m' => (b, m'))

/-- The delivery event of the first message: Bob decrypted the plaintext `m`, the two joint key
records are equal, and the chain index is `0`. -/
def callerFirstMessageExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (m : Msg) : RustOracleComp unifSpec Bool := do
  let out ← callerFirstMessageRun P E c tsS tsK m
  return match out with
    | some (a, some (b, m')) =>
      decide (m' = m ∧
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
        (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
    | _ => false

end

open libsignal_protocol.state in
/-- A value that the code can return is related, by the relation of the refinement, to a value
that the model can return. -/
private theorem refines_support_ok {α β : Type} {x : RustOracleComp unifSpec α}
    {R : α → β → Prop} {y : ProbComp β} (h : Refines x R y) {a : α}
    (ha : Except.ok a ∈ support x.run) : ∃ b ∈ support y, R a b := by
  have hle := OracleComp.ProgramLogic.Relational.prEvent_le_of_relTriple h
    (p := fun v => v = .ok a) (q := fun b => R a b) (by rintro v b hvb rfl; exact hvb)
  have hpos : 0 < Pr{let v ← x.run}[v = .ok a] := (prEvent_pos_iff _ _).2 ⟨_, ha, rfl⟩
  exact (prEvent_pos_iff _ _).1 (lt_of_lt_of_le hpos hle)

open libsignal_protocol.state in
/-- **The associated data of the honest run, with records in Bob's stores.** Suppose `P.pqKeygen`
draws Kyber1024-shaped pairs and the private keys of Bob's signed prekey and of his one-time prekey
are clamped. When the honest run `callerRun` on the extracted entry points returns the views `a` and
`b`, the triple that Alice uses as associated data in `callerFirstMessageRun`, made of her identity
public key, Bob's identity public key and Bob's Kyber prekey from her parameter record, is the
triple that Bob uses, and its first two coordinates are the identity public keys of `c.ikA` and
`c.ikB`. The statement takes no hypothesis on the keys of the two views: it holds even when they
differ. The proof reads the returned pair of views in the model's run through `callerRun_refines`
and applies `Protocols.Models.PQXDHGen.honestRun_ad`. -/
theorem callerRun_ad (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    {a : AliceView Rand} {b : BobView}
    (h : Except.ok (some (a, b)) ∈ support (callerRun P EntryPoints.extracted c tsS tsK).run) :
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      (b.params.their_identity_key.public_key,
        b.params.our_identity_key_pair.identity_key.public_key,
        b.params.our_kyber_pre_key_pair.public_key) ∧
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      ((identityKeyOf c.ikA).public_key, (identityKeyOf c.ikB).public_key,
        a.params.their_kyber_pre_key) := by
  obtain ⟨w, hw, hrel⟩ := refines_support_ok (callerRun_refines P c tsS tsK hPQ hspkC hopkC) h
  have hw' : some (aliceRep a, bobRep b) ∈
      support (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c)) := by
    rw [← hrel] at hw
    exact hw
  obtain ⟨h1, h2⟩ := Protocols.Models.PQXDHGen.honestRun_ad (codeOps P) (inputsRep c) hw'
  exact ⟨h1, h2⟩

open libsignal_protocol.state in
/-- The delivery run of the first message refines the model's. After the honest run, whose views are
related by `callerRun_refines`, Alice's encryption is the same draw on both sides, under the
corresponding keys and associated data, and Bob's decryption is the same on both sides, so a
decryption that returns `none` leaves Alice's view with `none` even when the keys differ. -/
private theorem callerFirstMessageRun_refines (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m)
      (fun v w => v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2))) = w)
      (Protocols.Models.PQXDHGen.honestFirstMessageRun (codeOps P) P.aead
        Protocols.Models.PQXDHGen.Keys.chain (inputsRep c) m) := by
  unfold callerFirstMessageRun Protocols.Models.PQXDHGen.honestFirstMessageRun
  refine refines_bind _ _ _ _ _ _ (callerRun_refines P c tsS tsK hPQ hspkC hopkC) ?_
  intro v w hvw
  rcases v with _ | ⟨a, b⟩
  · subst hvw
    exact refines_pure _ _ _ rfl
  · subst hvw
    dsimp only [Option.map_some]
    unfold Protocols.Models.PQXDHGen.firstMessage
    simp only [map_bind, map_pure]
    have h := refines_draw (P.aead.encrypt
      (syntheticAeadRoles (JointKeys.ofHandshakeKeys a.agreement.keys)).alice
      (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) m) id
    rw [id_map] at h
    refine refines_bind _ _ _ _ _ _ h ?_
    intro body body' hb
    subst hb
    refine refines_pure _ _ _ ?_
    simp only [Option.map_some, Option.map_map]
    rfl

open libsignal_protocol.state in
/-- The delivery run of the first message does not fault under the hypotheses of
`callerRun_noFault`: the honest run does not, and the encryption is a lifted draw. -/
private theorem callerFirstMessageRun_noFault (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
    rustRuntime.prFail (callerFirstMessageRun P EntryPoints.extracted c tsS tsK m) = 0 := by
  have hnoErr : ∀ e, Except.error e ∉
      support (callerRun P EntryPoints.extracted c tsS tsK).run := by
    have hF := callerRun_noFault P c tsS tsK hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins hikA
      hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
    let : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    change rustRuntime.prFail _ = 0 at hF
    rw [probFailure_rustRuntime, prEvent_eq_zero_iff] at hF
    intro e he
    exact hF _ he (by simp [Except.toBool])
  let : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
  refine prFail_eq_zero_of_noError _ ?_
  unfold callerFirstMessageRun
  refine noError_bind _ _ hnoErr ?_
  intro v _
  rcases v with _ | ⟨a, b⟩
  · exact noError_pure _
  · refine noError_bind _ _ (noError_liftM _) ?_
    intro body _
    exact noError_pure _

open libsignal_protocol.state in
/-- The delivery event of the code and the model's `firstMessageDelivered` agree on related
values of the run. -/
private theorem callerFirstMessageRun_delivered_iff [DecidableEq Msg] (m : Msg)
    (v : Option (AliceView Rand × Option (BobView × Msg))) :
    (match v with
      | some (a, some (b, m')) =>
        decide (m' = m ∧
          JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys ∧
          (JointKeys.ofHandshakeKeys b.keys).chainIndex = 0#u32)
      | _ => false) = true ↔
    Protocols.Models.PQXDHGen.firstMessageDelivered m
      (v.map (fun x => (aliceRep x.1, x.2.map fun y => (bobRep y.1, y.2)))) := by
  rcases v with _ | ⟨a, _ | ⟨b, m'⟩⟩
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp [Protocols.Models.PQXDHGen.firstMessageDelivered]
  · simp only [Option.map_some, Protocols.Models.PQXDHGen.firstMessageDelivered,
      decide_eq_true_eq, aliceRep, bobRep, keyRep_eq_iff, keyRep_index_eq_zero_iff]

open libsignal_protocol.state in
/-- **Correctness of the first message of PQXDH on the extracted callers' steps, with records in
Bob's stores.** The hypotheses are those of `pqxdh_keyAgreement_correct_extracted`, with `P.aead`
perfectly correct. Then, for all timestamps `tsS` and `tsK` of Bob's
signed and Kyber prekey records and every plaintext `m`, in one honest run on the extracted entry
points followed by the first message, Bob decrypts `m`, the two joint key records agree and the
chain index is `0`, with probability at least `1 - δ`. The proof couples the delivery run with the
model's `honestFirstMessageRun` through `callerFirstMessageRun_refines`, shows that it does not
fault by `callerRun_noFault`, and transfers `Protocols.Models.PQXDHGen.pqxdh_correct` at the
requirements of `code_requirements`. -/
theorem pqxdh_correct_extracted [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} := by
  obtain ⟨hPQs, hDraw, hSign, hAgree, hCan, -, hDer, hFresh⟩ :=
    code_requirements P hC hST hSV hG H hH hPQ Dom hRng hSigRng hCoins
  have hM := Protocols.Models.PQXDHGen.pqxdh_correct (codeOps P) (inputsRep c) _ _ _ _
    hPQs hDraw hSign hAgree hCan hDer hFresh
    (inputsRep_honest P c hikA hikB hspkB hopkB hv hAcctA hAcctB) P.aead hAead
    Protocols.Models.PQXDHGen.Keys.chain m δ (code_same_delta P δ hδ)
  have hF := callerFirstMessageRun_noFault P c tsS tsK m hC hST hSV hG H hH hPQ Dom hRng hSigRng
    hCoins hikA hikB hspkB hopkB hspkC hopkC hv hAcctA hAcctB
  let : MeasurableSpace (Option (AliceView Rand × Option (BobView × Msg))) := ⊤
  have hT := (refines_event _ _ _ (callerFirstMessageRun_refines P c tsS tsK m hPQ hspkC hopkC) _
    (Protocols.Models.PQXDHGen.firstMessageDelivered m)
    (by rintro v w rfl; exact callerFirstMessageRun_delivered_iff m v)).2
  rw [hF, add_zero] at hT
  rw [rustRuntime_evalDist_true]
  unfold callerFirstMessageExp
  rw [bind_pure_comp, prEvent_map]
  exact hM.trans hT

end Protocols.PQXDH

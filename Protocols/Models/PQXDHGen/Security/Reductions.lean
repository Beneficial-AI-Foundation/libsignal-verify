/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Games

/-!
# The named reductions

Each reduction runs the UAKE adversary against `uakeSim` with its own hooks, over
`StateT (RedState t) (OracleComp spec)` for the oracles `spec` of its game. It answers the parts of
the experiment that use a secret of the game with queries to the game's oracles. The reductions
are:
- `sigRed` for joint unforgeability of `sigOf o` with `o.agree`;
- `odhRed₅` and `odhRed₆` for `GenODH`;
- `ccaRed₅` and `ccaRed₆` for `GenINDCCA`;
- `prfRed₅`, `prfRed₆`, and `prfHitRed` for `GenPRF`;
- `aeRed₅` and `aeRed₆` for the INT-CTXT game with a decryption oracle, keyed by Alice's
  post-quantum ratchet key and by her chain key, respectively.

The reductions with index `5` run the challenge stage only. The reductions with index `6` run both
stages.

**Guessing reductions.** The post-quantum reductions `ccaRed₅`, `ccaRed₆`, `prfRed₅`, `prfRed₆` and
`prfHitRed` use one Kyber key pair of Bob, the slot key, with public key `pkS`. For `ccaRed₅` and
`ccaRed₆`, `pkS` is the public key of the game, and the reduction does not know its secret key. The
other three draw the slot key pair themselves. Let `N` be `mult kind β`: the number of openings
that the budget allows in the challenge stage for one-time keys, and `1` for a last-resort key. The
openings are numbered from `0` in the order in which they happen.
- For one-time keys, the reduction chooses an index `slot` uniformly below `N`. The opening with
  index `slot` holds the slot key, and every other opening draws its own key pair.
- For a last-resort key, the slot key is the last-resort key.
- When `N = 0`, the reduction outputs `false`.

An attempt of Alice on a bundle uses the game exactly when all of the following hold:
- the bundle passes the public checks `aliceEligible`;
- the Kyber key of the bundle is `pkS`;
- the opening with index `slot` published `pkS` before the attempt, and no earlier opening
  published `pkS`. For a last-resort key, this condition holds from the start.

Every other attempt runs as in the logged experiment. If no attempt of Alice uses the game, the
reduction outputs `false`.

**Query bounds.** `QueryBounds.lean` states, for each reduction, bounds on its queries to its
game's oracles in terms of the adversary's budget.

**Efficiency.** Lean proves no statement about the running time of a reduction.

`bobPrefix` and `bobCoreWith` factor out parts of `bobStep` and `bobCore` from the model.
`bobTry_eq_prefix` and `bobCoreWith_agree` prove that they match the model definitions.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

variable {t : Types} {Msg C : Type}

/-- Bob's step up to the parameters of his core: `bobStep` with the trust answer `true`, the
session's stores and the fresh record, before `bobCore`. -/
def bobPrefix (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t) (w : Wire t) :
    Ans t (Option (BParams t)) := do
  let st := storesOf o prm tk s
  let reused ← (o.reuse w o.fresh).1
  if reused then return none
  if o.preKyber w.version then throw o.oldVersion
  let sp ← st.signed w.signedId
  let kid ← orError o.missingKyberId (w.payload.map Prod.fst)
  let kp ← st.kyber kid
  let ct ← orError o.missingCiphertext (w.payload.map Prod.snd)
  let op ← w.oneId.mapM st.one
  let ik ← st.identity
  let self ← o.account ik.1 prm.b w.identity prm.a
  pure (some ⟨ik, sp, op, kp, w.identity, w.base, ct, self⟩)

/-- Bob's core with the second Diffie-Hellman value supplied as `d₂`. -/
def bobCoreWith (o : Ops t) (p : BParams t) (d₂ : Ans t t.Bytes) : Ans t (Keys t × KM t) := do
  unless o.canonical p.base do throw o.badBase
  let d₁ ← o.agree p.signed.2 p.remote
  let d₂ ← d₂
  let d₃ ← o.agree p.signed.2 p.base
  let d₄ ← p.one.mapM fun k => o.agree k.2 p.base
  let ss ← o.decaps p.kyber.2 p.ct
  let keys ← o.derive d₁ d₂ d₃ d₄ ss
  pure (keys, (d₁, d₂, d₃, d₄, ss))

/-- With the model's second agreement, `bobCoreWith` is `bobCore`. -/
theorem bobCoreWith_agree (o : Ops t) (p : BParams t) :
    bobCoreWith o p (o.agree p.identity.2 p.base) = bobCore o p := rfl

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

/-- Bob's step is `bobPrefix` followed by `bobCore`. -/
theorem bobTry_eq_prefix (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t)
    (w : Wire t) :
    bobTry o prm tk s w = (bobPrefix o prm tk s w).bind fun
      | none => .ok none
      | some p => (bobCore o p).map fun r => some ⟨p, r.1⟩ := by
  unfold bobTry
  rw [bobStep_run_aux]
  rcases h : o.reuse w o.fresh with ⟨e | _ | _, r'⟩
  · simp [bobPrefix, h]; rfl
  · cases hv : o.preKyber w.version
    · simp only [ExceptT.stM_eq, Bool.false_eq_true, ↓reduceIte, Except.pure_apply, bobPrefix,
        h, hv, Except.bind_ok]
      change _ = (_ >>= _)
      simp only [bind_assoc]
      rfl
    · simp [bobPrefix, h, hv]; rfl
  · simp [bobPrefix, h]; rfl

/-- Bob's Diffie-Hellman values, after the check of the base key. -/
def bobDH (o : Ops t) (p : BParams t) : Ans t (GIn t) := do
  unless o.canonical p.base do throw o.badBase
  let d₁ ← o.agree p.signed.2 p.remote
  let d₂ ← o.agree p.identity.2 p.base
  let d₃ ← o.agree p.signed.2 p.base
  let d₄ ← p.one.mapM fun k => o.agree k.2 p.base
  pure (d₁, d₂, d₃, d₄)

/-- Alice's Diffie-Hellman values for the bundle `B` and the base key pair `a`. -/
def aliceDH (o : Ops t) (uk : AliceLT t Msg) (B : Bundle t) (a : EC t) : Ans t (GIn t) := do
  let d₁ ← o.agree uk.ik.2 B.signed
  let d₂ ← o.agree a.2 B.identity
  let d₃ ← o.agree a.2 B.signed
  let d₄ ← B.one.mapM fun Y => o.agree a.2 Y
  pure (d₁, d₂, d₃, d₄)

/-- The Diffie-Hellman part of key material. -/
def dhPart (km : KM t) : GIn t := (km.1, km.2.1, km.2.2.1, km.2.2.2.1)

/-- The state shared by the hooks of a reduction. -/
structure RedState (t : Types) where
  /-- The log, in the format of the logged experiment. -/
  log : UAKELog t
  /-- The number of calls of the `openT` hook so far. -/
  opens : ℕ
  /-- The Kyber public keys of the sessions opened so far, in order. -/
  published : List t.PK
  /-- The keys given to Alice's challenge attempt. -/
  chalKeys : Option (Keys t)
  /-- The key material of Alice's challenge attempt. -/
  chalKm : Option (KM t)
  /-- The Kyber secret of the challenge. -/
  chalSS : Option t.Bytes
  /-- The Diffie-Hellman part of Alice's challenge attempt. -/
  dhA : Option (GIn t)
  /-- A table of ideal keys. -/
  table : List (GIn t × Keys t)
  /-- The inputs queried to the derivation oracle. -/
  queried : List (GIn t)
  /-- The secrets that Bob's decapsulation under the slot public key returns, in steps of Bob that
  are not matched to the key and ciphertext of Alice's target attempt. These are every step
  before that attempt, every step of a run without one, and the later steps with another key or
  ciphertext. A secret is recorded when the decapsulation succeeds, even if the rest of Bob's
  step then rejects. -/
  hits : List t.Bytes
  /-- The opening chosen by a guessing reduction has published the slot key, and no earlier
  opening published it. For a last-resort key it holds from the start. -/
  slotPub : Bool

/-- The initial reduction state. -/
def RedState.init : RedState t :=
  ⟨⟨none, []⟩, 0, [], none, none, none, none, [], [], [], false⟩

/-- The initial state of a guessing reduction: `RedState.init`, except that `slotPub` holds for
a last-resort key, which is the slot key. -/
def RedState.initFor (kind : PrekeyKind) : RedState t :=
  { (RedState.init : RedState t) with slotPub := decide (kind = .lastResort) }

/-- The state after a call of the `openT` hook, for the index `slot` and the slot key `pkS`.
`pk?` is the Kyber public key of the new session, or `none` for a dead session. The counter
increments on every call. A returned key is appended to `published`. `slotPub` becomes true when
the call with counter `slot` returns `pkS` and no earlier session published `pkS`. -/
def RedState.afterOpen [DecidableEq t.PK] (st : RedState t) (slot : ℕ) (pkS : t.PK)
    (pk? : Option t.PK) : RedState t :=
  match pk? with
  | some pk =>
      { st with
        opens := st.opens + 1
        published := st.published ++ [pk]
        slotPub := st.slotPub ||
          (decide (st.opens = slot) && decide (pk = pkS) && decide (pkS ∉ st.published)) }
  | none => { st with opens := st.opens + 1 }

/-- The bundle at the head of a transcript. -/
def transcriptBundle {C : Type} (tr : AKE.UAKE.Transcript (UMsg t C)) : Option (Bundle t) :=
  match tr.entries.head? with
  | some (.bundle B, _) => some B
  | _ => none

/-- The pair that the signature reduction outputs: the signed prekey of Alice's accepted bundle
if it is not Bob's; else its Kyber key if Bob did not publish it; else Bob's signed prekey with
his signature. -/
def forgery [DecidableEq t.Pub] [DecidableEq t.PK] (o : Ops t) (kind : PrekeyKind)
    (tk : BobLT t) (pks : List t.PK) (tr : AKE.UAKE.Transcript (UMsg t C)) :
    t.Bytes × Ans t t.Sig :=
  match transcriptBundle tr with
  | some B =>
      if B.signed ≠ tk.spk.1 then (o.encodeEC B.signed, .ok B.signedSig)
      else if !kyberPublished kind tk pks B.kyber then (o.encodePQ B.kyber, .ok B.kyberSig)
      else (o.encodeEC tk.spk.1, tk.spkSig)
  | none => (o.encodeEC tk.spk.1, tk.spkSig)

/-- The oracles of the joint unforgeability game for `sigOf o`. -/
abbrev SigSpec (t : Types) := SignatureAlg.JointSpec t.Bytes (Ans t t.Sig) t.Pub (Ans t t.Bytes)

/-- The oracles of the INT-CTXT game with a decryption oracle for `ae`. -/
abbrev AESpec (t : Types) (Msg C : Type) :=
  unifSpec + (((t.Pub × t.Pub × t.PK) × Msg →ₒ C) + ((t.Pub × t.Pub × t.PK) × C →ₒ Option Msg))

/-- A query to the signing oracle of the joint unforgeability game. -/
def signQ (m : t.Bytes) : StateT (RedState t) (OracleComp (SigSpec t)) (Ans t t.Sig) :=
  liftM (query (m := OracleComp (SigSpec t)) (spec := SigSpec t) (Sum.inr (Sum.inl m)))

/-- A query to the agreement oracle of the joint unforgeability game. -/
def agreeQ (Y : t.Pub) : StateT (RedState t) (OracleComp (SigSpec t)) (Ans t t.Bytes) :=
  liftM (query (m := OracleComp (SigSpec t)) (spec := SigSpec t) (Sum.inr (Sum.inr Y)))

/-- A query to the derivation oracle of `GenODH`. -/
def odhDeriveQ (T : GTemplate t) : StateT (RedState t) (OracleComp (GODHSpec t)) (GODHOut t) :=
  liftM (query (m := OracleComp (GODHSpec t)) (spec := GODHSpec t) (Sum.inr (Sum.inl T)))

/-- A query to the challenge oracle of `GenODH`. -/
def odhChalQ (c : GChallenge t) :
    StateT (RedState t) (OracleComp (GODHSpec t)) (Option (GChalOut t)) :=
  liftM (query (m := OracleComp (GODHSpec t)) (spec := GODHSpec t) (Sum.inr (Sum.inr c)))

/-- A query to the decapsulation oracle of `GenINDCCA`. -/
def ccaDecQ (ct : t.CT) : StateT (RedState t) (OracleComp (GCCASpec t)) (GDecOut t) :=
  liftM (query (m := OracleComp (GCCASpec t)) (spec := GCCASpec t) (Sum.inr (Sum.inl ct)))

/-- A query to the challenge oracle of `GenINDCCA`. -/
def ccaChalQ : StateT (RedState t) (OracleComp (GCCASpec t)) (Option (EC t × t.CT × t.Bytes)) :=
  liftM (query (m := OracleComp (GCCASpec t)) (spec := GCCASpec t) (Sum.inr (Sum.inr ())))

/-- A query to the derivation oracle of `GenPRF`. -/
def prfQ (x : GIn t) : StateT (RedState t) (OracleComp (GPRFSpec t)) (Option (Keys t)) :=
  liftM (query (m := OracleComp (GPRFSpec t)) (spec := GPRFSpec t) (Sum.inr x))

/-- A query to the encryption oracle of the INT-CTXT game with a decryption oracle. -/
def aeEncQ (ad : t.Pub × t.Pub × t.PK) (m : Msg) :
    StateT (RedState t) (OracleComp (AESpec t Msg C)) C :=
  liftM (query (m := OracleComp (AESpec t Msg C)) (spec := AESpec t Msg C)
    (Sum.inr (Sum.inl (ad, m))))

/-- A query to the decryption oracle of the INT-CTXT game with a decryption oracle. -/
def aeDecQ (ad : t.Pub × t.Pub × t.PK) (c : C) :
    StateT (RedState t) (OracleComp (AESpec t Msg C)) (Option Msg) :=
  liftM (query (m := OracleComp (AESpec t Msg C)) (spec := AESpec t Msg C)
    (Sum.inr (Sum.inr (ad, c))))

/-- The hooks of the signature reduction. The signing queries of a one-time session and the
second agreement of Bob go to the oracles of the joint unforgeability game. Alice runs as in the
logged experiment. -/
def sigHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (_msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion) (uk : AliceLT t Msg) (tk : BobLT t) :
    Hooks t Msg C Unit (KM t) (StateT (RedState t) (OracleComp (SigSpec t))) where
  setup := pure (uk, tk)
  openT tk' := do
    let opk ← liftM (if hasOPK then some <$> o.ecKeys else pure none : ProbComp _)
    match kind, tk'.lr with
    | .lastResort, some (pq, .ok σ) => pure (some (⟨opk, pq, σ⟩, ()))
    | .lastResort, _ => pure none
    | .oneTime, _ => do
        let pq ← liftM o.pqKeys
        match ← signQ (o.encodePQ pq.1) with
        | .ok σ => pure (some (⟨opk, pq, σ⟩, ()))
        | .error _ => pure none
  bobKeys tk' s _ w := do
    let st ← get
    let o' := loggedOps o (decide (notion = .pq)) st.log s.pq.1
    match bobPrefix o' prm tk' s w with
    | .ok (some p) => do
        let d₂ ← agreeQ p.base
        match bobCoreWith o' p d₂ with
        | .ok (keys, km) => pure (some (⟨p, keys⟩, km))
        | .error _ => pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := do
    let (key, enc) ← liftM (o.aliceDraw B.kyber)
    match aliceAccept o prm uk' B key enc with
    | some (av, rec) => do
        modify fun st => { st with log := { st.log with alice := some rec } }
        pure (some (av, enc, rec.km))
    | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The signature reduction. The game's key pair is Bob's identity key pair; the reduction draws
the other keys itself, runs the challenge stage, and outputs `forgery`. -/
def sigRed [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    SignatureAlg.JointAdversary (sigOf o) o.agree where
  main pk := do
    let dummy ← (o.ecKeys : ProbComp (EC t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← query (m := OracleComp (SigSpec t)) (spec := SigSpec t)
      (Sum.inr (Sum.inl (o.encodeEC spk.1)))
    let lr ← match kind with
      | .lastResort => do
          let lr ← (o.pqKeys : ProbComp (PQ t))
          let σ ← query (m := OracleComp (SigSpec t)) (spec := SigSpec t)
            (Sum.inr (Sum.inl (o.encodePQ lr.1)))
          pure (some (lr, σ))
      | .oneTime => pure none
    let uk : AliceLT t Msg := ⟨ikA, pk, msg⟩
    let tk : BobLT t := ⟨(pk, dummy.2), spk, σspk, lr⟩
    let H := sigHooks o ae prm msg hasOPK kind notion uk tk
    let ((cr, envCh, tk'), _) ←
      (simChallenge (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (SigSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (SigSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (SigSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run RedState.init
    pure (forgery o kind tk' (sessionKybers envCh) cr.challengeTr)

/-- The hooks of the `GenODH` reductions. The game's key pair is Bob's signed prekey pair: Bob's
derivations go to the derivation oracle, and an eligible attempt of Alice on Bob's signed prekey
uses the challenge oracle. -/
def odhHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (_msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (uk : AliceLT t Msg) (tk : BobLT t) :
    Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t))) where
  setup := pure (uk, tk)
  openT tk' := liftM ((fun s? => s?.map fun s => (s, ())) <$> openDraw o hasOPK kind tk')
  bobKeys tk' s _ w :=
    match bobPrefix o prm tk' s w with
    | .ok (some p) =>
        if o.canonical p.base then
          match o.agree p.identity.2 p.base, p.one.mapM (fun k => o.agree k.2 p.base),
              o.decaps p.kyber.2 p.ct with
          | .ok d₂, .ok d₄, .ok ss => do
              match ← odhDeriveQ ⟨.agreeB p.remote, .lit d₂, .agreeB p.base, d₄.map .lit, ss⟩ with
              | .err => pure none
              | .refused => do
                  let st ← get
                  match st.chalKeys with
                  | some k => pure (some (⟨p, k⟩, true))
                  | none => pure none
              | .ok k => pure (some (⟨p, k⟩, false))
          | _, _, _ => pure none
        else pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := do
    let real : StateT (RedState t) (OracleComp (GODHSpec t))
        (Option (AView t × Ans t (t.Bytes × t.CT) × Bool)) := do
      let (key, enc) ← liftM (o.aliceDraw B.kyber)
      match aliceTry o prm uk' B key enc with
      | .ok av => pure (some (av, enc, true))
      | .error _ => pure none
    if aliceEligible o prm uk' B && decide (B.signed = tk.spk.1) then
      match o.agree uk'.ik.2 B.signed with
      | .ok d₁ => do
          match ← odhChalQ ⟨B.kyber, d₁, B.identity, B.one⟩ with
          | none => pure none
          | some r => do
              modify fun st => { st with chalKeys := some r.keys }
              match aliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm uk' B
                  (.ok (r.apub, uk'.ik.2)) (.ok (r.ss, r.ct)) with
              | .ok av => pure (some (av, .ok (r.ss, r.ct), true))
              | .error _ => pure none
      | .error _ => real
    else real
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The `GenODH` reduction of the challenge stage. Bob's signed prekey is the game's public key;
it outputs a win without a partner on an honest bundle. -/
def odhRed₅ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : GenODHAdversary o where
  run bpub := do
    let dummy ← (o.ecKeys : ProbComp (EC t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC bpub) : ProbComp (Ans t t.Sig))
    let lr ← (lastResortDraw o kind ikB : ProbComp _)
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, (bpub, dummy.2), σspk, lr⟩
    let H := odhHooks o ae prm msg hasOPK kind uk tk
    let ((cr, envCh, tk'), _) ←
      (simChallenge (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GODHSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GODHSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GODHSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run RedState.init
    pure (simForge (tagPartnering prm H) cr envCh && !sigBad kind tk' envCh)

/-- The `GenODH` reduction of both stages. Bob's signed prekey is the game's public key; it
outputs the outcome of the run, with a fair coin on `sigBad` and on a win without a partner. -/
def odhRed₆ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) : GenODHAdversary o where
  run bpub := do
    let dummy ← (o.ecKeys : ProbComp (EC t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC bpub) : ProbComp (Ans t t.Sig))
    let lr ← (lastResortDraw o kind ikB : ProbComp _)
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, (bpub, dummy.2), σspk, lr⟩
    let H := odhHooks o ae prm msg hasOPK kind uk tk
    let (r, _) ←
      (simRun (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GODHSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GODHSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GODHSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run RedState.init
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if sigBad kind r.tk r.envCh then coin else simOutcome (tagPartnering prm H) r true coin)

/-- The hooks of the `GenINDCCA` reductions, for the slot key `pkS` (the game's public key) and
the guessed opening `slot`. The slot session and every last-resort session decapsulate with the
game's oracle; an attempt of Alice on the target path uses the challenge oracle. -/
def ccaHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (_msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (uk : AliceLT t Msg) (tk : BobLT t) :
    Hooks t Msg C Bool (KM t) (StateT (RedState t) (OracleComp (GCCASpec t))) where
  setup := pure (uk, tk)
  openT tk' := do
    let st ← get
    let c := st.opens
    let opk ← liftM (if hasOPK then some <$> o.ecKeys else pure none : ProbComp _)
    let s? : Option (BobSession t × Bool) ← match kind with
      | .oneTime =>
          if c = slot then do
            match ← liftM (o.sign tk'.ik.2 (o.encodePQ pkS)) with
            | .ok σ => pure (some (⟨opk, (pkS, skS), σ⟩, true))
            | .error _ => pure none
          else do
            let pq ← liftM o.pqKeys
            match ← liftM (o.sign tk'.ik.2 (o.encodePQ pq.1)) with
            | .ok σ => pure (some (⟨opk, pq, σ⟩, false))
            | .error _ => pure none
      | .lastResort =>
          match tk'.lr with
          | some (pq, .ok σ) => pure (some (⟨opk, pq, σ⟩, true))
          | _ => pure none
    modify fun st => st.afterOpen slot pkS (s?.map fun x => x.1.pq.1)
    pure s?
  bobKeys tk' s h w :=
    match bobPrefix o prm tk' s w with
    | .ok (some p) => do
        let st ← get
        let ss? : Ans t t.Bytes ← if h then do
            match ← ccaDecQ p.ct with
            | .refused => pure (match st.chalSS with
                | some k => .ok k
                | none => .error o.badBase)
            | .ans r => pure r
          else pure ((loggedOps o true st.log s.pq.1).decaps p.kyber.2 p.ct)
        match bobCore { o with decaps := fun _ _ => ss? } p with
        | .ok (keys, km) => pure (some (⟨p, keys⟩, km))
        | .error _ => pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := do
    let st ← get
    if aliceEligible o prm uk' B && decide (B.kyber = pkS) && st.slotPub then
      match ← ccaChalQ with
      | some (a, ct, k) =>
          match aliceTry o prm uk' B (.ok a) (.ok (k, ct)) with
          | .ok av =>
              match (aliceCore o av.params (.ok (k, ct))).1 with
              | .ok (_, _, km) => do
                  modify fun st => { st with
                    log := { st.log with alice := some ⟨pkS, ct, k, aliceAD av, km⟩ }
                    chalSS := some k }
                  pure (some (av, .ok (k, ct), km))
              | .error _ => pure none
          | .error _ => pure none
      | none => pure none
    else do
      let (key, enc) ← liftM (o.aliceDraw B.kyber)
      match aliceAccept o prm uk' B key enc with
      | some (av, rec) => do
          modify fun st => { st with log := { st.log with alice := some rec } }
          pure (some (av, enc, rec.km))
      | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The `GenINDCCA` reduction of the challenge stage, with a guessed opening. It outputs a win
without a partner on a gated run with no coin event of the challenge stage. -/
def ccaRed₅ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    GenCCAAdversary o where
  run pkS := do
    let N := mult kind β
    if N = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ)
    let skS := (← (o.pqKeys : ProbComp (PQ t))).2
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (match kind with
      | .lastResort => do
          let σ ← o.sign ikB.2 (o.encodePQ pkS)
          pure (some ((pkS, skS), σ))
      | .oneTime => lastResortDraw o .oneTime ikB : ProbComp (Option (PQ t × Ans t t.Sig)))
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := ccaHooks o ae prm msg hasOPK kind pkS skS slot uk tk
    let ((cr, envCh, tk'), st) ←
      (simChallenge (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GCCASpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GCCASpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GCCASpec t))))
        ⟨A.State, A.challenge, A.post⟩).run (RedState.initFor kind)
    let G := st.chalSS.isSome
    pure (G && simForge (tagPartnering prm H) cr envCh &&
      !(sigBad kind tk' envCh || collCh kind envCh))

/-- The `GenINDCCA` reduction of both stages, with a guessed opening. On a gated run it outputs
the outcome of the run, with a fair coin on `sigBad`, on `coll`, and on a win without a partner. -/
def ccaRed₆ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    GenCCAAdversary o where
  run pkS := do
    let N := mult kind β
    if N = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ)
    let skS := (← (o.pqKeys : ProbComp (PQ t))).2
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (match kind with
      | .lastResort => do
          let σ ← o.sign ikB.2 (o.encodePQ pkS)
          pure (some ((pkS, skS), σ))
      | .oneTime => lastResortDraw o .oneTime ikB : ProbComp (Option (PQ t × Ans t t.Sig)))
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := ccaHooks o ae prm msg hasOPK kind pkS skS slot uk tk
    let (r, st) ←
      (simRun (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GCCASpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GCCASpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GCCASpec t))))
        ⟨A.State, A.challenge, A.post⟩).run (RedState.initFor kind)
    let G := st.chalSS.isSome
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if !G then false
      else if sigBad kind r.tk r.envCh || coll kind r.envCh r.envPo then coin
      else simOutcome (tagPartnering prm H) r true coin)

/-- The hooks of the `GenPRF` reductions, for the slot key pair `(pkS, skS)` and the guessed
opening `slot`. An attempt of Alice on the target path derives with the derivation oracle, and so
does every session of Bob on Alice's Kyber key and ciphertext after it. -/
def prfHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (_msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (uk : AliceLT t Msg) (tk : BobLT t) :
    Hooks t Msg C Unit (GIn t × Bool) (StateT (RedState t) (OracleComp (GPRFSpec t))) where
  setup := pure (uk, tk)
  openT tk' := do
    let st ← get
    let c := st.opens
    let opk ← liftM (if hasOPK then some <$> o.ecKeys else pure none : ProbComp _)
    let s? : Option (BobSession t × Unit) ← match kind with
      | .oneTime =>
          if c = slot then do
            match ← liftM (o.sign tk'.ik.2 (o.encodePQ pkS)) with
            | .ok σ => pure (some (⟨opk, (pkS, skS), σ⟩, ()))
            | .error _ => pure none
          else do
            let pq ← liftM o.pqKeys
            match ← liftM (o.sign tk'.ik.2 (o.encodePQ pq.1)) with
            | .ok σ => pure (some (⟨opk, pq, σ⟩, ()))
            | .error _ => pure none
      | .lastResort =>
          match tk'.lr with
          | some (pq, .ok σ) => pure (some (⟨opk, pq, σ⟩, ()))
          | _ => pure none
    modify fun st => st.afterOpen slot pkS (s?.map fun x => x.1.pq.1)
    pure s?
  bobKeys tk' s _ w :=
    match bobPrefix o prm tk' s w with
    | .ok (some p) => do
        let st ← get
        let tagRec : Option (AliceRec t) := match st.dhA, st.log.alice with
          | some _, some rec => if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then some rec else none
          | _, _ => none
        match tagRec with
        | some _ =>
            match bobDH o p with
            | .ok dB => do
                modify fun st => { st with queried := st.queried ++ [dB] }
                match ← prfQ dB with
                | some ks => pure (some (⟨p, ks⟩, (dB, true)))
                | none => pure none
            | .error _ => pure none
        | none => do
            let ss? := (loggedOps o true st.log s.pq.1).decaps p.kyber.2 p.ct
            if p.kyber.1 = pkS then
              match ss? with
              | .ok v => modify fun st => { st with hits := st.hits ++ [v] }
              | .error _ => pure ()
            match bobCore { o with decaps := fun _ _ => ss? } p with
            | .ok (keys, km) => pure (some (⟨p, keys⟩, (dhPart km, false)))
            | .error _ => pure none
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := do
    let st ← get
    if aliceEligible o prm uk' B && decide (B.kyber = pkS) && st.slotPub then do
      let (key, enc) ← liftM (o.aliceDraw pkS)
      match key, enc with
      | .ok a, .ok (ss, ct) =>
          match aliceDH o uk' B a with
          | .ok dA => do
              modify fun st => { st with queried := st.queried ++ [dA] }
              match ← prfQ dA with
              | some ks =>
                  match aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B key enc with
                  | .ok av => do
                      modify fun st => { st with
                        log := { st.log with
                          alice := some ⟨pkS, ct, ss, aliceAD av,
                            (dA.1, dA.2.1, dA.2.2.1, dA.2.2.2, ss)⟩ }
                        dhA := some dA }
                      pure (some (av, enc, (dA, true)))
                  | .error _ => pure none
              | none => pure none
          | .error _ => pure none
      | _, _ => pure none
    else do
      let (key, enc) ← liftM (o.aliceDraw B.kyber)
      match aliceAccept o prm uk' B key enc with
      | some (av, rec) => do
          modify fun st => { st with log := { st.log with alice := some rec } }
          pure (some (av, enc, (dhPart rec.km, false)))
      | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The `GenPRF` reduction of the challenge stage, with a guessed opening. It outputs a win
without a partner on a gated run with no coin event of the challenge stage. -/
def prfRed₅ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    GenPRFAdversary o where
  run := do
    let N := mult kind β
    if N = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (match kind with
      | .lastResort => do
          let σ ← o.sign ikB.2 (o.encodePQ pkS)
          pure (some ((pkS, skS), σ))
      | .oneTime => lastResortDraw o .oneTime ikB : ProbComp (Option (PQ t × Ans t t.Sig)))
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := prfHooks o ae prm msg hasOPK kind pkS skS slot uk tk
    let ((cr, envCh, tk'), st) ←
      (simChallenge (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GPRFSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run (RedState.initFor kind)
    let G := st.dhA.isSome
    pure (G && simForge (tagPartnering prm H) cr envCh &&
      !(sigBad kind tk' envCh || collCh kind envCh))

/-- The `GenPRF` reduction of both stages, with a guessed opening. On a gated run it outputs the
outcome of the run, with a fair coin on `sigBad`, on `coll`, and on a win without a partner. -/
def prfRed₆ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    GenPRFAdversary o where
  run := do
    let N := mult kind β
    if N = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (match kind with
      | .lastResort => do
          let σ ← o.sign ikB.2 (o.encodePQ pkS)
          pure (some ((pkS, skS), σ))
      | .oneTime => lastResortDraw o .oneTime ikB : ProbComp (Option (PQ t × Ans t t.Sig)))
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := prfHooks o ae prm msg hasOPK kind pkS skS slot uk tk
    let (r, st) ←
      (simRun (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GPRFSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run (RedState.initFor kind)
    let G := st.dhA.isSome
    let coin ← ($ᵗ Bool : ProbComp Bool)
    pure (if !G then false
      else if sigBad kind r.tk r.envCh || coll kind r.envCh r.envPo then coin
      else simOutcome (tagPartnering prm H) r true coin)

open Classical in
/-- The `GenPRF` hit reduction, with a guessed opening. It runs as `prfRed₆`. On a gated run it
queries the derivation oracle on `freshIn` of the queried inputs, and outputs whether some secret
in `hits` derives the answer. The secrets in `hits` are the successful decapsulation results under
the slot public key, in steps of Bob that are not matched to the key and ciphertext of Alice's
target attempt. They include every step before that attempt, and a result is recorded even if the
rest of Bob's step then rejects. -/
def prfHitRed [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget) :
    GenPRFAdversary o where
  run := do
    let N := mult kind β
    if N = 0 then pure false else do
    let slot ← ((fun i => i.val) <$> $[0..N - 1] : ProbComp ℕ)
    let (pkS, skS) ← (o.pqKeys : ProbComp (PQ t))
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (match kind with
      | .lastResort => do
          let σ ← o.sign ikB.2 (o.encodePQ pkS)
          pure (some ((pkS, skS), σ))
      | .oneTime => lastResortDraw o .oneTime ikB : ProbComp (Option (PQ t × Ans t t.Sig)))
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := prfHooks o ae prm msg hasOPK kind pkS skS slot uk tk
    let (_, st) ←
      (simRun (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GPRFSpec t))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (GPRFSpec t)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GPRFSpec t))))
        ⟨A.State, A.challenge, A.post⟩).run (RedState.initFor kind)
    if !st.dhA.isSome then pure false else do
    let x := freshIn st.queried
    let y ← query (m := OracleComp (GPRFSpec t)) (spec := GPRFSpec t) (Sum.inr x)
    pure (match y with
      | some k => st.hits.any (fun v => decide (o.derive x.1 x.2.1 x.2.2.1 x.2.2.2 v = .ok k))
      | none => false)

/-- The hooks of the INT-CTXT reductions. Alice's target attempt receives keys with the game's key
in the slot selected by `chainRole`: the post-quantum ratchet key when `chainRole` is `false`, and
the chain key when `chainRole` is `true`. Calls to that cipher with tag `true` go to the game's
oracles. Bob's sessions that the hook selects receive the same keys. The Diffie-Hellman hook
selects the sessions with matching key material. The post-quantum hook selects the sessions with
Alice's recorded Kyber public key, ciphertext and Diffie-Hellman input. -/
def aeHooks [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (_msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion) (chainRole : Bool) (dummyKey : t.Key)
    (uk : AliceLT t Msg) (tk : BobLT t) :
    Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C))) :=
  let hkeys : ProbComp (Keys t) := do
    let r ← $ᵗ t.Key
    let x ← $ᵗ t.Key
    pure (if chainRole then ⟨r, dummyKey, 0, x⟩ else ⟨r, x, 0, dummyKey⟩)
  { setup := pure (uk, tk)
    openT := fun tk' => do
      let s? ← liftM (openDraw o hasOPK kind tk')
      match s? with
      | some s => do
          modify fun st => { st with published := st.published ++ [s.pq.1] }
          pure (some (s, ()))
      | none => pure none
    bobKeys := fun tk' s _ w =>
      match notion with
      | .dh =>
          match bobTry o prm tk' s w with
          | .ok (some bv) =>
              match bobCore o bv.params with
              | .ok (_, km) => do
                  let st ← get
                  match st.chalKeys with
                  | some ks =>
                      if st.chalKm = some km then pure (some ({ bv with keys := ks }, true))
                      else pure (some (bv, false))
                  | none => pure (some (bv, false))
              | .error _ => pure none
          | _ => pure none
      | .pq => do
          let st ← get
          let logged : StateT (RedState t) (OracleComp (AESpec t Msg C))
              (Option (BView t × Bool)) :=
            match loggedBob o prm true st.log tk' s w with
            | some (bv, _) => pure (some (bv, false))
            | none => pure none
          match st.dhA, st.log.alice, bobPrefix o prm tk' s w with
          | some dA, some rec, .ok (some p) =>
              if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then
                match bobDH o p with
                | .ok dB =>
                    match st.chalKeys with
                    | some ks =>
                        if dB = dA then pure (some (⟨p, ks⟩, true))
                        else
                          match st.table.lookup dB with
                          | some k => pure (some (⟨p, k⟩, false))
                          | none => do
                              let k ← liftM (keysDist t)
                              modify fun st => { st with table := st.table ++ [(dB, k)] }
                              pure (some (⟨p, k⟩, false))
                    | none =>
                        match st.table.lookup dB with
                        | some k => pure (some (⟨p, k⟩, false))
                        | none => do
                            let k ← liftM (keysDist t)
                            modify fun st => { st with table := st.table ++ [(dB, k)] }
                            pure (some (⟨p, k⟩, false))
                | .error _ => pure none
              else logged
          | _, _, _ => logged
    bobDec := fun g k ad c =>
      if chainRole && g then aeDecQ ad c else pure (ae.decrypt k.chain ad c)
    bobEnc := fun g k ad m =>
      if !chainRole && g then aeEncQ ad m else liftM (ae.encrypt k.pqr ad m)
    alice := fun uk' B => do
      match notion with
      | .dh =>
          if aliceEligible o prm uk' B && decide (B.signed = tk.spk.1) then do
            let (key, enc) ← liftM (o.aliceDraw B.kyber)
            match aliceTry o prm uk' B key enc with
            | .ok av =>
                match (aliceCore o av.params enc).1 with
                | .ok (_, _, km) => do
                    let ks ← liftM hkeys
                    modify fun st => { st with chalKm := some km, chalKeys := some ks }
                    pure (some ({ av with keys := ks }, enc, true))
                | .error _ => pure none
            | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber)
            match aliceTry o prm uk' B key enc with
            | .ok av => pure (some (av, enc, false))
            | .error _ => pure none
      | .pq => do
          let st ← get
          if aliceEligible o prm uk' B && (decide (B.kyber ∈ st.published) ||
              kyberPublished .lastResort tk [] B.kyber) then do
            let (key, enc) ← liftM (o.aliceDraw B.kyber)
            match aliceAccept o prm uk' B key enc, key with
            | some (av, rec), .ok a =>
                match aliceDH o uk' B a with
                | .ok dA => do
                    let ks ← liftM hkeys
                    modify fun st => { st with
                      dhA := some dA
                      chalKeys := some ks
                      log := { st.log with alice := some rec } }
                    pure (some ({ av with keys := ks }, enc, true))
                | .error _ => pure none
            | _, _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber)
            match aliceAccept o prm uk' B key enc with
            | some (av, rec) => do
                modify fun st => { st with log := { st.log with alice := some rec } }
                pure (some (av, enc, false))
            | none => pure none
    aliceEnc := fun g k ad m =>
      if chainRole && g then aeEncQ ad m else liftM (ae.encrypt k.chain ad m)
    aliceDec := fun g k ad c =>
      if !chainRole && g then aeDecQ ad c else pure (ae.decrypt k.pqr ad c) }

/-- The INT-CTXT reduction of the challenge stage, keyed by Alice's post-quantum ratchet key. -/
def aeRed₅ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AEAD.INT_CTXT_D_Adversary ae where
  run := do
    let dummyKey ← ($ᵗ t.Key : ProbComp t.Key)
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (lastResortDraw o kind ikB : ProbComp _)
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := aeHooks o ae prm msg hasOPK kind notion false dummyKey uk tk
    let _ ←
      (simChallenge (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (AESpec t Msg C))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (AESpec t Msg C)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (AESpec t Msg C))))
        ⟨A.State, A.challenge, A.post⟩).run RedState.init
    pure ()

/-- The INT-CTXT reduction of both stages, keyed by Alice's chain key. -/
def aeRed₆ [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    AEAD.INT_CTXT_D_Adversary ae where
  run := do
    let dummyKey ← ($ᵗ t.Key : ProbComp t.Key)
    let ikA ← (o.ecKeys : ProbComp (EC t))
    let ikB ← (o.ecKeys : ProbComp (EC t))
    let spk ← (o.ecKeys : ProbComp (EC t))
    let σspk ← (o.sign ikB.2 (o.encodeEC spk.1) : ProbComp (Ans t t.Sig))
    let lr ← (lastResortDraw o kind ikB : ProbComp _)
    let uk : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩
    let tk : BobLT t := ⟨ikB, spk, σspk, lr⟩
    let H := aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk
    let _ ←
      (simRun (proto := uakeSim prm H)
        (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (AESpec t Msg C))) :=
          instMonadLiftTOfMonadLift ProbComp (OracleComp (AESpec t Msg C)) _
        ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (AESpec t Msg C))))
        ⟨A.State, A.challenge, A.post⟩).run RedState.init
    pure ()

end

end Protocols.Models.PQXDHGen.UAKE

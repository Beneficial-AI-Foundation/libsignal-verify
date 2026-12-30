/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Premises

/-!
# Named reductions and query bounds for FG key indistinguishability

This file defines all 21 concrete reductions appearing in `pqxdh_fg_secure_kem` and
`pqxdh_fg_secure_classic`, together with the 19 query-bound statements (`*_within`) for the
oracle-querying reductions:

* Multi-user KEM binding (2 reductions in `ProbComp`, padded to arity `max 2 N_KEM`):
  `fgBindRed52`, `fgBindRed51`.
* Theorem 5.2 shape (4 reductions in `GenINDCCA` and `GenPRF`):
  `fgCcaRed52_ESS`, `fgPrfRed52_ESS`, `fgCcaRed52_EE`, `fgPrfRed52_EE`.
* Theorem 5.1 shape (15 reductions across Fig. 9 Cases A–F):
  - Case A (`cleanLTSS`): `fgSigRed_LTSS`, `fgOdh2Red_LTSS` (`GenODH2`).
  - Case B (`cleanELT`): `fgOdhRed_ELT` (`GenSlotODH .dh2 true`).
  - Case C (`cleanESS ∧ full`): `fgSigRed_ESS_full`, `fgOdhRed_ESS_full` (`UAKE.GenODH`).
  - Case D (`cleanESS ∧ reduced`): `fgSigRed_ESS_red`, `fgOdhRed_ESS_red`,
    `fgCcaRed_ESS_red`, `fgPrfRed_ESS_red`.
  - Case E (`cleanEE ∧ cleanpeerE ∧ full`): `fgOdhRed_EE_peer` (`GenSlotODH .dh4 false`),
    `fgCcaRed_EE_peer`, `fgPrfRed_EE_peer`.
  - Case F (`cleanEE ∧ cleansigE ∧ full`): `fgSigRed_EE_sig`, `fgCcaRed_EE_sig`,
    `fgPrfRed_EE_sig`.

Every distinguishing reduction runs the FG adversary against a shared simulator `runFGSim`,
activates its challenge oracle only when the target case's pre-conditions hold (matching
mode, target key, and uncorrupted status), sets `nonPartnerRefused` if a non-partnered
responder hits a `.refused` derivation/decapsulation query, and outputs `hitCase && b'`.
Every signature reduction uses a pre-signed fallback message so runs without a forgery
have advantage zero. None of these declarations claims a running-time bound.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.FG

noncomputable section

variable {t : Types} {DHNorm : Type}

/-- Total number of honest Diffie–Hellman public keys generated in an FG run with `n_p`
parties, `n_ss` semi-static epochs, and query budget `β`. -/
def fgNumDH (n_p n_ss : ℕ) (β : AKE.FG.Budget) : ℕ :=
  n_p + n_p * n_ss + β.initSends + β.respCreates

/-- Total number of honest KEM public keys generated in an FG run with `n_p` parties,
`n_ss` semi-static epochs, and query budget `β`. -/
def fgNumKEM (n_p n_ss : ℕ) (β : AKE.FG.Budget) : ℕ :=
  n_p * n_ss + β.respCreates

/-- Shared state maintained by the generic FG reduction simulator. -/
structure FGSimState (t : Types) (DHNorm : Type) (n_p n_ss : ℕ) (η : Type) where
  env : FGEnv t DHNorm n_p n_ss η
  initCount : ℕ
  respCount : ℕ
  chalUsed : Bool
  chalSessId : Option (Fin n_p × ℕ)
  chalSid : Option (Sid t DHNorm n_p)
  chalKeys : Option (Keys t)
  chalSS : Option t.Bytes
  chalCT : Option t.CT
  nonPartnerRefused : Bool
  aborted : Bool
  signedMsgs : List t.Bytes
  capturedForgery : Option (t.Bytes × t.Sig)
  kemRecords : List (ℕ × t.CT)

/-- Initial reduction simulator state for public keys `(ltpk, sspk)`. -/
def FGSimState.init {DHNorm η : Type} {n_p n_ss : ℕ}
    (ltpk : Fin n_p → t.Pub) (sspk : Fin n_p → Fin n_ss → SSBatchPub t) :
    FGSimState t DHNorm n_p n_ss η :=
  ⟨⟨ltpk, sspk, fun _ => false, fun _ _ _ => false, [], none⟩,
    0, 0, false, none, none, none, none, none, false, false, [], none, []⟩

/-- Customisable hooks for simulating an FG adversary inside any target game monad `m`. -/
structure FGSimHooks (t : Types) (DHNorm : Type) (n_p n_ss : ℕ) (η : Type)
    (m : Type → Type) where
  openResp : (Fin n_p → EC t) → (Fin n_p → Fin n_ss → SSBatch t) →
    Fin n_p → Fin n_ss → Fin n_ss → AKE.FG.HandshakeType →
    StateT (FGSimState t DHNorm n_p n_ss η) m (Option (UAKE.BobSession t × η))
  aliceRun : (Fin n_p → EC t) → (Fin n_p → Fin n_ss → SSBatch t) →
    Fin n_p → ℕ → InitMsg t n_p →
    StateT (FGSimState t DHNorm n_p n_ss η) m (Option (AView t))
  bobRun : (Fin n_p → EC t) → (Fin n_p → Fin n_ss → SSBatch t) →
    FGSession t DHNorm n_p n_ss η → Fin n_ss → AKE.FG.HandshakeType →
    UAKE.BobSession t → η → RespMsg t n_p →
    StateT (FGSimState t DHNorm n_p n_ss η) m (Option (BView t))
  onCorrLT : (Fin n_p → EC t) → Fin n_p →
    StateT (FGSimState t DHNorm n_p n_ss η) m t.Priv
  onCorrSS : (Fin n_p → Fin n_ss → SSBatch t) → Fin n_p → Fin n_ss → AKE.FG.SSKeySlot →
    StateT (FGSimState t DHNorm n_p n_ss η) m (SSKeyPriv t)

/-- Oracle implementation driving an `FGAdversary` through `FGSimHooks` inside `m`.
Enforces the exact session-immutability guards of `AKE.FG.opImpl` and the coupled-mode
guard `w.oneId.isSome = s.opk.isSome` of `fgSim`. On `Test`, returns the session key
directly (`btest = false` convention) when `useRandomTest = false`, or flips a fresh bit
when `useRandomTest = true`. -/
def fgSimOpImpl {m : Type → Type} [Monad m] {DHNorm η : Type} {n_p n_ss : ℕ}
    [SampleableType t.Key]
    (lift : ProbCompLift m) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (H : FGSimHooks t DHNorm n_p n_ss η m)
    (lts : Fin n_p → EC t) (sss : Fin n_p → Fin n_ss → SSBatch t)
    (btest : Bool) :
    QueryImpl
      (unifSpec + AKE.FG.oracleSpec (Fin n_p) (Fin n_ss) (InitMsg t n_p) (RespMsg t n_p)
        (Bundle t) (Wire t) t.Priv (SSKeyPriv t) (TripleKey t))
      (StateT (FGSimState t DHNorm n_p n_ss η) m) :=
  let unifImpl : QueryImpl unifSpec (StateT (FGSimState t DHNorm n_p n_ss η) m) := fun q =>
    liftM (lift.liftProbComp ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q))
  let protoImpl : QueryImpl
      (AKE.FG.oracleSpec (Fin n_p) (Fin n_ss) (InitMsg t n_p) (RespMsg t n_p)
        (Bundle t) (Wire t) t.Priv (SSKeyPriv t) (TripleKey t))
      (StateT (FGSimState t DHNorm n_p n_ss η) m) := fun op =>
    match op with
    | .send u i (.create ssidDH ssidKEM htype) => do
        let st ← get
        match st.env.sessions.lookup (u, i) with
        | some _ => pure (.none, .rejected)
        | none => do
            let spkBatch := sss u ssidDH
            let rej : FGSession t DHNorm n_p n_ss η :=
              ⟨u, none, .responder, .rejected, htype, none, none, none, none, none,
                false, false, .respDone⟩
            match spkBatch.spkSig with
            | .error _ =>
                modify fun s => { s with
                  respCount := s.respCount + 1
                  env := { s.env with
                    sessions := AKE.FG.upsertSession s.env.sessions (u, i) rej } }
                pure (.none, .rejected)
            | .ok σspk => do
                let r? ← H.openResp lts sss u ssidDH ssidKEM htype
                let st' ← get
                match r? with
                | none =>
                    set { st' with
                      respCount := st'.respCount + 1
                      env := { st'.env with
                        sessions := AKE.FG.upsertSession st'.env.sessions (u, i) rej } }
                    pure (.none, .rejected)
                | some (s, h) =>
                    if s.opk.isSome != (htype == .full) then
                      set { st' with
                        respCount := st'.respCount + 1
                        env := { st'.env with
                          sessions := AKE.FG.upsertSession st'.env.sessions (u, i) rej } }
                      pure (.none, .rejected)
                    else
                      let B := fgBundleOf prm (lts u).1 spkBatch.spk.1 σspk s
                      let sspkKem := match htype with
                        | .full => none | .reduced => some s.pq.1
                      let epkNorm := match htype, s.opk with
                        | .full, some opk => some (dhNorm opk.1, s.pq.1) | _, _ => none
                      let epkRaw := match htype, s.opk with
                        | .full, some opk => some (opk.1, s.pq.1) | _, _ => none
                      let cid : Cid t DHNorm n_p :=
                        ⟨u, dhNorm (lts u).1, dhNorm spkBatch.spk.1, sspkKem, epkNorm⟩
                      let sess : FGSession t DHNorm n_p n_ss η :=
                        ⟨u, none, .responder, .running, htype, none, some cid,
                          some (spkBatch.spk.1, sspkKem), epkRaw, none, false, false,
                          .respAwaiting ssidDH ssidKEM htype s h⟩
                      set { st' with
                        respCount := st'.respCount + 1
                        env := { st'.env with
                          sessions := AKE.FG.upsertSession st'.env.sessions (u, i) sess } }
                      pure (.bundle B, .running)
    | .send u i (.init msg) => do
        let st ← get
        match st.env.sessions.lookup (u, i) with
        | some _ => pure (.none, .rejected)
        | none => do
            let B := msg.bundle
            let v := msg.peer
            let htype : AKE.FG.HandshakeType := if B.one.isSome then .full else .reduced
            let av? ← H.aliceRun lts sss u i msg
            let st' ← get
            match av? with
            | none =>
                let rej : FGSession t DHNorm n_p n_ss η :=
                  ⟨u, some v, .initiator, .rejected, htype, none, none, none, none, none,
                    false, false, .empty⟩
                set { st' with
                  initCount := st'.initCount + 1
                  env := { st'.env with
                    sessions := AKE.FG.upsertSession st'.env.sessions (u, i) rej } }
                pure (.none, .rejected)
            | some av =>
                let sspkKem := match B.one with | some _ => none | none => some B.kyber
                let epkNorm := B.one.map fun opk => (dhNorm opk, B.kyber)
                let epkRaw := B.one.map fun opk => (opk, B.kyber)
                let cid : Cid t DHNorm n_p :=
                  ⟨v, dhNorm B.identity, dhNorm B.signed, sspkKem, epkNorm⟩
                let sid : Sid t DHNorm n_p :=
                  ⟨u, v, dhNorm av.params.identity.1, dhNorm B.identity, dhNorm B.signed,
                    sspkKem, epkNorm, dhNorm av.params.base.1, av.ct⟩
                let w := fgWireOf prm B av
                let rawSess : FGSession t DHNorm n_p n_ss η :=
                  ⟨u, some v, .initiator, .accepted, htype, some sid, some cid,
                    some (B.signed, sspkKem), epkRaw, some (tripleOf av.keys), false, false, .empty⟩
                let sess := AKE.FG.sanitizeNewSession st'.env rawSess
                set { st' with
                  initCount := st'.initCount + 1
                  chalSid := if st'.chalSessId = some (u, i) then some sid else st'.chalSid
                  env := { st'.env with
                    sessions := AKE.FG.upsertSession st'.env.sessions (u, i) sess } }
                pure (.wire w, .accepted)
    | .send u i (.deliver msg) => do
        let st ← get
        match st.env.sessions.lookup (u, i) with
        | some π =>
            if π.role = .responder ∧ π.stexec = .running then
              match π.proto with
              | .respAwaiting ssidDH _ htype s h =>
                  if msg.wire.oneId.isSome != s.opk.isSome then
                    let rej := { π with
                      stexec := .rejected, sid := none, key := none, proto := .respDone }
                    set { st with env := { st.env with
                      sessions := AKE.FG.upsertSession st.env.sessions (u, i) rej } }
                    pure (.none, .rejected)
                  else do
                    let bv? ← H.bobRun lts sss π ssidDH htype s h msg
                    let st' ← get
                    match bv? with
                    | none =>
                        let rej := { π with
                          stexec := .rejected, sid := none, key := none, proto := .respDone }
                        set { st' with env := { st'.env with
                          sessions := AKE.FG.upsertSession st'.env.sessions (u, i) rej } }
                        pure (.none, .rejected)
                    | some bv =>
                        let sspkKem := match htype with
                          | .full => none | .reduced => some s.pq.1
                        let epkNorm := match htype, s.opk with
                          | .full, some opk => some (dhNorm opk.1, s.pq.1) | _, _ => none
                        let sid : Sid t DHNorm n_p :=
                          ⟨msg.sender, π.oid, dhNorm bv.params.remote,
                            dhNorm bv.params.identity.1, dhNorm bv.params.signed.1,
                            sspkKem, epkNorm, dhNorm bv.params.base, bv.params.ct⟩
                        let rawSess : FGSession t DHNorm n_p n_ss η :=
                          { π with
                            pid := some msg.sender
                            stexec := .accepted
                            sid := some sid
                            key := some (tripleOf bv.keys)
                            proto := .respDone }
                        let sess := AKE.FG.sanitizeDeliveredSession st'.env π rawSess
                        set { st' with env := { st'.env with
                          sessions := AKE.FG.upsertSession st'.env.sessions (u, i) sess } }
                        pure (.none, .accepted)
              | _ => pure (.none, .rejected)
            else pure (.none, .rejected)
        | none => pure (.none, .rejected)
    | .corruptLT u => do
        modify fun st => { st with
          env := { st.env with corrLT := fun v => if v = u then true else st.env.corrLT v } }
        H.onCorrLT lts u
    | .corruptSS u s slot => do
        modify fun st => { st with
          env := { st.env with
            corrSS := fun v s' sl =>
              if v = u ∧ s' = s ∧ sl = slot then true else st.env.corrSS v s' sl } }
        H.onCorrSS sss u s slot
    | .revealSessKey u i => do
        let st ← get
        match st.env.sessions.lookup (u, i) with
        | some π =>
            if π.stexec = .accepted then
              match π.key with
              | some k =>
                  set { st with env := { st.env with
                    sessions := AKE.FG.upsertSession st.env.sessions (u, i)
                      { π with revealed := true } } }
                  pure (some k)
              | none => pure none
            else pure none
        | none => pure none
    | .test u i => do
        let st ← get
        if st.env.testSess.isSome then pure none
        else
          match st.env.sessions.lookup (u, i) with
          | some π =>
              if π.stexec = .accepted ∧ π.role = .initiator then
                match π.key with
                | some k₀ => do
                    let k₁ ← liftM (lift.liftProbComp ($ᵗ (TripleKey t)))
                    set { st with env := { st.env with testSess := some (u, i) } }
                    pure (some (if btest then k₁ else k₀))
                | none => pure none
              else pure none
          | none => pure none
  unifImpl + protoImpl

/-- Run an FG adversary through `fgSimOpImpl` inside monad `m`, returning `(b', finalState)`. -/
def runFGSim {m : Type → Type} [Monad m] {DHNorm η : Type} {n_p n_ss : ℕ}
    [SampleableType t.Key]
    (lift : ProbCompLift m) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (H : FGSimHooks t DHNorm n_p n_ss η m)
    (lts : Fin n_p → EC t) (sss : Fin n_p → Fin n_ss → SSBatch t)
    (btest : Bool) (A : FGAdversary t n_p n_ss) :
    m (Bool × FGSimState t DHNorm n_p n_ss η) :=
  let ltpk : Fin n_p → t.Pub := fun u => (lts u).1
  let sspk : Fin n_p → Fin n_ss → SSBatchPub t := fun u s => (sss u s).pub
  (simulateQ (fgSimOpImpl lift prm dhNorm H lts sss btest) (A.run ltpk sspk)).run
    (FGSimState.init ltpk sspk)

/-- Draw a dependent `Fin n → α` table inside any monad lifted from `ProbComp`. -/
def drawFinM {m : Type → Type} [Monad m] {α : Type} :
    (n : ℕ) → (Fin n → m α) → m (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
      let x ← f 0
      let rest ← drawFinM n (fun i => f i.succ)
      pure (Fin.cons (α := fun _ => α) x rest)

/-- Responder `bobStep` prefix before `bobCore` in FG (with pinned sender identity). -/
def fgBobPrefix [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (resp sender : Fin n_p) (ltpkSender : t.Pub) (ikResp spkResp : EC t)
    (s : UAKE.BobSession t) (w : Wire t) : Ans t (Option (BParams t)) := do
  let trusted ← (.ok (decide (w.identity = ltpkSender)) : Ans t Bool)
  unless trusted do throw (o.untrusted (prm.addr sender))
  let st := fgStoresOf o prm ikResp spkResp s
  let reused ← (o.reuse w o.fresh).1
  if reused then return none
  if o.preKyber w.version then throw o.oldVersion
  let sp ← st.signed w.signedId
  let kid ← orError o.missingKyberId (w.payload.map Prod.fst)
  let kp ← st.kyber kid
  let ct ← orError o.missingCiphertext (w.payload.map Prod.snd)
  let op ← w.oneId.mapM st.one
  let ik ← st.identity
  let self ← o.account ik.1 (prm.addr resp) w.identity (prm.addr sender)
  pure (some ⟨ik, sp, op, kp, w.identity, w.base, ct, self⟩)

/-- Public eligibility check of Alice's FG step on bundle `B` (trust, signatures, account). -/
def fgAlicePublicOk [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (u v : Fin n_p) (ikU : EC t) (ltpkV : t.Pub) (B : Bundle t) : Bool :=
  decide (B.identity = ltpkV) &&
    o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
    o.verify B.identity (o.encodePQ B.kyber) B.kyberSig &&
    (o.account ikU.1 (prm.addr u) B.identity (prm.addr v)).isOk

/-- Bob's core with the second Diffie–Hellman agreement supplied explicitly as `d₂`. -/
def fgBobCoreWith (o : Ops t) (p : BParams t) (d₂ : Ans t t.Bytes) : Ans t (Keys t × KM t) := do
  unless o.canonical p.base do throw o.badBase
  let d₁ ← o.agree p.signed.2 p.remote
  let d₂ ← d₂
  let d₃ ← o.agree p.signed.2 p.base
  let d₄ ← p.one.mapM fun k => o.agree k.2 p.base
  let ss ← o.decaps p.kyber.2 p.ct
  let keys ← o.derive d₁ d₂ d₃ d₄ ss
  pure (keys, (d₁, d₂, d₃, d₄, ss))

/-- Alice's step with the first Diffie–Hellman agreement supplied explicitly as `d₁`. -/
def fgAliceTryWithD1 [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (u v : Fin n_p) (ikU : EC t) (ltpkV : t.Pub) (B : Bundle t)
    (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) (d₁ : Ans t t.Bytes) : Ans t (AView t) := do
  unless decide (B.identity = ltpkV) do throw (o.untrusted (prm.addr v))
  unless o.verify B.identity (o.encodeEC B.signed) B.signedSig do throw o.badSignature
  unless o.verify B.identity (o.encodePQ B.kyber) B.kyberSig do throw o.badSignature
  let ek ← key
  let self ← o.account ikU.1 (prm.addr u) B.identity (prm.addr v)
  let p : AParams t :=
    ⟨ikU, ek, B.identity, B.signed, B.one, B.signed, B.kyber, self⟩
  let d₁v ← d₁
  let d₂ ← o.agree ek.2 B.identity
  let d₃ ← o.agree ek.2 B.signed
  let d₄ ← B.one.mapM (o.agree ek.2)
  let (ss, ct) ← enc
  let keys ← o.derive d₁v d₂ d₃ d₄ ss
  pure ⟨p, keys, ct⟩

/-- Candidate responder `Sid` built from `BParams` and session metadata (used to detect
partner vs non-partner `.refused` queries before `o.derive` completes). -/
def fgCandidateRespSid {DHNorm : Type} {n_p : ℕ} (dhNorm : t.Pub → DHNorm)
    (resp sender : Fin n_p) (htype : AKE.FG.HandshakeType)
    (s : UAKE.BobSession t) (p : BParams t) : Sid t DHNorm n_p :=
  let sspkKem := match htype with | .full => none | .reduced => some s.pq.1
  let epkNorm := match htype, s.opk with
    | .full, some opk => some (dhNorm opk.1, s.pq.1) | _, _ => none
  ⟨sender, resp, dhNorm p.remote, dhNorm p.identity.1, dhNorm p.signed.1,
    sspkKem, epkNorm, dhNorm p.base, p.ct⟩

/-! ### Multi-user KEM binding reductions (`fgBindRed52`, `fgBindRed51`) -/

/-- Search recorded `(keyIndex, ct)` pairs for a `LEAK-BIND-SS-{CT,PK}` collision. -/
def findBindCollision [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    (o : Ops t) {n : ℕ} (keys : Fin n → t.PK × t.SK)
    (recs : List (ℕ × t.CT)) : Option (Fin n × t.CT × Fin n × t.CT) :=
  let validRecs : List (Fin n × t.CT) := recs.filterMap fun (idx, ct) =>
    if h : idx < n then some (⟨idx, h⟩, ct) else none
  validRecs.findSome? fun (i, cti) =>
    validRecs.findSome? fun (j, ctj) =>
      if KEMBinding.bindWins (fun sk ct => (o.decaps sk ct).toOption)
          (keys i).1 (keys i).2 cti (keys j).1 (keys j).2 ctj then
        some (i, cti, j, ctj)
      else
        none

/-- Common multi-user `LEAK-BIND-SS-{CT,PK}` reduction embedding all `n_p * n_ss` semi-static
KEM keys and up to `β.respCreates` full-mode responder ephemeral KEM keys into `keys`,
recording every `(keyIndex, ct)` processed by an honest initiator or responder, and
returning any winning collision pair without early collision abort. -/
def fgBindRedCore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [SampleableType t.Key] {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    KEMBinding.LeakAdversary t.PK t.SK t.CT (max 2 (fgNumKEM n_p n_ss β)) where
  run keys := do
    let M := max 2 (fgNumKEM n_p n_ss β)
    let lts ← drawFin n_p (fun _ => o.ecKeys)
    let sss ← drawFin n_p fun u => drawFin n_ss fun s => do
      let spk ← o.ecKeys
      let σspk ← o.sign (lts u).2 (o.encodeEC spk.1)
      let idx := u.val * n_ss + s.val
      let pqspk : PQ t :=
        if h : idx < M then keys ⟨idx, h⟩ else keys ⟨0, by omega⟩
      let σpq ← o.sign (lts u).2 (o.encodePQ pqspk.1)
      pure ⟨spk, σspk, pqspk, σpq⟩
    let btest ← $ᵗ Bool
    let hooks : FGSimHooks t DHNorm n_p n_ss (Option ℕ) ProbComp := {
      openResp := fun lts' sss' u _ ssidKEM htype => do
        let st ← get
        match htype with
        | .full => do
            let opk ← liftM o.ecKeys
            let idx := n_p * n_ss + st.respCount
            let (pq, idxOpt) ←
              if h : idx < M then pure (keys ⟨idx, h⟩, some idx)
              else do
                let pq ← liftM o.pqKeys
                pure (pq, none)
            match ← liftM (o.sign (lts' u).2 (o.encodePQ pq.1)) with
            | .ok σ => pure (some (⟨some opk, pq, σ⟩, idxOpt))
            | .error _ => pure none
        | .reduced =>
            let kb := sss' u ssidKEM
            match kb.pqspkSig with
            | .ok σ => pure (some (⟨none, kb.pqspk, σ⟩, some (u.val * n_ss + ssidKEM.val)))
            | .error _ => pure none
      aliceRun := fun lts' _ u _ msg => do
        let (key, enc) ← liftM (o.aliceDraw msg.bundle.kyber)
        match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 msg.bundle key enc with
        | .ok av =>
            let st ← get
            let maxIdx := min M (n_p * n_ss + st.respCount)
            let hitIdx? : Option ℕ :=
              (List.range maxIdx).find? fun k =>
                if h : k < M then decide ((keys ⟨k, h⟩).1 = msg.bundle.kyber) else false
            match hitIdx? with
            | some k =>
                modify fun s => { s with kemRecords := s.kemRecords ++ [(k, av.ct)] }
                pure (some av)
            | none => pure (some av)
        | .error _ => pure none
      bobRun := fun lts' sss' π ssidDH _ s hOpt msg => do
        match fgBobTry o prm π.oid msg.sender (lts' msg.sender).1 (lts' π.oid)
            (sss' π.oid ssidDH).spk s msg.wire with
        | .ok (some bv) =>
            match hOpt with
            | some k =>
                modify fun st => { st with kemRecords := st.kemRecords ++ [(k, bv.params.ct)] }
                pure (some bv)
            | none => pure (some bv)
        | _ => pure none
      onCorrLT := fun lts' u => pure (lts' u).2
      onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
    }
    let (_, st) ← runFGSim ProbCompLift.id prm dhNorm hooks lts sss btest A
    pure (findBindCollision o keys st.kemRecords)

/-- Named binding reduction for `pqxdh_fg_secure_kem` (Theorem 5.2 shape). -/
def fgBindRed52 [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [SampleableType t.Key] {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    KEMBinding.LeakAdversary t.PK t.SK t.CT (max 2 (fgNumKEM n_p n_ss β)) :=
  fgBindRedCore o prm dhNorm A β

/-- Named binding reduction for `pqxdh_fg_secure_classic` (Theorem 5.1 shape). -/
def fgBindRed51 [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [SampleableType t.Key] {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    KEMBinding.LeakAdversary t.PK t.SK t.CT (max 2 (fgNumKEM n_p n_ss β)) :=
  fgBindRedCore o prm dhNorm A β

/-! ### Oracle query helpers for game reductions -/

private abbrev FGSigSpec (t : Types) :=
  SignatureAlg.JointSpec t.Bytes (Ans t t.Sig) t.Pub (Ans t t.Bytes)

private def fgSignQ (m : t.Bytes) : OracleComp (FGSigSpec t) (Ans t t.Sig) :=
  query (spec := FGSigSpec t) (Sum.inr (Sum.inl m))

private def fgAgreeQ (Y : t.Pub) : OracleComp (FGSigSpec t) (Ans t t.Bytes) :=
  query (spec := FGSigSpec t) (Sum.inr (Sum.inr Y))

private def fgCcaDecQ (ct : t.CT) : OracleComp (UAKE.GCCASpec t) (UAKE.GDecOut t) :=
  query (spec := UAKE.GCCASpec t) (Sum.inr (Sum.inl ct))

private def fgCcaChalQ : OracleComp (UAKE.GCCASpec t) (Option (EC t × t.CT × t.Bytes)) :=
  query (spec := UAKE.GCCASpec t) (Sum.inr (Sum.inr ()))

private def fgPrfQ (x : UAKE.GIn t) : OracleComp (UAKE.GPRFSpec t) (Option (Keys t)) :=
  query (spec := UAKE.GPRFSpec t) (Sum.inr x)

private def fgOdhDeriveQ (T : UAKE.GTemplate t) : OracleComp (UAKE.GODHSpec t) (UAKE.GODHOut t) :=
  query (spec := UAKE.GODHSpec t) (Sum.inr (Sum.inl T))

private def fgOdhChalQ (c : UAKE.GChallenge t) :
    OracleComp (UAKE.GODHSpec t) (Option (UAKE.GChalOut t)) :=
  query (spec := UAKE.GODHSpec t) (Sum.inr (Sum.inr c))

private def fgSlotDeriveQ {s : DHSlotKind} (T : UAKE.GTemplate t) :
    OracleComp (SlotSpec t s) (UAKE.GODHOut t) :=
  query (spec := SlotSpec t s) (Sum.inr (Sum.inl T))

private def fgSlotChalQ {s : DHSlotKind} (c : SlotChallenge t s) :
    OracleComp (SlotSpec t s) (Option (UAKE.GChalOut t)) :=
  query (spec := SlotSpec t s) (Sum.inr (Sum.inr (Sum.inl c)))

private def fgSlotSignQ {s : DHSlotKind} (m : t.Bytes) :
    OracleComp (SlotSpec t s) (Option (Ans t t.Sig)) :=
  query (spec := SlotSpec t s) (Sum.inr (Sum.inr (Sum.inr m)))

private def fgOdh2DeriveQ (T : G2Template t) : OracleComp (GODH2Spec t) (UAKE.GODHOut t) :=
  query (spec := GODH2Spec t) (Sum.inr (Sum.inl T))

private def fgOdh2ChalQ (c : G2Challenge t) :
    OracleComp (GODH2Spec t) (Option (UAKE.GChalOut t)) :=
  query (spec := GODH2Spec t) (Sum.inr (Sum.inr (Sum.inl c)))

private def fgOdh2SignQ (m : t.Bytes) : OracleComp (GODH2Spec t) (Option (Ans t t.Sig)) :=
  query (spec := GODH2Spec t) (Sum.inr (Sum.inr (Sum.inr m)))

private def liftProbToSpec {ι : Type} {spec : OracleSpec ι} :
    ProbCompLift (OracleComp (unifSpec + spec)) :=
  ProbCompLift.ofMonadLift (OracleComp (unifSpec + spec))

/-! ### Joint signature reductions (Cases A, C, D, F) -/

/-- Shared joint EUF-CMA reduction: guesses a target user `v* : Fin n_p`, embeds the
challenge public key `pk` as `lts v*`, answers `v*`'s signing and identity-agreement calls
via the joint game oracles, captures any fresh valid signature submitted under `pk` prior
to `CorruptLT(v*)`, and falls back to a pre-signed message when no forgery occurs. -/
def fgSigRedCore [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (_β : AKE.FG.Budget) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree where
  main pk := do
    let dummy ← (o.ecKeys : ProbComp (EC t))
    let mFallback := o.encodeEC dummy.1
    let σFallback ← fgSignQ mFallback
    if hnp : n_p = 0 then
      pure (mFallback, σFallback)
    else
      have : NeZero n_p := ⟨hnp⟩
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let lts ← drawFinM n_p fun u =>
        if u = vStar then pure (pk, dummy.2) else (o.ecKeys : ProbComp (EC t))
      let signFor (u : Fin n_p) (m : t.Bytes) :
          StateT (List t.Bytes) (OracleComp (FGSigSpec t)) (Ans t t.Sig) :=
        if u = vStar then do
          modify (m :: ·)
          liftM (fgSignQ m)
        else liftM (o.sign (lts u).2 m : ProbComp _)
      let (sss, initSigned) ← (drawFinM n_p fun u => drawFinM n_ss fun _ => do
        let spk ← liftM (o.ecKeys : ProbComp (EC t))
        let σspk ← signFor u (o.encodeEC spk.1)
        let pqspk ← liftM (o.pqKeys : ProbComp (PQ t))
        let σpq ← signFor u (o.encodePQ pqspk.1)
        pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch t)).run [mFallback]
      let btest ← ($ᵗ Bool : ProbComp Bool)
      let hooks : FGSimHooks t DHNorm n_p n_ss Unit (OracleComp (FGSigSpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          match htype with
          | .full => do
              let opk ← liftM (o.ecKeys : ProbComp (EC t))
              let pq ← liftM (o.pqKeys : ProbComp (PQ t))
              let m := o.encodePQ pq.1
              let σ? ← if u = vStar then do
                  modify fun st => { st with signedMsgs := m :: st.signedMsgs }
                  liftM (fgSignQ m)
                else liftM (o.sign (lts' u).2 m : ProbComp _)
              match σ? with
              | .ok σ => pure (some (⟨some opk, pq, σ⟩, ()))
              | .error _ => pure none
          | .reduced =>
              match (sss' u ssidKEM).pqspkSig with
              | .ok σ => pure (some (⟨none, (sss' u ssidKEM).pqspk, σ⟩, ()))
              | .error _ => pure none
        aliceRun := fun lts' _ u _ msg => do
          let B := msg.bundle
          let st ← get
          if msg.peer = vStar && !st.env.corrLT vStar && decide (B.identity = pk) then
            let mEC := o.encodeEC B.signed
            let mPQ := o.encodePQ B.kyber
            if o.verify pk mEC B.signedSig && decide (mEC ∉ st.signedMsgs) then
              modify fun s => { s with
                capturedForgery := s.capturedForgery.orElse fun _ => some (mEC, B.signedSig) }
            if o.verify pk mPQ B.kyberSig && decide (mPQ ∉ st.signedMsgs) then
              modify fun s => { s with
                capturedForgery := s.capturedForgery.orElse fun _ => some (mPQ, B.kyberSig) }
          let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
          if u = vStar then do
            let d₁ ← liftM (fgAgreeQ B.signed)
            match fgAliceTryWithD1 o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc d₁ with
            | .ok av => pure (some av)
            | .error _ => pure none
          else
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH _ s _ msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let d₂ ← if π.oid = vStar then liftM (fgAgreeQ p.base)
                else pure (o.agree p.identity.2 p.base)
              match fgBobCoreWith o p d₂ with
              | .ok (keys, _) => pure (some ⟨p, keys⟩)
              | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => do
          if u = vStar then modify fun st => { st with aborted := true }
          pure (lts' u).2
        onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
      }
      let ltpk : Fin n_p → t.Pub := fun u => (lts u).1
      let sspk : Fin n_p → Fin n_ss → SSBatchPub t := fun u s => (sss u s).pub
      let initSt : FGSimState t DHNorm n_p n_ss Unit :=
        { FGSimState.init ltpk sspk with signedMsgs := initSigned }
      let (_, st) ←
        (simulateQ (fgSimOpImpl liftProbToSpec prm dhNorm hooks lts sss btest)
          (A.run ltpk sspk)).run initSt
      match st.capturedForgery with
      | some (m, σ) => pure (m, .ok σ)
      | none => pure (mFallback, σFallback)

/-- Case A (`cleanLTSS`) joint signature reduction. -/
def fgSigRed_LTSS [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree :=
  fgSigRedCore o prm dhNorm A β

/-- Case C (`cleanESS ∧ full`) joint signature reduction. -/
def fgSigRed_ESS_full [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree :=
  fgSigRedCore o prm dhNorm A β

/-- Case D (`cleanESS ∧ reduced`) joint signature reduction. -/
def fgSigRed_ESS_red [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree :=
  fgSigRedCore o prm dhNorm A β

/-- Case F (`cleanEE ∧ cleansigE ∧ full`) joint signature reduction. -/
def fgSigRed_EE_sig [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    SignatureAlg.JointAdversary (UAKE.sigOf o) o.agree :=
  fgSigRedCore o prm dhNorm A β

/-! ### Finalization helper for distinguishing reductions -/

open Classical in
/-- Common boolean output of a distinguishing reduction targeting a clean predicate `clean`
and case predicate `casePred`: outputs `b'` iff the guessed challenge session was tested,
no abort or non-partner refusal occurred, `sound` and `fresh clean` hold, and `casePred`
holds on the tested session; outputs `false` otherwise. -/
def fgDistOutput [DecidableEq t.Key] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq DHNorm]
    {n_p n_ss : ℕ} {η : Type}
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η)
      (FGSession t DHNorm n_p n_ss η))
    (casePred : FGEnv t DHNorm n_p n_ss η → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss η → Prop)
    (b' : Bool) (st : FGSimState t DHNorm n_p n_ss η) : Bool :=
  if st.chalUsed && !st.nonPartnerRefused && !st.aborted then
    match st.chalSessId with
    | some id =>
        if st.env.testSess = some id then
          match st.env.sessions.lookup id with
          | some π =>
              if AKE.FG.sound st.env ∧ AKE.FG.fresh clean st.env ∧ casePred st.env id π then
                b'
              else false
          | none => false
        else false
    | none => false
  else false

/-! ### `GenINDCCA` reductions (semi-static ESS and ephemeral EE) -/

/-- Shared `GenINDCCA` reduction for semi-static KEM (`reduced` mode): guesses
`(v*, s*, i*)`, embeds the challenge KEM public key `pk` into `sss v* s*`, delegates
decapsulation on `pk` to `fgCcaDecQ` (detecting partner vs non-partner `.refused`), and
invokes `fgCcaChalQ` on initiator step `i*` when the bundle is reduced, targets `pk`, and
`(v*, s*, .kem)` is uncorrupted. -/
def fgCcaRedSSCore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o where
  run pk := do
    if h0 : n_p = 0 ∨ n_ss = 0 ∨ β.initSends = 0 then
      pure false
    else
      have : NeZero n_p := ⟨fun h => h0 (Or.inl h)⟩
      have : NeZero n_ss := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let sStar ← ($ᵗ Fin n_ss : ProbComp (Fin n_ss))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyPQ ← (o.pqKeys : ProbComp (PQ t))
      let lts ← (drawFin n_p (fun _ => o.ecKeys) : ProbComp _)
      let sss ← drawFinM n_p fun u => drawFinM n_ss fun s => do
        let spk ← (o.ecKeys : ProbComp (EC t))
        let σspk ← (o.sign (lts u).2 (o.encodeEC spk.1) : ProbComp _)
        let pqspk : PQ t ← if u = vStar ∧ s = sStar then pure (pk, dummyPQ.2)
          else (o.pqKeys : ProbComp (PQ t))
        let σpq ← (o.sign (lts u).2 (o.encodePQ pqspk.1) : ProbComp _)
        pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch t)
      let hooks : FGSimHooks t DHNorm n_p n_ss Bool (OracleComp (UAKE.GCCASpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
          | none => pure none
          | some s =>
              let isTarget := decide (htype = .reduced ∧ u = vStar ∧ ssidKEM = sStar)
              pure (some (s, isTarget))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted && B.one.isNone &&
            decide (msg.peer = vStar) && decide (B.kyber = pk) &&
            !st.env.corrSS vStar sStar .kem &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match ← liftM fgCcaChalQ with
            | none => pure none
            | some (a, ct, ss) =>
                match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B
                    (.ok a) (.ok (ss, ct)) with
                | .ok av =>
                    modify fun s => { s with
                      chalUsed := true
                      chalSessId := some (u, sessIdx)
                      chalKeys := some av.keys
                      chalSS := some ss
                      chalCT := some ct }
                    pure (some av)
                | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s isTarget msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let ss? : Ans t t.Bytes ← if isTarget then do
                  match ← liftM (fgCcaDecQ p.ct) with
                  | .ans r => pure r
                  | .refused =>
                      let st ← get
                      let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                      if st.chalSid = some candSid then
                        pure (match st.chalSS with | some k => .ok k | none => .error o.badBase)
                      else do
                        modify fun st' => { st' with nonPartnerRefused := true }
                        pure (.error o.badBase)
                else pure (o.decaps p.kyber.2 p.ct)
              match bobCore { o with decaps := fun _ _ => ss? } p with
              | .ok (keys, _) => pure (some ⟨p, keys⟩)
              | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => do
          if u = vStar ∧ s = sStar ∧ slot = .kem then
            modify fun st => { st with aborted := true }
          pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput clean casePred b' st)

/-- Shared `GenINDCCA` reduction for full-mode ephemeral KEM (`EE`): guesses `(r*, i*)`,
embeds the challenge KEM public key `pk` into responder creation `r*`, delegates
decapsulation on that responder to `fgCcaDecQ`, and invokes `fgCcaChalQ` on initiator step
`i*` when the bundle is full and targets `pk`. -/
def fgCcaRedEECore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o where
  run pk := do
    if h0 : n_p = 0 ∨ β.initSends = 0 ∨ β.respCreates = 0 then
      pure false
    else
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.respCreates := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let rStar ← ($ᵗ Fin β.respCreates : ProbComp (Fin β.respCreates))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyPQ ← (o.pqKeys : ProbComp (PQ t))
      let (lts, sss) ← (fgSetup o n_p n_ss : ProbComp _)
      let hooks : FGSimHooks t DHNorm n_p n_ss Bool (OracleComp (UAKE.GCCASpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          let st ← get
          if htype = .full ∧ st.respCount = rStar.val then do
            let opk ← liftM (o.ecKeys : ProbComp (EC t))
            match ← liftM (o.sign (lts' u).2 (o.encodePQ pk) : ProbComp _) with
            | .ok σ => pure (some (⟨some opk, (pk, dummyPQ.2), σ⟩, true))
            | .error _ => pure none
          else do
            match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
            | none => pure none
            | some s => pure (some (s, false))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted && B.one.isSome &&
            decide (B.kyber = pk) &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match ← liftM fgCcaChalQ with
            | none => pure none
            | some (a, ct, ss) =>
                match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B
                    (.ok a) (.ok (ss, ct)) with
                | .ok av =>
                    modify fun s => { s with
                      chalUsed := true
                      chalSessId := some (u, sessIdx)
                      chalKeys := some av.keys
                      chalSS := some ss
                      chalCT := some ct }
                    pure (some av)
                | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s isTarget msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let ss? : Ans t t.Bytes ← if isTarget then do
                  match ← liftM (fgCcaDecQ p.ct) with
                  | .ans r => pure r
                  | .refused =>
                      let st ← get
                      let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                      if st.chalSid = some candSid then
                        pure (match st.chalSS with | some k => .ok k | none => .error o.badBase)
                      else do
                        modify fun st' => { st' with nonPartnerRefused := true }
                        pure (.error o.badBase)
                else pure (o.decaps p.kyber.2 p.ct)
              match bobCore { o with decaps := fun _ _ => ss? } p with
              | .ok (keys, _) => pure (some ⟨p, keys⟩)
              | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput clean casePred b' st)

/-! ### `GenPRF` reductions (semi-static ESS and ephemeral EE) -/

/-- Shared `GenPRF` reduction for semi-static KEM (`reduced` mode): guesses `(v*, s*, i*)`,
simulates the game honestly except that on the target initiator session `i*` (when reduced,
targeting `(v*, s*)`, and uncorrupted) it queries `fgPrfQ` on the Diffie–Hellman 4-tuple
to derive the session keys (and any responder session matching `chalCT` on `(v*, s*)` also
queries `fgPrfQ`). -/
def fgPrfRedSSCore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o where
  run := do
    if h0 : n_p = 0 ∨ n_ss = 0 ∨ β.initSends = 0 then
      pure false
    else
      have : NeZero n_p := ⟨fun h => h0 (Or.inl h)⟩
      have : NeZero n_ss := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let sStar ← ($ᵗ Fin n_ss : ProbComp (Fin n_ss))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let (lts, sss) ← (fgSetup o n_p n_ss : ProbComp _)
      let pkStar := (sss vStar sStar).pqspk.1
      let hooks : FGSimHooks t DHNorm n_p n_ss Bool (OracleComp (UAKE.GPRFSpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
          | none => pure none
          | some s =>
              pure (some (s, decide (htype = .reduced ∧ u = vStar ∧ ssidKEM = sStar)))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted && B.one.isNone &&
            decide (msg.peer = vStar) && decide (B.kyber = pkStar) &&
            !st.env.corrSS vStar sStar .kem &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match key, enc with
            | .ok ek, .ok (_, ct) =>
                match o.agree (lts' u).2 B.signed, o.agree ek.2 B.identity,
                    o.agree ek.2 B.signed, B.one.mapM (o.agree ek.2) with
                | .ok d₁, .ok d₂, .ok d₃, .ok d₄ => do
                    match ← liftM (fgPrfQ (d₁, d₂, d₃, d₄)) with
                    | none => pure none
                    | some keys =>
                        match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok keys } prm u
                            msg.peer (lts' u) (lts' msg.peer).1 B (.ok ek) enc with
                        | .ok av =>
                            modify fun s => { s with
                              chalUsed := true
                              chalSessId := some (u, sessIdx)
                              chalKeys := some keys
                              chalCT := some ct }
                            pure (some av)
                        | .error _ => pure none
                | _, _, _, _ => pure none
            | _, _ => pure none
          else
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH _ s isTarget msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let st ← get
              if isTarget ∧ st.chalCT = some p.ct then
                if o.canonical p.base then
                  match o.agree p.signed.2 p.remote, o.agree p.identity.2 p.base,
                      o.agree p.signed.2 p.base, p.one.mapM (fun k => o.agree k.2 p.base) with
                  | .ok d₁, .ok d₂, .ok d₃, .ok d₄ => do
                      match ← liftM (fgPrfQ (d₁, d₂, d₃, d₄)) with
                      | some keys => pure (some ⟨p, keys⟩)
                      | none => pure none
                  | _, _, _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => do
          if u = vStar ∧ s = sStar ∧ slot = .kem then
            modify fun st => { st with aborted := true }
          pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput clean casePred b' st)

/-- Shared `GenPRF` reduction for full-mode ephemeral KEM (`EE`): guesses `(r*, i*)` and
replaces the KDF on responder `r*`'s ephemeral KEM key with `fgPrfQ`. -/
def fgPrfRedEECore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss (Option t.PK))
      (FGSession t DHNorm n_p n_ss (Option t.PK)))
    (casePred : FGEnv t DHNorm n_p n_ss (Option t.PK) → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss (Option t.PK) → Prop)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o where
  run := do
    if h0 : n_p = 0 ∨ β.initSends = 0 ∨ β.respCreates = 0 then
      pure false
    else
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.respCreates := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let rStar ← ($ᵗ Fin β.respCreates : ProbComp (Fin β.respCreates))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let (lts, sss) ← (fgSetup o n_p n_ss : ProbComp _)
      let hooks : FGSimHooks t DHNorm n_p n_ss (Option t.PK) (OracleComp (UAKE.GPRFSpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          let st ← get
          match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
          | none => pure none
          | some s =>
              let tag := if htype = .full ∧ st.respCount = rStar.val then some s.pq.1 else none
              pure (some (s, tag))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
          let targetPk? : Option t.PK := st.env.sessions.findSome? fun p =>
            match p.2.proto with
            | .respAwaiting _ _ _ _ (some pk) => some pk
            | _ => none
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted && B.one.isSome &&
            decide (targetPk? = some B.kyber) &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match key, enc with
            | .ok ek, .ok (_, ct) =>
                match o.agree (lts' u).2 B.signed, o.agree ek.2 B.identity,
                    o.agree ek.2 B.signed, B.one.mapM (o.agree ek.2) with
                | .ok d₁, .ok d₂, .ok d₃, .ok d₄ => do
                    match ← liftM (fgPrfQ (d₁, d₂, d₃, d₄)) with
                    | none => pure none
                    | some keys =>
                        match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok keys } prm u
                            msg.peer (lts' u) (lts' msg.peer).1 B (.ok ek) enc with
                        | .ok av =>
                            modify fun s => { s with
                              chalUsed := true
                              chalSessId := some (u, sessIdx)
                              chalKeys := some keys
                              chalCT := some ct }
                            pure (some av)
                        | .error _ => pure none
                | _, _, _, _ => pure none
            | _, _ => pure none
          else
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH _ s tag msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let st ← get
              if tag.isSome ∧ st.chalCT = some p.ct then
                if o.canonical p.base then
                  match o.agree p.signed.2 p.remote, o.agree p.identity.2 p.base,
                      o.agree p.signed.2 p.base, p.one.mapM (fun k => o.agree k.2 p.base) with
                  | .ok d₁, .ok d₂, .ok d₃, .ok d₄ => do
                      match ← liftM (fgPrfQ (d₁, d₂, d₃, d₄)) with
                      | some keys => pure (some ⟨p, keys⟩)
                      | none => pure none
                  | _, _, _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput clean casePred b' st)

/-! ### Named Theorem 5.2 reductions -/

/-- Theorem 5.2 `cleanQ_ESS` `GenINDCCA` reduction. -/
def fgCcaRed52_ESS [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o :=
  fgCcaRedSSCore o prm dhNorm cleanPQXDHQ cleanQ_ESS A β

/-- Theorem 5.2 `cleanQ_ESS` `GenPRF` reduction. -/
def fgPrfRed52_ESS [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o :=
  fgPrfRedSSCore o prm dhNorm cleanPQXDHQ cleanQ_ESS A β

/-- Theorem 5.2 `cleanQ_EE` `GenINDCCA` reduction. -/
def fgCcaRed52_EE [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o :=
  fgCcaRedEECore o prm dhNorm cleanPQXDHQ cleanQ_EE A β

/-- Theorem 5.2 `cleanQ_EE` `GenPRF` reduction. -/
def fgPrfRed52_EE [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o :=
  fgPrfRedEECore o prm dhNorm cleanPQXDHQ cleanQ_EE A β

/-! ### Named Theorem 5.1 ODH / CCA / PRF reductions (Cases A–F) -/

/-- Case A (`cleanLTSS`) two-sided `GenODH2` reduction: embeds `a` as initiator `u*`'s
long-term key (with signing oracle `withSignA = true`) and `b` as responder `v*`'s
semi-static DH key at epoch `s*`. Invokes `fgOdh2ChalQ` on initiator step `i*` only when
`u = u*`, `peer = v*`, `B.signed = bpub`, and neither `u*` nor `(v*, s*, .dh)` is
corrupted. -/
def fgOdh2Red_LTSS [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    GenODH2Adversary o true where
  run apub bpub := do
    if h0 : n_p = 0 ∨ n_ss = 0 ∨ β.initSends = 0 then
      pure false
    else
      have : NeZero n_p := ⟨fun h => h0 (Or.inl h)⟩
      have : NeZero n_ss := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let uStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let sStar ← ($ᵗ Fin n_ss : ProbComp (Fin n_ss))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyEC ← (o.ecKeys : ProbComp (EC t))
      let lts ← drawFinM n_p fun u =>
        if u = uStar then pure (apub, dummyEC.2) else (o.ecKeys : ProbComp (EC t))
      let signFor (u : Fin n_p) (m : t.Bytes) : OracleComp (GODH2Spec t) (Ans t t.Sig) :=
        if u = uStar then do
          match ← fgOdh2SignQ m with
          | some r => pure r
          | none => pure (.error o.badSignature)
        else (o.sign (lts u).2 m : ProbComp _)
      let sss ← drawFinM n_p fun u => drawFinM n_ss fun s => do
        let spk : EC t ← if u = vStar ∧ s = sStar then pure (bpub, dummyEC.2)
          else (o.ecKeys : ProbComp (EC t))
        let σspk ← signFor u (o.encodeEC spk.1)
        let pqspk ← (o.pqKeys : ProbComp (PQ t))
        let σpq ← signFor u (o.encodePQ pqspk.1)
        pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch t)
      let hooks : FGSimHooks t DHNorm n_p n_ss Unit (OracleComp (GODH2Spec t)) := {
        openResp := fun _ sss' u _ ssidKEM htype => do
          match htype with
          | .full => do
              let opk ← liftM (o.ecKeys : ProbComp (EC t))
              let pq ← liftM (o.pqKeys : ProbComp (PQ t))
              let σ? ← liftM (signFor u (o.encodePQ pq.1))
              match σ? with
              | .ok σ => pure (some (⟨some opk, pq, σ⟩, ()))
              | .error _ => pure none
          | .reduced =>
              match (sss' u ssidKEM).pqspkSig with
              | .ok σ => pure (some (⟨none, (sss' u ssidKEM).pqspk, σ⟩, ()))
              | .error _ => pure none
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted &&
            decide (u = uStar) && decide (msg.peer = vStar) && decide (B.signed = bpub) &&
            !st.env.corrLT uStar && !st.env.corrSS vStar sStar .dh &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match ← liftM (fgOdh2ChalQ ⟨B.kyber, B.identity, B.one⟩) with
            | none => pure none
            | some r =>
                match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm u
                    msg.peer (lts' u) (lts' msg.peer).1 B
                    (.ok (r.apub, dummyEC.2)) (.ok (r.ss, r.ct)) with
                | .ok av =>
                    modify fun s => { s with
                      chalUsed := true
                      chalSessId := some (u, sessIdx)
                      chalKeys := some r.keys }
                    pure (some av)
                | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            if u = uStar then
              if fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B then
                match key, enc with
                | .ok ek, .ok (ss, ct) =>
                    match o.agree ek.2 B.identity, o.agree ek.2 B.signed,
                        B.one.mapM (o.agree ek.2) with
                    | .ok d₂, .ok d₃, .ok d₄ =>
                        let s₁ : G2Slot t := if B.signed = bpub then .agreeAB else .agreeA B.signed
                        match ← liftM (fgOdh2DeriveQ ⟨s₁, .lit d₂, .lit d₃, d₄.map .lit, ss⟩) with
                        | .ok keys =>
                            match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok keys } prm u
                                msg.peer (lts' u) (lts' msg.peer).1 B (.ok ek) (.ok (ss, ct)) with
                            | .ok av => pure (some av)
                            | .error _ => pure none
                        | .refused =>
                            modify fun st' => { st' with nonPartnerRefused := true }
                            pure none
                        | .err => pure none
                    | _, _, _ => pure none
                | _, _ => pure none
              else pure none
            else
              match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
              | .ok av => pure (some av)
              | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s _ msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              let usesA := decide (π.oid = uStar)
              let usesB := decide (π.oid = vStar ∧ ssidDH = sStar)
              if usesA || usesB then
                if o.canonical p.base then
                  match p.one.mapM (fun k => o.agree k.2 p.base), o.decaps p.kyber.2 p.ct with
                  | .ok d₄, .ok ss =>
                      let s₁? : Option (G2Slot t) :=
                        if usesB then
                          some (if p.remote = apub then .agreeAB else .agreeB p.remote)
                        else (o.agree p.signed.2 p.remote).toOption.map .lit
                      let s₂? : Option (G2Slot t) :=
                        if usesA then some (.agreeA p.base)
                        else (o.agree p.identity.2 p.base).toOption.map .lit
                      let s₃? : Option (G2Slot t) :=
                        if usesB then some (.agreeB p.base)
                        else (o.agree p.signed.2 p.base).toOption.map .lit
                      match s₁?, s₂?, s₃? with
                      | some s₁, some s₂, some s₃ => do
                          match ← liftM (fgOdh2DeriveQ ⟨s₁, s₂, s₃, d₄.map .lit, ss⟩) with
                          | .ok keys => pure (some ⟨p, keys⟩)
                          | .refused =>
                              let st ← get
                              let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                              if st.chalSid = some candSid then
                                pure (st.chalKeys.map fun k => ⟨p, k⟩)
                              else do
                                modify fun st' => { st' with nonPartnerRefused := true }
                                pure none
                          | .err => pure none
                      | _, _, _ => pure none
                  | _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => do
          if u = uStar then modify fun st => { st with aborted := true }
          pure (lts' u).2
        onCorrSS := fun sss' u s slot => do
          if u = vStar ∧ s = sStar ∧ slot = .dh then
            modify fun st => { st with aborted := true }
          pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput cleanPQXDH (fun env _ π => cleanLTSS env π) b' st)

/-- Case B (`cleanELT`) one-sided `GenSlotODH .dh2 true` reduction: embeds `b` as responder
`v*`'s long-term identity key (using the signing oracle for `v*`'s prekey signatures),
invokes `fgSlotChalQ (.dh2 ...)` on initiator step `i*` when `peer = v*` and `v*` is
uncorrupted, and sets `nonPartnerRefused` whenever a non-`sid`-partner responder hits
`.refused`. -/
def fgOdhRed_ELT [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    GenSlotODHAdversary o .dh2 true where
  run bpub := do
    if h0 : n_p = 0 ∨ β.initSends = 0 then
      pure false
    else
      have : NeZero n_p := ⟨fun h => h0 (Or.inl h)⟩
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr h)⟩
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyEC ← (o.ecKeys : ProbComp (EC t))
      let lts ← drawFinM n_p fun u =>
        if u = vStar then pure (bpub, dummyEC.2) else (o.ecKeys : ProbComp (EC t))
      let signFor (u : Fin n_p) (m : t.Bytes) : OracleComp (SlotSpec t .dh2) (Ans t t.Sig) :=
        if u = vStar then do
          match ← fgSlotSignQ (s := .dh2) m with
          | some r => pure r
          | none => pure (.error o.badSignature)
        else (o.sign (lts u).2 m : ProbComp _)
      let sss ← drawFinM n_p fun u => drawFinM n_ss fun _ => do
        let spk ← (o.ecKeys : ProbComp (EC t))
        let σspk ← signFor u (o.encodeEC spk.1)
        let pqspk ← (o.pqKeys : ProbComp (PQ t))
        let σpq ← signFor u (o.encodePQ pqspk.1)
        pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch t)
      let hooks : FGSimHooks t DHNorm n_p n_ss Unit (OracleComp (SlotSpec t .dh2)) := {
        openResp := fun _ sss' u _ ssidKEM htype => do
          match htype with
          | .full => do
              let opk ← liftM (o.ecKeys : ProbComp (EC t))
              let pq ← liftM (o.pqKeys : ProbComp (PQ t))
              let σ? ← liftM (signFor u (o.encodePQ pq.1))
              match σ? with
              | .ok σ => pure (some (⟨some opk, pq, σ⟩, ()))
              | .error _ => pure none
          | .reduced =>
              match (sss' u ssidKEM).pqspkSig with
              | .ok σ => pure (some (⟨none, (sss' u ssidKEM).pqspk, σ⟩, ()))
              | .error _ => pure none
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted &&
            decide (msg.peer = vStar) && !st.env.corrLT vStar &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            let d₁Slot? : Option (UAKE.GSlot t) :=
              if u = vStar then some (.agreeB B.signed)
              else (o.agree (lts' u).2 B.signed).toOption.map .lit
            match d₁Slot? with
            | none => pure none
            | some d₁s => do
                match ← liftM (fgSlotChalQ (.dh2 B.kyber d₁s B.signed B.one)) with
                | none => pure none
                | some r =>
                    match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm u
                        msg.peer (lts' u) (lts' msg.peer).1 B
                        (.ok (r.apub, dummyEC.2)) (.ok (r.ss, r.ct)) with
                    | .ok av =>
                        modify fun s => { s with
                          chalUsed := true
                          chalSessId := some (u, sessIdx)
                          chalKeys := some r.keys }
                        pure (some av)
                    | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            if u = vStar then
              if fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B then
                match key, enc with
                | .ok ek, .ok (ss, ct) =>
                    match o.agree ek.2 B.identity, o.agree ek.2 B.signed,
                        B.one.mapM (o.agree ek.2) with
                    | .ok d₂, .ok d₃, .ok d₄ =>
                        match ← liftM (fgSlotDeriveQ (s := .dh2)
                            ⟨.agreeB B.signed, .lit d₂, .lit d₃, d₄.map .lit, ss⟩) with
                        | .ok keys =>
                            match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok keys } prm u
                                msg.peer (lts' u) (lts' msg.peer).1 B (.ok ek) (.ok (ss, ct)) with
                            | .ok av => pure (some av)
                            | .error _ => pure none
                        | .refused =>
                            modify fun st' => { st' with nonPartnerRefused := true }
                            pure none
                        | .err => pure none
                    | _, _, _ => pure none
                | _, _ => pure none
              else pure none
            else
              match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
              | .ok av => pure (some av)
              | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s _ msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              if π.oid = vStar then
                if o.canonical p.base then
                  match o.agree p.signed.2 p.remote, o.agree p.signed.2 p.base,
                      p.one.mapM (fun k => o.agree k.2 p.base), o.decaps p.kyber.2 p.ct with
                  | .ok d₁, .ok d₃, .ok d₄, .ok ss =>
                      match ← liftM (fgSlotDeriveQ (s := .dh2)
                          ⟨.lit d₁, .agreeB p.base, .lit d₃, d₄.map .lit, ss⟩) with
                      | .ok keys => pure (some ⟨p, keys⟩)
                      | .refused =>
                          let st ← get
                          let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                          if st.chalSid = some candSid then
                            pure (st.chalKeys.map fun k => ⟨p, k⟩)
                          else do
                            modify fun st' => { st' with nonPartnerRefused := true }
                            pure none
                      | .err => pure none
                  | _, _, _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => do
          if u = vStar then modify fun st => { st with aborted := true }
          pure (lts' u).2
        onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput cleanPQXDH cleanELT b' st)

/-- Shared `UAKE.GenODH` reduction for Cases C (`cleanESS ∧ full`) and D (`cleanESS ∧
reduced`): embeds `b` as `spk` at `(v*, s*)`, delegates responder derivations using that
`spk` to `fgOdhDeriveQ`, and invokes `fgOdhChalQ` on initiator step `i*` when the bundle
matches `reqMode`, targets `(v*, s*)`, and `(v*, s*, .dh)` is uncorrupted. -/
def fgOdhRedESSCore [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (reqMode : AKE.FG.HandshakeType)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenODHAdversary o where
  run bpub := do
    if h0 : n_p = 0 ∨ n_ss = 0 ∨ β.initSends = 0 then
      pure false
    else
      have : NeZero n_p := ⟨fun h => h0 (Or.inl h)⟩
      have : NeZero n_ss := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let vStar ← ($ᵗ Fin n_p : ProbComp (Fin n_p))
      let sStar ← ($ᵗ Fin n_ss : ProbComp (Fin n_ss))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyEC ← (o.ecKeys : ProbComp (EC t))
      let lts ← (drawFin n_p (fun _ => o.ecKeys) : ProbComp _)
      let sss ← drawFinM n_p fun u => drawFinM n_ss fun s => do
        let spk : EC t ← if u = vStar ∧ s = sStar then pure (bpub, dummyEC.2)
          else (o.ecKeys : ProbComp (EC t))
        let σspk ← (o.sign (lts u).2 (o.encodeEC spk.1) : ProbComp _)
        let pqspk ← (o.pqKeys : ProbComp (PQ t))
        let σpq ← (o.sign (lts u).2 (o.encodePQ pqspk.1) : ProbComp _)
        pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch t)
      let hooks : FGSimHooks t DHNorm n_p n_ss Unit (OracleComp (UAKE.GODHSpec t)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
          | none => pure none
          | some s => pure (some (s, ()))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let modeOk := match reqMode with | .full => B.one.isSome | .reduced => B.one.isNone
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted && modeOk &&
            decide (msg.peer = vStar) && decide (B.signed = bpub) &&
            !st.env.corrSS vStar sStar .dh &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match o.agree (lts' u).2 B.signed with
            | .error _ => pure none
            | .ok d₁ =>
                match ← liftM (fgOdhChalQ ⟨B.kyber, d₁, B.identity, B.one⟩) with
                | none => pure none
                | some r =>
                    match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm u
                        msg.peer (lts' u) (lts' msg.peer).1 B
                        (.ok (r.apub, dummyEC.2)) (.ok (r.ss, r.ct)) with
                    | .ok av =>
                        modify fun s => { s with
                          chalUsed := true
                          chalSessId := some (u, sessIdx)
                          chalKeys := some r.keys }
                        pure (some av)
                    | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s _ msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              if π.oid = vStar ∧ ssidDH = sStar then
                if o.canonical p.base then
                  match o.agree p.identity.2 p.base,
                      p.one.mapM (fun k => o.agree k.2 p.base), o.decaps p.kyber.2 p.ct with
                  | .ok d₂, .ok d₄, .ok ss =>
                      match ← liftM (fgOdhDeriveQ
                          ⟨.agreeB p.remote, .lit d₂, .agreeB p.base, d₄.map .lit, ss⟩) with
                      | .ok keys => pure (some ⟨p, keys⟩)
                      | .refused =>
                          let st ← get
                          let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                          if st.chalSid = some candSid then
                            pure (st.chalKeys.map fun k => ⟨p, k⟩)
                          else do
                            modify fun st' => { st' with nonPartnerRefused := true }
                            pure none
                      | .err => pure none
                  | _, _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => do
          if u = vStar ∧ s = sStar ∧ slot = .dh then
            modify fun st => { st with aborted := true }
          pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput cleanPQXDH
        (fun env id π => cleanESS env id π ∧ π.type = reqMode) b' st)

/-- Case C (`cleanESS ∧ full`) `UAKE.GenODH` reduction. -/
def fgOdhRed_ESS_full [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenODHAdversary o :=
  fgOdhRedESSCore o prm dhNorm .full A β

/-- Case D (`cleanESS ∧ reduced`) `UAKE.GenODH` reduction. -/
def fgOdhRed_ESS_red [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenODHAdversary o :=
  fgOdhRedESSCore o prm dhNorm .reduced A β

/-- Case D (`cleanESS ∧ reduced`) `GenINDCCA` reduction. -/
def fgCcaRed_ESS_red [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o :=
  fgCcaRedSSCore o prm dhNorm cleanPQXDH
    (fun env id π => cleanESS env id π ∧ π.type = .reduced) A β

/-- Case D (`cleanESS ∧ reduced`) `GenPRF` reduction. -/
def fgPrfRed_ESS_red [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o :=
  fgPrfRedSSCore o prm dhNorm cleanPQXDH
    (fun env id π => cleanESS env id π ∧ π.type = .reduced) A β

/-- Case E (`cleanEE ∧ cleanpeerE ∧ full`) `GenSlotODH .dh4 false` reduction: embeds `b` as
the ephemeral one-time DH key `opk` of responder creation `r*`, invokes `fgSlotChalQ (.dh4
...)` on initiator step `i*` when the bundle is full and `B.one = some bpub`, and delegates
responder `r*`'s derivation to `fgSlotDeriveQ`. -/
def fgOdhRed_EE_peer [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    GenSlotODHAdversary o .dh4 false where
  run bpub := do
    if h0 : n_p = 0 ∨ β.initSends = 0 ∨ β.respCreates = 0 then
      pure false
    else
      have : NeZero β.initSends := ⟨fun h => h0 (Or.inr (Or.inl h))⟩
      have : NeZero β.respCreates := ⟨fun h => h0 (Or.inr (Or.inr h))⟩
      let rStar ← ($ᵗ Fin β.respCreates : ProbComp (Fin β.respCreates))
      let iStar ← ($ᵗ Fin β.initSends : ProbComp (Fin β.initSends))
      let dummyEC ← (o.ecKeys : ProbComp (EC t))
      let (lts, sss) ← (fgSetup o n_p n_ss : ProbComp _)
      let hooks : FGSimHooks t DHNorm n_p n_ss Bool (OracleComp (SlotSpec t .dh4)) := {
        openResp := fun lts' sss' u _ ssidKEM htype => do
          let st ← get
          if htype = .full ∧ st.respCount = rStar.val then do
            let pq ← liftM (o.pqKeys : ProbComp (PQ t))
            match ← liftM (o.sign (lts' u).2 (o.encodePQ pq.1) : ProbComp _) with
            | .ok σ => pure (some (⟨some (bpub, dummyEC.2), pq, σ⟩, true))
            | .error _ => pure none
          else do
            match ← liftM (fgOpenDraw o (lts' u) (sss' u ssidKEM) htype : ProbComp _) with
            | none => pure none
            | some s => pure (some (s, false))
        aliceRun := fun lts' _ u sessIdx msg => do
          let B := msg.bundle
          let st ← get
          let isTarget :=
            decide (st.initCount = iStar.val) && !st.aborted &&
            decide (B.one = some bpub) &&
            fgAlicePublicOk o prm u msg.peer (lts' u) (lts' msg.peer).1 B
          if isTarget then
            match o.agree (lts' u).2 B.signed with
            | .error _ => pure none
            | .ok d₁ =>
                match ← liftM (fgSlotChalQ (.dh4 B.kyber d₁ B.identity B.signed)) with
                | none => pure none
                | some r =>
                    match fgAliceTry { o with derive := fun _ _ _ _ _ => .ok r.keys } prm u
                        msg.peer (lts' u) (lts' msg.peer).1 B
                        (.ok (r.apub, dummyEC.2)) (.ok (r.ss, r.ct)) with
                    | .ok av =>
                        modify fun s => { s with
                          chalUsed := true
                          chalSessId := some (u, sessIdx)
                          chalKeys := some r.keys }
                        pure (some av)
                    | .error _ => pure none
          else do
            let (key, enc) ← liftM (o.aliceDraw B.kyber : ProbComp _)
            match fgAliceTry o prm u msg.peer (lts' u) (lts' msg.peer).1 B key enc with
            | .ok av => pure (some av)
            | .error _ => pure none
        bobRun := fun lts' sss' π ssidDH htype s isTarget msg => do
          match fgBobPrefix o prm π.oid msg.sender (lts' msg.sender).1
              (lts' π.oid) (sss' π.oid ssidDH).spk s msg.wire with
          | .ok (some p) =>
              if isTarget then
                if o.canonical p.base then
                  match o.agree p.signed.2 p.remote, o.agree p.identity.2 p.base,
                      o.agree p.signed.2 p.base, o.decaps p.kyber.2 p.ct with
                  | .ok d₁, .ok d₂, .ok d₃, .ok ss =>
                      match ← liftM (fgSlotDeriveQ (s := .dh4)
                          ⟨.lit d₁, .lit d₂, .lit d₃, some (.agreeB p.base), ss⟩) with
                      | .ok keys => pure (some ⟨p, keys⟩)
                      | .refused =>
                          let st ← get
                          let candSid := fgCandidateRespSid dhNorm π.oid msg.sender htype s p
                          if st.chalSid = some candSid then
                            pure (st.chalKeys.map fun k => ⟨p, k⟩)
                          else do
                            modify fun st' => { st' with nonPartnerRefused := true }
                            pure none
                      | .err => pure none
                  | _, _, _, _ => pure none
                else pure none
              else
                match bobCore o p with
                | .ok (keys, _) => pure (some ⟨p, keys⟩)
                | .error _ => pure none
          | _ => pure none
        onCorrLT := fun lts' u => pure (lts' u).2
        onCorrSS := fun sss' u s slot => pure ((sss' u s).priv slot)
      }
      let (b', st) ← runFGSim liftProbToSpec prm dhNorm hooks lts sss false A
      pure (fgDistOutput cleanPQXDH
        (fun env id π => cleanpeerE env id π ∧ π.type = .full) b' st)

/-- Case E (`cleanEE ∧ cleanpeerE ∧ full`) `GenINDCCA` reduction. -/
def fgCcaRed_EE_peer [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o :=
  fgCcaRedEECore o prm dhNorm cleanPQXDH
    (fun env id π => cleanpeerE env id π ∧ π.type = .full) A β

/-- Case E (`cleanEE ∧ cleanpeerE ∧ full`) `GenPRF` reduction. -/
def fgPrfRed_EE_peer [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o :=
  fgPrfRedEECore o prm dhNorm cleanPQXDH
    (fun env id π => cleanpeerE env id π ∧ π.type = .full) A β

/-- Case F (`cleanEE ∧ cleansigE ∧ full`) `GenINDCCA` reduction. -/
def fgCcaRed_EE_sig [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenCCAAdversary o :=
  fgCcaRedEECore o prm dhNorm cleanPQXDH
    (fun env _ π => cleansigE env π ∧ π.type = .full) A β

/-- Case F (`cleanEE ∧ cleansigE ∧ full`) `GenPRF` reduction. -/
def fgPrfRed_EE_sig [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) :
    UAKE.GenPRFAdversary o :=
  fgPrfRedEECore o prm dhNorm cleanPQXDH
    (fun env _ π => cleansigE env π ∧ π.type = .full) A β

/-! ### Query bounds for all 19 oracle-querying reductions (proofs deferred) -/

/-- Query bound for `fgCcaRed52_ESS`: at most `β.respDelivers` decapsulation queries and
at most `1` challenge query. -/
theorem fgCcaRed52_ESS_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((fgCcaRed52_ESS o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgCcaRed52_ESS o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgPrfRed52_ESS`: at most `1 + β.respDelivers` derivation queries. -/
theorem fgPrfRed52_ESS_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgPrfRed52_ESS o prm dhNorm A β).run.IsQueryBoundP
        (· matches Sum.inr _) (1 + β.respDelivers) := by
  sorry

/-- Query bound for `fgCcaRed52_EE`: at most `β.respDelivers` decapsulation queries and
at most `1` challenge query. -/
theorem fgCcaRed52_EE_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((fgCcaRed52_EE o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgCcaRed52_EE o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgPrfRed52_EE`: at most `1 + β.respDelivers` derivation queries. -/
theorem fgPrfRed52_EE_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgPrfRed52_EE o prm dhNorm A β).run.IsQueryBoundP
        (· matches Sum.inr _) (1 + β.respDelivers) := by
  sorry

/-- Query bound for `fgSigRed_LTSS`: at most `1 + 2 * n_ss + β.respCreates` signing queries
and at most `β.initSends + β.respDelivers` agreement queries. -/
theorem fgSigRed_LTSS_within [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((fgSigRed_LTSS o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + 2 * n_ss + β.respCreates) ∧
    ((fgSigRed_LTSS o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.initSends + β.respDelivers) := by
  sorry

/-- Query bound for `fgOdh2Red_LTSS`: at most `β.initSends + β.respDelivers` derivation
queries, at most `1` challenge query, and at most `2 * n_ss + β.respCreates` signing
queries. -/
theorem fgOdh2Red_LTSS_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β)
    (apub bpub : t.Pub) :
    ((fgOdh2Red_LTSS o prm dhNorm A β).run apub bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.initSends + β.respDelivers) ∧
    ((fgOdh2Red_LTSS o prm dhNorm A β).run apub bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inl _))) 1 ∧
    ((fgOdh2Red_LTSS o prm dhNorm A β).run apub bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inr _))) (2 * n_ss + β.respCreates) := by
  sorry

/-- Query bound for `fgOdhRed_ELT`: at most `β.initSends + β.respDelivers` derivation
queries, at most `1` challenge query, and at most `2 * n_ss + β.respCreates` signing
queries. -/
theorem fgOdhRed_ELT_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((fgOdhRed_ELT o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.initSends + β.respDelivers) ∧
    ((fgOdhRed_ELT o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inl _))) 1 ∧
    ((fgOdhRed_ELT o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inr _))) (2 * n_ss + β.respCreates) := by
  sorry

/-- Query bound for `fgSigRed_ESS_full`. -/
theorem fgSigRed_ESS_full_within [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((fgSigRed_ESS_full o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + 2 * n_ss + β.respCreates) ∧
    ((fgSigRed_ESS_full o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.initSends + β.respDelivers) := by
  sorry

/-- Query bound for `fgOdhRed_ESS_full`. -/
theorem fgOdhRed_ESS_full_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((fgOdhRed_ESS_full o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgOdhRed_ESS_full o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgSigRed_ESS_red`. -/
theorem fgSigRed_ESS_red_within [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((fgSigRed_ESS_red o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + 2 * n_ss + β.respCreates) ∧
    ((fgSigRed_ESS_red o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.initSends + β.respDelivers) := by
  sorry

/-- Query bound for `fgOdhRed_ESS_red`. -/
theorem fgOdhRed_ESS_red_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((fgOdhRed_ESS_red o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgOdhRed_ESS_red o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgCcaRed_ESS_red`. -/
theorem fgCcaRed_ESS_red_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((fgCcaRed_ESS_red o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgCcaRed_ESS_red o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgPrfRed_ESS_red`. -/
theorem fgPrfRed_ESS_red_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgPrfRed_ESS_red o prm dhNorm A β).run.IsQueryBoundP
        (· matches Sum.inr _) (1 + β.respDelivers) := by
  sorry

/-- Query bound for `fgOdhRed_EE_peer`. -/
theorem fgOdhRed_EE_peer_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((fgOdhRed_EE_peer o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgOdhRed_EE_peer o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inl _))) 1 ∧
    ((fgOdhRed_EE_peer o prm dhNorm A β).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr (Sum.inr _))) 0 := by
  sorry

/-- Query bound for `fgCcaRed_EE_peer`. -/
theorem fgCcaRed_EE_peer_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((fgCcaRed_EE_peer o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgCcaRed_EE_peer o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgPrfRed_EE_peer`. -/
theorem fgPrfRed_EE_peer_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgPrfRed_EE_peer o prm dhNorm A β).run.IsQueryBoundP
        (· matches Sum.inr _) (1 + β.respDelivers) := by
  sorry

/-- Query bound for `fgSigRed_EE_sig`. -/
theorem fgSigRed_EE_sig_within [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    {DHNorm : Type} {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((fgSigRed_EE_sig o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + 2 * n_ss + β.respCreates) ∧
    ((fgSigRed_EE_sig o prm dhNorm A β).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.initSends + β.respDelivers) := by
  sorry

/-- Query bound for `fgCcaRed_EE_sig`. -/
theorem fgCcaRed_EE_sig_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((fgCcaRed_EE_sig o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.respDelivers ∧
    ((fgCcaRed_EE_sig o prm dhNorm A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) 1 := by
  sorry

/-- Query bound for `fgPrfRed_EE_sig`. -/
theorem fgPrfRed_EE_sig_within [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    {n_p n_ss : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (A : FGAdversary t n_p n_ss) (β : AKE.FG.Budget) (hβ : A.Within β) :
    (fgPrfRed_EE_sig o prm dhNorm A β).run.IsQueryBoundP
        (· matches Sum.inr _) (1 + β.respDelivers) := by
  sorry

end

end Protocols.Models.PQXDHGen.FG

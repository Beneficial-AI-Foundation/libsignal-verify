/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Construction
import Protocols.ToVCVio.CryptoFoundations.AKE.FG.Defs

/-!
# PQXDH instantiation of the Fiedler–Günther key-indistinguishability game

This file instantiates `AKE.FG.Scheme` directly from `PQXDHGen.aliceStep` and
`PQXDHGen.bobStep` without any synthetic confirmation wrapper:

* The tested and revealed session key is the full 96-byte handshake triple
  `TripleKey t := t.Key × t.Key × t.Key` (`(root, chain, pqr)`), omitting the constant
  zero chain index.
* Alice accepts immediately upon sending her initial `Wire` message; Bob accepts on
  delivery without sending any confirmation message. Both steps expose `ExecStatus`
  (`.accepted` vs `.rejected`) to the adversary.
* Parties are indexed by `Fin n_p` and each party holds `Fin n_ss` semi-static key batches
  `(spk, σ_spk, pqspk, σ_pqspk)`. Every party reuses a single Curve25519 long-term key pair
  for both X25519 agreement and XEdDSA signing.
* Contributive and session identifiers (`Cid`, `Sid`) compare Diffie–Hellman public keys
  through a normalisation map `dhNorm : t.Pub → DHNorm` (the identity on a prime-order
  group, and agreement-equivalence normalisation on Curve25519) while keeping raw KEM
  public keys and ciphertexts.
* Coupled modes (`full` vs `reduced`) are enforced by the experiment guard
  `w.oneId.isSome = s.opk.isSome` on responder delivery (an experiment restriction rather
  than a Rust check), preventing a `full` responder from accepting a three-DH delivery under
  a `full` session identifier.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.FG

noncomputable section

variable {t : Types}

/-- The full 96-byte handshake key triple `(root, chain, pqr)`, omitting the constant zero
chain index. -/
abbrev TripleKey (t : Types) := t.Key × t.Key × t.Key

/-- Project `Keys t` to its 96-byte key triple `(root, chain, pqr)`. -/
def tripleOf (k : Keys t) : TripleKey t := (k.root, k.chain, k.pqr)

/-- Public parameters of the multi-party PQXDH model experiment for `n_p` users. -/
structure FGModelParams (t : Types) (n_p : ℕ) where
  /-- Address of each user. -/
  addr : Fin n_p → t.Addr
  /-- Message version written by initiators. -/
  version : t.Ver
  /-- Remaining wire fields written by initiators. -/
  tail : t.Tail
  /-- Prekey ID assignment for Curve25519 public keys. -/
  idEC : t.Pub → t.Id
  /-- Prekey ID assignment for Kyber public keys. -/
  idPQ : t.PK → t.Id

/-- One semi-static key batch `(spk, σ_spk, pqspk, σ_pqspk)` belonging to a user epoch. -/
structure SSBatch (t : Types) where
  spk : EC t
  spkSig : Ans t t.Sig
  pqspk : PQ t
  pqspkSig : Ans t t.Sig

/-- Public half of a semi-static key batch, given to the adversary at setup. -/
structure SSBatchPub (t : Types) where
  spkPub : t.Pub
  spkSig : Ans t t.Sig
  pqspkPub : t.PK
  pqspkSig : Ans t t.Sig

/-- Extract the public half of a semi-static batch. -/
def SSBatch.pub (b : SSBatch t) : SSBatchPub t :=
  ⟨b.spk.1, b.spkSig, b.pqspk.1, b.pqspkSig⟩

/-- Secret material returned by `CorruptSSKey(u, s, slot)`. -/
inductive SSKeyPriv (t : Types)
  | dh (sk : t.Priv)
  | kem (sk : t.SK)

/-- Extract the requested semi-static private key slot from a batch. -/
def SSBatch.priv (b : SSBatch t) : AKE.FG.SSKeySlot → SSKeyPriv t
  | .dh => .dh b.spk.2
  | .kem => .kem b.pqspk.2

/-- Contributive identifier `cid` (normalised DH keys, raw KEM keys). -/
structure Cid (t : Types) (DHNorm : Type) (n_p : ℕ) where
  responder : Fin n_p
  ltpkB : DHNorm
  sspkDH : DHNorm
  sspkKEM : Option t.PK
  epkB : Option (DHNorm × t.PK)

instance {DHNorm : Type} {n_p : ℕ} [DecidableEq t.PK] [DecidableEq DHNorm] :
    DecidableEq (Cid t DHNorm n_p) := fun a b => by
  cases a; cases b
  simp only [Cid.mk.injEq]
  infer_instance

/-- Session identifier `sid` (normalised DH keys, raw KEM public key and ciphertext). -/
structure Sid (t : Types) (DHNorm : Type) (n_p : ℕ) where
  initiator : Fin n_p
  responder : Fin n_p
  ltpkA : DHNorm
  ltpkB : DHNorm
  sspkDH : DHNorm
  sspkKEM : Option t.PK
  epkB : Option (DHNorm × t.PK)
  epkA : DHNorm
  ct : t.CT

instance {DHNorm : Type} {n_p : ℕ} [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq DHNorm] :
    DecidableEq (Sid t DHNorm n_p) := fun a b => by
  cases a; cases b
  simp only [Sid.mk.injEq]
  infer_instance

/-- Initiator `Send` input: intended responder `peer` and received `Bundle`. -/
structure InitMsg (t : Types) (n_p : ℕ) where
  peer : Fin n_p
  bundle : Bundle t

/-- Responder `deliver` input: claimed initiator `sender` and received `Wire`. -/
structure RespMsg (t : Types) (n_p : ℕ) where
  sender : Fin n_p
  wire : Wire t

/-- Protocol-internal state attached to a session record. -/
inductive FGProtoSt (t : Types) (n_ss : ℕ) (η : Type)
  | empty
  | respAwaiting (ssidDH ssidKEM : Fin n_ss) (htype : AKE.FG.HandshakeType)
      (bobSess : UAKE.BobSession t) (handle : η)
  | respDone

/-- Specialised FG session record for PQXDH. Stores raw semi-static and ephemeral public keys
in `sspks` and `epkB`, while `cid` and `sid` carry `dhNorm`-normalised DH keys. -/
abbrev FGSession (t : Types) (DHNorm : Type) (n_p n_ss : ℕ) (η : Type) :=
  AKE.FG.Session (Fin n_p) (TripleKey t) (Sid t DHNorm n_p) (Cid t DHNorm n_p)
    (t.Pub × Option t.PK) (t.Pub × t.PK) (FGProtoSt t n_ss η)

/-- Specialised FG environment for PQXDH. -/
abbrev FGEnv (t : Types) (DHNorm : Type) (n_p n_ss : ℕ) (η : Type) :=
  AKE.FG.Env (Fin n_p) (Fin n_ss) (TripleKey t) (Sid t DHNorm n_p) (Cid t DHNorm n_p)
    (t.Pub × Option t.PK) (t.Pub × t.PK) (FGProtoSt t n_ss η) t.Pub (SSBatchPub t)

/-- Public-interface adversary type for PQXDH key indistinguishability, independent of the
execution monad `m`, hooks `η`, primitives `o`, or normalisation `dhNorm`. -/
abbrev FGAdversary (t : Types) (n_p n_ss : ℕ) :=
  AKE.FG.Adversary (Fin n_p) (Fin n_ss) (InitMsg t n_p) (RespMsg t n_p)
    (Bundle t) (Wire t) t.Pub t.Priv (SSBatchPub t) (SSKeyPriv t) (TripleKey t)

/-- Monad-generic hooks separating the abstract model, threaded intermediate models,
reductions, and extracted code. `openResp` receives the owning party `Fin n_p`. -/
structure FGHooks (t : Types) (n_p n_ss : ℕ) (η : Type) (m : Type → Type) where
  setup : m ((Fin n_p → EC t) × (Fin n_p → Fin n_ss → SSBatch t))
  openResp : Fin n_p → EC t → SSBatch t → SSBatch t → AKE.FG.HandshakeType →
    m (Option (UAKE.BobSession t × η))
  bobRun : Fin n_p → Fin n_p → t.Pub → EC t → EC t → UAKE.BobSession t → η → Wire t →
    m (Option (BView t))
  aliceRun : Fin n_p → Fin n_p → EC t → t.Pub → Bundle t →
    m (Option (AView t))

/-- Draw a dependent table `Fin n → α` from per-index computations. -/
def drawFin {α : Type} : (n : ℕ) → (Fin n → ProbComp α) → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
      let x ← f 0
      let rest ← drawFin n (fun i => f i.succ)
      pure (Fin.cons x rest)

open Classical in
/-- Responder stores for one FG session of owner `resp` with identity `ik`, signed prekey
`spk`, and session keys `s`. -/
def fgStoresOf (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (ik spk : EC t) (s : UAKE.BobSession t) : Stores t where
  identity := .ok ik
  signed i := if i = prm.idEC spk.1 then .ok spk else .error o.unknownSigned
  kyber i := if i = prm.idPQ s.pq.1 then .ok s.pq else .error o.unknownKyber
  one i := match s.opk with
    | some k => if i = prm.idEC k.1 then .ok k else .error o.unknownOne
    | none => .error o.unknownOne

/-- Bundle published by a responder session. -/
def fgBundleOf {n_p : ℕ} (prm : FGModelParams t n_p) (ikPub spkPub : t.Pub)
    (σspk : t.Sig) (s : UAKE.BobSession t) : Bundle t :=
  ⟨ikPub, spkPub, prm.idEC spkPub, σspk, s.pq.1, prm.idPQ s.pq.1, s.pqSig,
    s.opk.map Prod.fst, s.opk.map fun k => prm.idEC k.1⟩

/-- Initial wire message sent by an initiator on bundle `B` and view `av`. -/
def fgWireOf {n_p : ℕ} (prm : FGModelParams t n_p) (B : Bundle t) (av : AView t) : Wire t :=
  ⟨prm.version, B.oneId, B.signedId, some (B.kyberId, av.ct), av.params.base.1,
    av.params.identity.1, prm.tail⟩

/-- Generate one semi-static batch signed by `ik`. -/
def fgDrawSSBatch (o : Ops t) (ik : EC t) : ProbComp (SSBatch t) := do
  let spk ← o.ecKeys
  let σspk ← o.sign ik.2 (o.encodeEC spk.1)
  let pqspk ← o.pqKeys
  let σpq ← o.sign ik.2 (o.encodePQ pqspk.1)
  pure ⟨spk, σspk, pqspk, σpq⟩

/-- Generate long-term identity key pairs and semi-static batches for all `n_p` users and
`n_ss` epochs. -/
def fgSetup (o : Ops t) (n_p n_ss : ℕ) :
    ProbComp ((Fin n_p → EC t) × (Fin n_p → Fin n_ss → SSBatch t)) := do
  let lts ← drawFin n_p (fun _ => o.ecKeys)
  let sss ← drawFin n_p (fun u => drawFin n_ss (fun _ => fgDrawSSBatch o (lts u)))
  pure (lts, sss)

/-- Draw responder session keys for `htype` using `kemBatch` in reduced mode or fresh
ephemeral EC and KEM keys in full mode. -/
def fgOpenDraw (o : Ops t) (ik : EC t) (kemBatch : SSBatch t)
    (htype : AKE.FG.HandshakeType) : ProbComp (Option (UAKE.BobSession t)) :=
  match htype with
  | .full => do
      let opk ← o.ecKeys
      let pq ← o.pqKeys
      match ← o.sign ik.2 (o.encodePQ pq.1) with
      | .ok σ => pure (some ⟨some opk, pq, σ⟩)
      | .error _ => pure none
  | .reduced =>
      match kemBatch.pqspkSig with
      | .ok σ => pure (some ⟨none, kemBatch.pqspk, σ⟩)
      | .error _ => pure none

/-- Initiator key-agreement step in the FG model (no AEAD wrapper). -/
def fgAliceTry [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (u v : Fin n_p) (ikU : EC t) (ltpkV : t.Pub) (B : Bundle t)
    (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) : Ans t (AView t) :=
  (aliceStep o (prm.addr u) (prm.addr v) (.ok (decide (B.identity = ltpkV)))
    (.ok ikU) (.ok none) B key enc).1

/-- Responder key-agreement step in the FG model (no AEAD wrapper, pinned sender identity). -/
def fgBobTry [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (resp sender : Fin n_p) (ltpkSender : t.Pub) (ikResp spkResp : EC t)
    (s : UAKE.BobSession t) (w : Wire t) : Ans t (Option (BView t)) :=
  (bobStep o (prm.addr sender) (prm.addr resp) (.ok (decide (w.identity = ltpkSender)))
    (fgStoresOf o prm ikResp spkResp s) w o.fresh).1

/-- Real model hooks built directly from `aliceStep`, `bobStep`, and `o`. -/
def fgRealHooks [DecidableEq t.Pub] (o : Ops t) {n_p : ℕ} (prm : FGModelParams t n_p)
    (n_ss : ℕ) : FGHooks t n_p n_ss Unit ProbComp where
  setup := fgSetup o n_p n_ss
  openResp _ ik _ kemBatch htype :=
    (fun s? => s?.map fun s => (s, ())) <$> fgOpenDraw o ik kemBatch htype
  bobRun resp sender ltpkSender ikResp spkResp s _ w :=
    pure (match fgBobTry o prm resp sender ltpkSender ikResp spkResp s w with
      | .ok (some bv) => some bv
      | _ => none)
  aliceRun u v ikU ltpkV B := do
    let (key, enc) ← o.aliceDraw B.kyber
    pure (match fgAliceTry o prm u v ikU ltpkV B key enc with
      | .ok av => some av
      | .error _ => none)

/-- Construct the `AKE.FG.Scheme` for any record of hooks `H` over any monad `m`.
Enforces the coupled-mode wire guard `w.oneId.isSome = s.opk.isSome` on responder delivery
and `s.opk.isSome = (htype == .full)` on responder creation. -/
def fgSim {m : Type → Type} [Monad m] {DHNorm η : Type} {n_p n_ss : ℕ}
    (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (H : FGHooks t n_p n_ss η m) :
    AKE.FG.Scheme m (Fin n_p) (Fin n_ss) (InitMsg t n_p) (RespMsg t n_p)
      (Bundle t) (Wire t) (EC t) (SSBatch t) t.Pub t.Priv (SSBatchPub t) (SSKeyPriv t)
      (TripleKey t) (Sid t DHNorm n_p) (Cid t DHNorm n_p)
      (t.Pub × Option t.PK) (t.Pub × t.PK) (FGProtoSt t n_ss η) where
  setup := H.setup
  runCreate lts sss u ssidDH ssidKEM htype := do
    let spkBatch := sss u ssidDH
    let kemBatch := sss u ssidKEM
    let rej : FGSession t DHNorm n_p n_ss η × AKE.FG.OutMsg (Bundle t) (Wire t) :=
      (⟨u, none, .responder, .rejected, htype, none, none, none, none, none,
        false, false, .respDone⟩, .none)
    match spkBatch.spkSig with
    | .error _ => pure rej
    | .ok σspk => do
        match ← H.openResp u (lts u) spkBatch kemBatch htype with
        | none => pure rej
        | some (s, h) =>
            if s.opk.isSome != (htype == .full) then
              pure rej
            else
              let B := fgBundleOf prm (lts u).1 spkBatch.spk.1 σspk s
              let sspkKem := match htype with | .full => none | .reduced => some s.pq.1
              let epkNorm := match htype, s.opk with
                | .full, some opk => some (dhNorm opk.1, s.pq.1)
                | _, _ => none
              let epkRaw := match htype, s.opk with
                | .full, some opk => some (opk.1, s.pq.1)
                | _, _ => none
              let cid : Cid t DHNorm n_p :=
                ⟨u, dhNorm (lts u).1, dhNorm spkBatch.spk.1, sspkKem, epkNorm⟩
              let sess : FGSession t DHNorm n_p n_ss η :=
                ⟨u, none, .responder, .running, htype, none, some cid,
                  some (spkBatch.spk.1, sspkKem), epkRaw, none, false, false,
                  .respAwaiting ssidDH ssidKEM htype s h⟩
              pure (sess, .bundle B)
  runInit lts _ u msg := do
    let v := msg.peer
    let B := msg.bundle
    let htype : AKE.FG.HandshakeType := if B.one.isSome then .full else .reduced
    let rej : FGSession t DHNorm n_p n_ss η × AKE.FG.OutMsg (Bundle t) (Wire t) :=
      (⟨u, some v, .initiator, .rejected, htype, none, none, none, none, none,
        false, false, .empty⟩, .none)
    match ← H.aliceRun u v (lts u) (lts v).1 B with
    | none => pure rej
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
        let sess : FGSession t DHNorm n_p n_ss η :=
          ⟨u, some v, .initiator, .accepted, htype, some sid, some cid,
            some (B.signed, sspkKem), epkRaw, some (tripleOf av.keys), false, false, .empty⟩
        pure (sess, .wire w)
  runDeliver lts sss π msg := do
    let sender := msg.sender
    let w := msg.wire
    let rej : FGSession t DHNorm n_p n_ss η × AKE.FG.OutMsg (Bundle t) (Wire t) :=
      ({ π with stexec := .rejected, sid := none, key := none, proto := .respDone }, .none)
    match π.proto with
    | .respAwaiting ssidDH _ htype s h =>
        if w.oneId.isSome != s.opk.isSome then
          pure rej
        else
          let spkBatch := sss π.oid ssidDH
          match ← H.bobRun π.oid sender (lts sender).1 (lts π.oid) spkBatch.spk s h w with
          | none => pure rej
          | some bv =>
              let sspkKem := match htype with | .full => none | .reduced => some s.pq.1
              let epkNorm := match htype, s.opk with
                | .full, some opk => some (dhNorm opk.1, s.pq.1)
                | _, _ => none
              let sid : Sid t DHNorm n_p :=
                ⟨sender, π.oid, dhNorm bv.params.remote, dhNorm bv.params.identity.1,
                  dhNorm bv.params.signed.1, sspkKem, epkNorm, dhNorm bv.params.base,
                  bv.params.ct⟩
              let sess : FGSession t DHNorm n_p n_ss η :=
                { π with
                  pid := some sender
                  stexec := .accepted
                  sid := some sid
                  key := some (tripleOf bv.keys)
                  proto := .respDone }
              pure (sess, .none)
    | _ => pure rej
  extractLTPK lt := lt.1
  extractLTPriv lt := lt.2
  extractSSPub ss := ss.pub
  extractSSPriv ss slot := ss.priv slot

/-- The abstract PQXDH model scheme for the Fiedler–Günther key-indistinguishability game. -/
def fgModelScheme [DecidableEq t.Pub] {DHNorm : Type} {n_p : ℕ}
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm) (n_ss : ℕ) :=
  fgSim prm dhNorm (fgRealHooks o prm n_ss)

end

end Protocols.Models.PQXDHGen.FG

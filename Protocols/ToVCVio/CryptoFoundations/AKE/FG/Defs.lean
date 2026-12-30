/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.ProbCompLift
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.SimSemantics.SimulateQ
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Runtime

/-!
# Generic Fiedler–Günther key-indistinguishability experiment

This file defines the generic multi-party key-indistinguishability (`KI`) game following
Fiedler and Günther (*Security Analysis of Signal's PQXDH Handshake*, PKC 2025, Def. 4.1
and Fig. 8), without the `RevealRand` oracle:

* Parties are indexed by an arbitrary user type `U` and semi-static epochs `SSId`.
* `Send` executes initiator runs, responder creations, and responder deliveries, returning
  `(OutMsg, ExecStatus)` so protocol aborts (`.rejected`) are directly observable alongside
  `.running` and `.accepted`.
* Session identifiers `(u, i) : U × ℕ` are unique map keys with explicit immutability
  guards: `.create`/`.init` execute only on an absent `(u, i)`; `.deliver` executes only on
  an existing `.responder` session with status `.running`; `sid` and `key` are populated
  only on `.accepted`; and `pcorr` is snapshotted once on transition to `.accepted`.
* Oracles provided are `Send`, `CorruptLTKey`, `CorruptSSKey`, `RevealSessKey`, and
  single-shot `Test` (parameterised by `TestScope`). `RevealRand` is omitted: compromise
  of ephemeral session randomness is outside this game.
* `Scheme` separates stored long-term/semi-static key records (`LT`, `SS`) from selective
  corruption outputs (`LTPriv`, `SSPriv`).
* `Clean U E S := E → U × ℕ → S → Prop` passes the full environment, session identifier,
  and session record to protocol-specific clean predicates.
* `Adversary` depends only on the public oracle interface types (not on the monad `m` or
  internal protocol state), so the same adversary runs directly on model, threaded, and
  extracted-code schemes.
* `Exp` evaluates `sound` and `fresh` on the final environment: a soundness violation wins
  immediately (`true`), an unfresh test scores against the forced guess `false` (`!btest`),
  and a fresh test scores `decide (b' = btest)`.
-/

open OracleSpec OracleComp ENNReal

namespace AKE.FG

noncomputable section

/-- Session role. -/
inductive Role
  | initiator
  | responder
  deriving DecidableEq

/-- Execution status returned to the adversary on every `Send` call, exposing `.rejected`
distinctly from `.running` and `.accepted`. -/
inductive ExecStatus
  | running
  | accepted
  | rejected
  deriving DecidableEq

/-- Handshake mode for coupled prekey selection. -/
inductive HandshakeType
  | full
  | reduced
  deriving DecidableEq

/-- Semi-static key slot within a user's semi-static key batch. -/
inductive SSKeySlot
  | dh
  | kem
  deriving DecidableEq

/-- Which session roles `Test` accepts. -/
inductive TestScope
  | initiatorOnly
  | bothRoles
  deriving DecidableEq

/-- Session record stored by the key-indistinguishability game. -/
structure Session (U K Sid Cid SSPK EpkB ProtoSt : Type) where
  /-- Owner party identifier. -/
  oid : U
  /-- Intended or authenticated peer identifier, once known. -/
  pid : Option U
  /-- Session role. -/
  role : Role
  /-- Current execution status. -/
  stexec : ExecStatus
  /-- Mode of the handshake (`full` or `reduced`). -/
  type : HandshakeType
  /-- Session identifier, populated only when `stexec = .accepted`. -/
  sid : Option Sid
  /-- Contributive identifier. -/
  cid : Option Cid
  /-- Semi-static public keys used by the session. -/
  sspks : Option SSPK
  /-- Responder ephemeral public keys used by the session, if any. -/
  epkB : Option EpkB
  /-- Established session key, populated only when `stexec = .accepted`. -/
  key : Option K
  /-- Whether `RevealSessKey` has been called on this session. -/
  revealed : Bool
  /-- Whether the peer's long-term key was corrupted at the moment of acceptance. -/
  pcorr : Bool
  /-- Protocol-internal session state. -/
  proto : ProtoSt

/-- Query budgets of a key-indistinguishability adversary. -/
structure Budget where
  /-- Number of initiator `Send` queries. -/
  initSends : ℕ
  /-- Number of responder `.create` `Send` queries. -/
  respCreates : ℕ
  /-- Number of responder `.deliver` `Send` queries. -/
  respDelivers : ℕ
  /-- Number of `CorruptLTKey` queries. -/
  corrLT : ℕ
  /-- Number of `CorruptSSKey` queries. -/
  corrSS : ℕ
  /-- Number of `RevealSessKey` queries. -/
  reveals : ℕ
  /-- Number of `Test` queries. -/
  tests : ℕ
  /-- Number of uniform-sampling queries. -/
  unif : ℕ

/-- The zero query budget. -/
def Budget.zero : Budget := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise order on budgets. -/
def Budget.Le (β β' : Budget) : Prop :=
  β.initSends ≤ β'.initSends ∧ β.respCreates ≤ β'.respCreates ∧
    β.respDelivers ≤ β'.respDelivers ∧ β.corrLT ≤ β'.corrLT ∧
    β.corrSS ≤ β'.corrSS ∧ β.reveals ≤ β'.reveals ∧
    β.tests ≤ β'.tests ∧ β.unif ≤ β'.unif

/-- Incoming message to `Send(u, i, msg)`. -/
inductive SendMsg (SSId InitIn RespIn : Type)
  | create (ssidDH ssidKEM : SSId) (htype : HandshakeType)
  | init (m : InitIn)
  | deliver (m : RespIn)

/-- Outgoing protocol message returned by `Send` alongside `ExecStatus`. -/
inductive OutMsg (BundleOut WireOut : Type)
  | none
  | bundle (B : BundleOut)
  | wire (w : WireOut)

/-- Adversary oracle operations (no `RevealRand`). -/
inductive Op (U SSId InitIn RespIn : Type) where
  | send (u : U) (sessIdx : ℕ) (m : SendMsg SSId InitIn RespIn)
  | corruptLT (u : U)
  | corruptSS (u : U) (s : SSId) (slot : SSKeySlot)
  | revealSessKey (u : U) (sessIdx : ℕ)
  | test (u : U) (sessIdx : ℕ)

/-- Oracle specification for the key-indistinguishability game. -/
def oracleSpec (U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K : Type) :
    OracleSpec (Op U SSId InitIn RespIn)
  | .send _ _ _ => OutMsg BundleOut WireOut × ExecStatus
  | .corruptLT _ => LTPriv
  | .corruptSS _ _ _ => SSPriv
  | .revealSessKey _ _ => Option K
  | .test _ _ => Option K

/-- Generic protocol scheme for the key-indistinguishability game, over an arbitrary monad `m`,
with separate stored long-term/semi-static key records (`LT`, `SS`) and selective corruption
outputs (`LTPriv`, `SSPriv`). -/
structure Scheme (m : Type → Type)
    (U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type) where
  setup : m ((U → LT) × (U → SSId → SS))
  runCreate : (U → LT) → (U → SSId → SS) → U → SSId → SSId → HandshakeType →
    m (Session U K Sid Cid SSPK EpkB ProtoSt × OutMsg BundleOut WireOut)
  runInit : (U → LT) → (U → SSId → SS) → U → InitIn →
    m (Session U K Sid Cid SSPK EpkB ProtoSt × OutMsg BundleOut WireOut)
  runDeliver : (U → LT) → (U → SSId → SS) → Session U K Sid Cid SSPK EpkB ProtoSt → RespIn →
    m (Session U K Sid Cid SSPK EpkB ProtoSt × OutMsg BundleOut WireOut)
  extractLTPK : LT → LTPK
  extractLTPriv : LT → LTPriv
  extractSSPub : SS → SSPKPub
  extractSSPriv : SS → SSKeySlot → SSPriv

/-- Global environment maintained by the key-indistinguishability experiment. -/
structure Env (U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type) where
  ltpk : U → LTPK
  sspk : U → SSId → SSPKPub
  corrLT : U → Bool
  corrSS : U → SSId → SSKeySlot → Bool
  sessions : List ((U × ℕ) × Session U K Sid Cid SSPK EpkB ProtoSt)
  testSess : Option (U × ℕ)

/-- Clean-predicate type taking the environment, session identifier, and session record. -/
abbrev Clean (U E S : Type) := E → U × ℕ → S → Prop

/-- Insert or replace a session entry in `sessions`, maintaining unique `(u, i)` keys. -/
def upsertSession {U S : Type} [DecidableEq U]
    (xs : List ((U × ℕ) × S)) (k : U × ℕ) (v : S) : List ((U × ℕ) × S) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' = k then (k, v) :: rest else (k', v') :: upsertSession rest k v

/-- Soundness predicate `sound()` on the final session map (Fiedler–Günther Fig. 8):
1. Two distinct sessions sharing `sid` agree on `key`, `type`, and `cid`.
2. Two distinct sessions sharing `sid` where the first is an initiator have the second as a
   responder.
3. Three pairwise distinct sessions sharing `sid` must be in `reduced` mode. -/
def sound {U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type}
    [DecidableEq U] [DecidableEq K] [DecidableEq Sid] [DecidableEq Cid]
    (env : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) : Prop :=
  (∀ p₁ ∈ env.sessions, ∀ p₂ ∈ env.sessions, p₁.1 ≠ p₂.1 →
    ∀ s, p₁.2.sid = some s → p₂.2.sid = some s →
      p₁.2.key = p₂.2.key ∧ p₁.2.type = p₂.2.type ∧ p₁.2.cid = p₂.2.cid) ∧
  (∀ p₁ ∈ env.sessions, ∀ p₂ ∈ env.sessions, p₁.1 ≠ p₂.1 →
    ∀ s, p₁.2.sid = some s → p₂.2.sid = some s →
      p₁.2.role = .initiator → p₂.2.role = .responder) ∧
  (∀ p₁ ∈ env.sessions, ∀ p₂ ∈ env.sessions, ∀ p₃ ∈ env.sessions,
    p₁.1 ≠ p₂.1 → p₁.1 ≠ p₃.1 → p₂.1 ≠ p₃.1 →
    ∀ s, p₁.2.sid = some s → p₂.2.sid = some s → p₃.2.sid = some s →
      p₁.2.type = .reduced)

/-- Freshness predicate `fresh(π*)` parameterised by a protocol clean predicate `clean`. -/
def fresh {U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type}
    [DecidableEq U] [DecidableEq Sid]
    (clean : Clean U (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
      (Session U K Sid Cid SSPK EpkB ProtoSt))
    (env : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) : Prop :=
  ∃ id πStar, env.testSess = some id ∧ env.sessions.lookup id = some πStar ∧
    πStar.stexec = .accepted ∧
    πStar.revealed = false ∧
    (∀ p ∈ env.sessions, p.1 ≠ id →
      (∃ s, πStar.sid = some s ∧ p.2.sid = some s) → p.2.revealed = false) ∧
    clean env id πStar

/-- An adversary depends only on the public oracle interface types, independent of the
execution monad `m` or protocol-internal state `ProtoSt`. -/
structure Adversary (U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K : Type)
    where
  run : (U → LTPK) → (U → SSId → SSPKPub) →
    OracleComp
      (unifSpec + oracleSpec U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K) Bool

/-- Query-class predicates on `unifSpec + oracleSpec ...`. -/
abbrev IsInitSendQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.send _ _ (.init _))) = true

abbrev IsRespCreateQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.send _ _ (.create _ _ _))) = true

abbrev IsRespDeliverQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.send _ _ (.deliver _))) = true

abbrev IsCorrLTQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.corruptLT _)) = true

abbrev IsCorrSSQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.corruptSS _ _ _)) = true

abbrev IsRevealQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.revealSessKey _ _)) = true

abbrev IsTestQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inr (.test _ _)) = true

abbrev IsUnifQuery {U SSId InitIn RespIn : Type}
    (i : ℕ ⊕ Op U SSId InitIn RespIn) : Prop :=
  (i matches Sum.inl _) = true

/-- Query-budget satisfaction for a single oracle computation. -/
def WithinComp {U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K α : Type}
    (oa : OracleComp
      (unifSpec + oracleSpec U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K) α)
    (β : Budget) : Prop :=
  oa.IsQueryBoundP IsInitSendQuery β.initSends ∧
  oa.IsQueryBoundP IsRespCreateQuery β.respCreates ∧
  oa.IsQueryBoundP IsRespDeliverQuery β.respDelivers ∧
  oa.IsQueryBoundP IsCorrLTQuery β.corrLT ∧
  oa.IsQueryBoundP IsCorrSSQuery β.corrSS ∧
  oa.IsQueryBoundP IsRevealQuery β.reveals ∧
  oa.IsQueryBoundP IsTestQuery β.tests ∧
  oa.IsQueryBoundP IsUnifQuery β.unif

/-- An adversary satisfies budget `β` when every run on any public-key maps stays within `β`. -/
def Adversary.Within
    {U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K : Type}
    (A : Adversary U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K)
    (β : Budget) : Prop :=
  ∀ ltpk sspk, WithinComp (A.run ltpk sspk) β

/-- Monotonicity of `WithinComp` in the budget. -/
theorem WithinComp.mono
    {U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K α : Type}
    {oa : OracleComp
      (unifSpec + oracleSpec U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K) α}
    {β β' : Budget} (h : WithinComp oa β) (hle : β.Le β') : WithinComp oa β' :=
  ⟨h.1.mono hle.1, h.2.1.mono hle.2.1, h.2.2.1.mono hle.2.2.1, h.2.2.2.1.mono hle.2.2.2.1,
    h.2.2.2.2.1.mono hle.2.2.2.2.1, h.2.2.2.2.2.1.mono hle.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1.mono hle.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.mono hle.2.2.2.2.2.2.2⟩

/-- Monotonicity of `Adversary.Within` in the budget. -/
theorem Adversary.Within.mono
    {U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K : Type}
    {A : Adversary U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K}
    {β β' : Budget} (h : A.Within β) (hle : β.Le β') : A.Within β' :=
  fun ltpk sspk => (h ltpk sspk).mono hle

/-- Enforce structural session invariants when inserting a newly created/initiated session:
`pcorr` is snapshotted once on transition to `.accepted`, while `sid` and `key` are cleared
whenever `stexec ≠ .accepted`. -/
def sanitizeNewSession {U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type}
    (env : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
    (π : Session U K Sid Cid SSPK EpkB ProtoSt) :
    Session U K Sid Cid SSPK EpkB ProtoSt :=
  match π.stexec with
  | .accepted =>
      let pc := match π.pid with | some v => env.corrLT v | none => false
      { π with revealed := false, pcorr := pc }
  | .running =>
      { π with sid := none, key := none, revealed := false, pcorr := false }
  | .rejected =>
      { π with sid := none, key := none, revealed := false, pcorr := false }

/-- Enforce structural session invariants when updating a running responder session on
delivery: `pcorr` is snapshotted once on transition to `.accepted`, `revealed` is preserved,
and `sid`/`key` are populated only on `.accepted`. -/
def sanitizeDeliveredSession {U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type}
    (env : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
    (prev next : Session U K Sid Cid SSPK EpkB ProtoSt) :
    Session U K Sid Cid SSPK EpkB ProtoSt :=
  match next.stexec with
  | .accepted =>
      let pc := match next.pid with | some v => env.corrLT v | none => false
      { next with revealed := prev.revealed, pcorr := pc }
  | .running =>
      { next with sid := none, key := none, revealed := prev.revealed, pcorr := prev.pcorr }
  | .rejected =>
      { next with sid := none, key := none, revealed := prev.revealed, pcorr := prev.pcorr }

/-- Oracle implementation of the key-indistinguishability experiment. -/
def opImpl {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift m) (scope : TestScope)
    (proto : Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
      K Sid Cid SSPK EpkB ProtoSt)
    (lts : U → LT) (sss : U → SSId → SS) (btest : Bool) :
    QueryImpl (oracleSpec U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K)
      (StateT (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) m) := fun op =>
  match op with
  | .send u i (.create ssidDH ssidKEM htype) => do
      let env ← get
      match env.sessions.lookup (u, i) with
      | some _ => pure (.none, .rejected)
      | none => do
          let (π, out) ← (proto.runCreate lts sss u ssidDH ssidKEM htype : m _)
          let π' := sanitizeNewSession env π
          set { env with sessions := upsertSession env.sessions (u, i) π' }
          pure (out, π'.stexec)
  | .send u i (.init msg) => do
      let env ← get
      match env.sessions.lookup (u, i) with
      | some _ => pure (.none, .rejected)
      | none => do
          let (π, out) ← (proto.runInit lts sss u msg : m _)
          let π' := sanitizeNewSession env π
          set { env with sessions := upsertSession env.sessions (u, i) π' }
          pure (out, π'.stexec)
  | .send u i (.deliver msg) => do
      let env ← get
      match env.sessions.lookup (u, i) with
      | some π =>
          if π.role = .responder ∧ π.stexec = .running then do
            let (π', out) ← (proto.runDeliver lts sss π msg : m _)
            let π'' := sanitizeDeliveredSession env π π'
            set { env with sessions := upsertSession env.sessions (u, i) π'' }
            pure (out, π''.stexec)
          else
            pure (.none, .rejected)
      | none => pure (.none, .rejected)
  | .corruptLT u => do
      let env ← get
      set { env with corrLT := fun v => if v = u then true else env.corrLT v }
      pure (proto.extractLTPriv (lts u))
  | .corruptSS u s slot => do
      let env ← get
      set { env with
        corrSS := fun v s' sl => if v = u ∧ s' = s ∧ sl = slot then true else env.corrSS v s' sl }
      pure (proto.extractSSPriv (sss u s) slot)
  | .revealSessKey u i => do
      let env ← get
      match env.sessions.lookup (u, i) with
      | some π =>
          if π.stexec = .accepted then
            match π.key with
            | some k =>
                set { env with
                  sessions := upsertSession env.sessions (u, i) { π with revealed := true } }
                pure (some k)
            | none => pure none
          else pure none
      | none => pure none
  | .test u i => do
      let env ← get
      if env.testSess.isSome then pure none
      else
        match env.sessions.lookup (u, i) with
        | some π =>
            let roleOk := match scope with
              | .initiatorOnly => π.role == .initiator
              | .bothRoles => true
            if π.stexec == .accepted && roleOk then
              match π.key with
              | some k₀ => do
                  let k₁ ← liftM (lift.liftProbComp ($ᵗ K))
                  set { env with testSess := some (u, i) }
                  pure (some (if btest then k₁ else k₀))
              | none => pure none
            else pure none
        | none => pure none

/-- Full oracle implementation forwarding uniform sampling to `lift` and protocol queries to
`opImpl`. -/
def oracleImpl {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift m) (scope : TestScope)
    (proto : Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
      K Sid Cid SSPK EpkB ProtoSt)
    (lts : U → LT) (sss : U → SSId → SS) (btest : Bool) :
    QueryImpl (unifSpec + oracleSpec U SSId InitIn RespIn BundleOut WireOut LTPriv SSPriv K)
      (StateT (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) m) :=
  let unifImpl : QueryImpl unifSpec
      (StateT (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) m) := fun q =>
    liftM (lift.liftProbComp ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q))
  unifImpl + opImpl lift scope proto lts sss btest

open Classical in
/-- Run the key-indistinguishability experiment and return the final guess, challenge bit, and
final environment (useful for inspection in fixtures and reductions). -/
def ExpWithEnv {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift m) (scope : TestScope)
    (proto : Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
      K Sid Cid SSPK EpkB ProtoSt)
    (A : Adversary U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K) :
    m (Bool × Bool × Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) := do
  let (lts, sss) ← proto.setup
  let ltpk : U → LTPK := fun u => proto.extractLTPK (lts u)
  let sspk : U → SSId → SSPKPub := fun u s => proto.extractSSPub (sss u s)
  let btest ← lift.liftProbComp ($ᵗ Bool)
  let initEnv : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub :=
    ⟨ltpk, sspk, fun _ => false, fun _ _ _ => false, [], none⟩
  let (b', env) ← (simulateQ (oracleImpl lift scope proto lts sss btest) (A.run ltpk sspk)).run
    initEnv
  pure (b', btest, env)

open Classical in
/-- Final decision of the key-indistinguishability experiment on `(b', btest, env)`:
if `¬sound env`, returns `true`; else if `¬fresh clean env`, scores against the forced guess
`false` (`!btest`); else returns `decide (b' = btest)`. -/
def score {U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub : Type}
    [DecidableEq U] [DecidableEq K] [DecidableEq Sid] [DecidableEq Cid]
    (clean : Clean U (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
      (Session U K Sid Cid SSPK EpkB ProtoSt))
    (b' btest : Bool)
    (env : Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) : Bool :=
  if ¬ sound env then true
  else if ¬ fresh clean env then decide (false = btest)
  else decide (b' = btest)

open Classical in
/-- The key-indistinguishability experiment `G^{KI}` (Fiedler–Günther Def. 4.1, Fig. 8 without
`RevealRand`). -/
def Exp {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [DecidableEq K] [DecidableEq Sid] [DecidableEq Cid]
    [SampleableType K]
    (lift : ProbCompLift m) (scope : TestScope)
    (clean : Clean U (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
      (Session U K Sid Cid SSPK EpkB ProtoSt))
    (proto : Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
      K Sid Cid SSPK EpkB ProtoSt)
    (A : Adversary U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K) :
    m Bool := do
  let (b', btest, env) ← ExpWithEnv lift scope proto A
  pure (score clean b' btest env)

/-- Key-indistinguishability advantage `|Pr[Exp = true] - 1 / 2|`. Absolute value is an
explicit strengthening of the signed definition `Pr[Exp = true] - 1 / 2`. -/
def advantage {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [DecidableEq K] [DecidableEq Sid] [DecidableEq Cid]
    [SampleableType K]
    (runtime : ProbCompRuntime m) (scope : TestScope)
    (clean : Clean U (Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub)
      (Session U K Sid Cid SSPK EpkB ProtoSt))
    (proto : Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
      K Sid Cid SSPK EpkB ProtoSt)
    (A : Adversary U SSId InitIn RespIn BundleOut WireOut LTPK LTPriv SSPKPub SSPriv K) : ℝ :=
  |(runtime.evalDist (Exp runtime.toProbCompLift scope clean proto A) {true}).toReal - 1 / 2|

end

end AKE.FG

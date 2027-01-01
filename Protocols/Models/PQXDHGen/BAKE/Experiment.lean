/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.BAKE.Store
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Partnering

/-!
# Adaptive BAKE oracle, stateful scheme interface, experiment, and legacy embedding

Because `AKE.UAKE.Op.openT` takes no argument and `AKE.UAKE.Defs` stays unchanged, this file
defines an adaptive BAKE experiment interface `BakeOp` / `BakeScheme` / `BakeExp` that mirrors
`AKE.UAKE.PartneredExp` while allowing the adversary to choose `(kind, hasOPK)` adaptively on each
`openT` call and to invoke `rotateEpoch` in either stage.

* `BakeOp` extends the UAKE operations with `openT (kind : UAKE.PrekeyKind) (hasOPK : Bool)` and
  `rotateEpoch`.
* `BakeScheme` threads a persistent responder store `Store : Type` explicitly across `setup`,
  `rotateT`, `initT`, and `stepT`, so model schemes run directly in `ProbComp` and code-side
  schemes run in `StateT Rand (RustOracleComp unifSpec)`.
* `BakeWithinPhase`, `BakeAdversary.Within`, `BakeAdversary.FixedKind`, and
  `BakeAdversary.reindex` define the unified query budget, fixed-kind specialization predicate,
  and monad/store reindexing.
* `bakeExpWithEnv` returns both the Boolean win outcome and the final `BakeEnv` on every branch
  (including early authentication wins), with `BakeExp := Prod.fst <$> bakeExpWithEnv` and
  `bakeAdvantage` measuring the distance from `1 / 2`.
* `BakeScheme.ofScheme`, `BakePartnering.ofPartnering`, and cross-monad `embedFixed` lift any
  fixed-kind UAKE scheme and adversary into BAKE. `embedFixed_within` is proved without `sorry`;
  `bakeExp_ofScheme_embedFixed` relates the lifted advantage to `AKE.UAKE.partneredAdvantage`
  (proof deferred).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.BAKE

noncomputable section

/-- Adaptive oracle operations for the BAKE experiment: `openT` takes both the Kyber prekey kind
and whether Bob includes a one-time EC prekey, and `rotateEpoch` rotates Bob's signed prekey. -/
inductive BakeOp (W : Type) where
  /-- Open a new responder session with adaptive `(kind, hasOPK)`. -/
  | openT (kind : UAKE.PrekeyKind) (hasOPK : Bool)
  /-- Rotate the receiver's signed-prekey epoch and return the new epoch index. -/
  | rotateEpoch
  /-- Deliver a message `w` to responder session `sid`. -/
  | stepT (sid : ℕ) (w : W)
  /-- Reveal the root key of completed responder session `sid`. -/
  | revealT (sid : ℕ)
  /-- Deliver a message `w` to the challenge initiator session. -/
  | stepChallenge (w : W)

/-- Oracle specification for a BAKE adversary. -/
def bakeOracleSpec (K W : Type) : OracleSpec (BakeOp W)
  | .openT _ _ => ℕ × Option W
  | .rotateEpoch => ℕ
  | .stepT _ _ => W ⊕ Unit
  | .revealT _ => Option K
  | .stepChallenge _ => W ⊕ Unit

/-- A stateful BAKE scheme with an explicitly threaded responder store `Store`. -/
structure BakeScheme (m : Type → Type) (K UK TK W : Type) where
  /-- Number of protocol messages exchanged in an honest run. -/
  rounds : ℕ
  /-- Persistent responder store threaded across rotations, openings, and responder steps. -/
  Store : Type
  /-- Initialize initiator input, responder long-term input, and initial persistent store. -/
  setup : m (UK × TK × Store)
  /-- Unkeyed challenge initiator party. -/
  U : AKE.UAKE.Party m UK W (Option K)
  /-- Per-session responder state type. -/
  TState : Type
  /-- Rotate the receiver's signed-prekey epoch, returning the new epoch index and updated store. -/
  rotateT : TK → Store → m (ℕ × Store)
  /-- Open a responder session with adaptive `(kind, hasOPK)` against the persistent store. -/
  initT : TK → UAKE.PrekeyKind → Bool → Store → m (AKE.UAKE.Party.InitResult TState W × Store)
  /-- Step an existing responder session on wire `w` against the persistent store. -/
  stepT : TState → W → Store → m (AKE.UAKE.Party.StepResult TState W × Store)
  /-- Read the responder session's final key output, if completed. -/
  outputT : TState → m (Option (Option K))

variable {m : Type → Type} {K UK TK W : Type}

/-- State of one responder session inside `BakeEnv`. -/
structure BakeTSession (proto : BakeScheme m K UK TK W) where
  /-- Responder session state. -/
  state : proto.TState
  /-- Session transcript with global clock timestamps. -/
  transcript : AKE.UAKE.Transcript W
  /-- Final key output (`none` while running, `some none` on abort, `some (some k)` on accept). -/
  key : Option (Option K)
  /-- Whether `revealT` has been queried on this completed session. -/
  revealed : Bool

/-- Full environment of the BAKE experiment, including the persistent responder store. -/
structure BakeEnv (proto : BakeScheme m K UK TK W) where
  /-- Global message clock. -/
  clock : ℕ
  /-- Challenge initiator session and its transcript. -/
  challenge : AKE.UAKE.Session proto.U.State W
  /-- Whether the challenge session has finished (or been frozen in the post-challenge stage). -/
  challengeDone : Bool
  /-- Responder sessions opened so far. -/
  tSessions : List (BakeTSession proto)
  /-- Persistent responder store. -/
  store : proto.Store

/-- Oracle implementation for `BakeOp` over `StateT (BakeEnv proto) m`. -/
def bakeOpImpl [Monad m] (proto : BakeScheme m K UK TK W) (tk : TK) :
    QueryImpl (bakeOracleSpec K W) (StateT (BakeEnv proto) m) := fun op =>
  match op with
  | .openT kind hasOPK => do
      let env ← get
      let (r, st') ← (proto.initT tk kind hasOPK env.store : m _)
      let (tr, c') := AKE.UAKE.recordOpt ⟨[]⟩ r.opening env.clock
      let sid := env.tSessions.length
      let t0 : BakeTSession proto := ⟨r.state, tr, none, false⟩
      set { env with clock := c', tSessions := env.tSessions ++ [t0], store := st' }
      pure (sid, r.opening)
  | .rotateEpoch => do
      let env ← get
      let (ep, st') ← (proto.rotateT tk env.store : m _)
      set { env with store := st' }
      pure ep
  | .stepT sid w => do
      let env ← get
      match env.tSessions[sid]? with
      | none => pure (.inr ())
      | some t =>
        match t.key with
        | some _ => pure (.inr ())
        | none => do
          match ← (proto.stepT t.state w env.store : m _) with
          | (.reject, st') =>
              set { env with store := st' }
              pure (.inr ())
          | (.acceptAndSend stT' w' done, st') =>
              let (tr1, c1) := AKE.UAKE.recordOne t.transcript w env.clock
              let (tr2, c2) := AKE.UAKE.recordOne tr1 w' c1
              let key ← if done then (proto.outputT stT' : m _) else pure none
              let t' : BakeTSession proto := ⟨stT', tr2, key, t.revealed⟩
              set { env with clock := c2, tSessions := env.tSessions.set sid t', store := st' }
              pure (.inl w')
          | (.complete stT', st') =>
              let (tr1, c1) := AKE.UAKE.recordOne t.transcript w env.clock
              let key ← (proto.outputT stT' : m _)
              let t' : BakeTSession proto := ⟨stT', tr1, key, t.revealed⟩
              set { env with clock := c1, tSessions := env.tSessions.set sid t', store := st' }
              pure (.inr ())
  | .revealT sid => do
      let env ← get
      match env.tSessions[sid]? with
      | none => pure none
      | some t =>
        match t.key with
        | none => pure none
        | some key =>
          set { env with tSessions := env.tSessions.set sid { t with revealed := true } }
          pure key
  | .stepChallenge w => do
      let env ← get
      if env.challengeDone then pure (.inr ())
      else do
          match ← (proto.U.step env.challenge.state w : m _) with
          | .reject => pure (.inr ())
          | .acceptAndSend st' w' done =>
              let (tr1, c1) := AKE.UAKE.recordOne env.challenge.transcript w env.clock
              let (tr2, c2) := AKE.UAKE.recordOne tr1 w' c1
              set { env with clock := c2, challenge := ⟨st', tr2⟩, challengeDone := done }
              pure (.inl w')
          | .complete st' =>
              let (tr1, c1) := AKE.UAKE.recordOne env.challenge.transcript w env.clock
              set { env with clock := c1, challenge := ⟨st', tr1⟩, challengeDone := true }
              pure (.inr ())

/-- Full oracle implementation for the BAKE experiment, lifting `unifSpec` queries through
`lift`. -/
def bakeOracleImpl [Monad m] (lift : ProbCompLift m) (proto : BakeScheme m K UK TK W) (tk : TK) :
    QueryImpl (unifSpec + bakeOracleSpec K W) (StateT (BakeEnv proto) m) :=
  let unifImpl : QueryImpl unifSpec (StateT (BakeEnv proto) m) := fun q =>
    liftM (lift.liftProbComp ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)) q))
  unifImpl + bakeOpImpl proto tk

/-- An adversary against a BAKE scheme. -/
structure BakeAdversary (proto : BakeScheme m K UK TK W) where
  /-- State carried from the challenge stage to the key-distinguishing stage. -/
  State : Type
  /-- Challenge-stage computation. -/
  challenge : UK → Option W → OracleComp (unifSpec + bakeOracleSpec K W) State
  /-- Post-challenge distinguishing computation. -/
  post : State → Option K → OracleComp (unifSpec + bakeOracleSpec K W) Bool

/-- Reindex a BAKE adversary across schemes sharing `K`, `UK`, and `W`. -/
def BakeAdversary.reindex {m' : Type → Type} {TK' : Type} {proto : BakeScheme m K UK TK W}
    {proto' : BakeScheme m' K UK TK' W} (A : BakeAdversary proto) : BakeAdversary proto' :=
  ⟨A.State, A.challenge, A.post⟩

/-- Query-class predicates for `BakeWithinPhase`. -/
abbrev IsBakeOpenQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inr (.openT _ _)) = true

/-- Whether a query is `rotateEpoch`. -/
abbrev IsBakeRotateQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inr .rotateEpoch) = true

/-- Whether a query is `stepT`. -/
abbrev IsBakeStepQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inr (.stepT _ _)) = true

/-- Whether a query is `stepChallenge`. -/
abbrev IsBakeChallengeQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inr (.stepChallenge _)) = true

/-- Whether a query is `revealT`. -/
abbrev IsBakeRevealQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inr (.revealT _)) = true

/-- Whether a query is uniform sampling. -/
abbrev IsBakeUnifQuery {W : Type} (i : ℕ ⊕ BakeOp W) : Prop :=
  (i matches Sum.inl _) = true

/-- Every execution of `oa` stays within the stage budget `b`. -/
def BakeWithinPhase {α : Type} (oa : OracleComp (unifSpec + bakeOracleSpec K W) α)
    (b : BakePhaseBudget) : Prop :=
  oa.IsQueryBoundP IsBakeOpenQuery b.opens ∧
  oa.IsQueryBoundP IsBakeRotateQuery b.rotates ∧
  oa.IsQueryBoundP IsBakeStepQuery b.steps ∧
  oa.IsQueryBoundP IsBakeChallengeQuery b.challenges ∧
  oa.IsQueryBoundP IsBakeRevealQuery b.reveals ∧
  oa.IsQueryBoundP IsBakeUnifQuery b.unif

/-- Every execution of both stages of `A` stays within the unified budget `β`. -/
def BakeAdversary.Within {proto : BakeScheme m K UK TK W} (A : BakeAdversary proto)
    (β : BakeBudget) : Prop :=
  (∀ uk w, BakeWithinPhase (A.challenge uk w) β.ch) ∧
  (∀ st k, BakeWithinPhase (A.post st k) β.po)

/-- Monotonicity of `BakeWithinPhase`. -/
theorem BakeWithinPhase.mono {α : Type} {oa : OracleComp (unifSpec + bakeOracleSpec K W) α}
    {b b' : BakePhaseBudget} (h : BakeWithinPhase oa b) (hle : b.Le b') :
    BakeWithinPhase oa b' :=
  ⟨h.1.mono hle.1, h.2.1.mono hle.2.1, h.2.2.1.mono hle.2.2.1, h.2.2.2.1.mono hle.2.2.2.1,
    h.2.2.2.2.1.mono hle.2.2.2.2.1, h.2.2.2.2.2.mono hle.2.2.2.2.2⟩

/-- Monotonicity of `BakeAdversary.Within`. -/
theorem BakeAdversary.Within.mono {proto : BakeScheme m K UK TK W} {A : BakeAdversary proto}
    {β β' : BakeBudget} (h : A.Within β) (hle : β.Le β') : A.Within β' :=
  ⟨fun uk w => (h.1 uk w).mono hle.1, fun st k => (h.2 st k).mono hle.2⟩

/-- Reindexing preserves any query budget. -/
theorem BakeAdversary.Within.reindex {m' : Type → Type} {TK' : Type}
    {proto : BakeScheme m K UK TK W} {proto' : BakeScheme m' K UK TK' W}
    {A : BakeAdversary proto} {β : BakeBudget} (h : A.Within β) :
    (A.reindex (proto' := proto')).Within β :=
  h

open Classical in
/-- Syntactic specialization predicate: `A` never rotates epochs and queries `openT` only with
Kyber kind `kind`. Used exclusively for fixed-kind recovery statements. -/
def BakeAdversary.FixedKind {proto : BakeScheme m K UK TK W} (A : BakeAdversary proto)
    (kind : UAKE.PrekeyKind) : Prop :=
  let bad : ℕ ⊕ BakeOp W → Prop := fun
    | .inr .rotateEpoch => True
    | .inr (.openT k _) => k ≠ kind
    | _ => False
  (∀ uk w, (A.challenge uk w).IsQueryBoundP bad 0) ∧
  (∀ st k, (A.post st k).IsQueryBoundP bad 0)

/-- Reindexing preserves `FixedKind`. -/
theorem BakeAdversary.FixedKind.reindex {m' : Type → Type} {TK' : Type}
    {proto : BakeScheme m K UK TK W} {proto' : BakeScheme m' K UK TK' W}
    {A : BakeAdversary proto} {kind : UAKE.PrekeyKind} (h : A.FixedKind kind) :
    (A.reindex (proto' := proto')).FixedKind kind :=
  h

/-- Partnering relation between an initiator state and a responder session state. -/
structure BakePartnering (proto : BakeScheme m K UK TK W) where
  /-- When the challenge initiator state and a responder session state are partners. -/
  partner : proto.U.State → proto.TState → Prop

/-- Output of the challenge stage of the BAKE experiment. -/
structure BakeChallengeResult (proto : BakeScheme m K UK TK W) where
  /-- Challenge session's output key, if any. -/
  K0 : Option K
  /-- Transcript of the challenge session. -/
  challengeTr : AKE.UAKE.Transcript W
  /-- Transcripts of all responder sessions opened during the challenge stage. -/
  oracleTrs : List (AKE.UAKE.Transcript W)

/-- Whether the challenge session has a completed partner session that accepted no later. -/
def bakeAuthPartnered {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (cState : proto.U.State) (cTr : AKE.UAKE.Transcript W)
    (ts : List (BakeTSession proto)) : Prop :=
  ∃ t ∈ ts, (∃ k, t.key = some (some k)) ∧ π.partner cState t.state ∧
    ∃ tc ti, AKE.UAKE.acceptTime cTr = some tc ∧ AKE.UAKE.acceptTime t.transcript = some ti ∧
      ti ≤ tc

/-- Whether any revealed responder session is a partner of the challenge session. -/
def bakeRevealedPartnered {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (cState : proto.U.State) (ts : List (BakeTSession proto)) : Prop :=
  ∃ t ∈ ts, t.revealed = true ∧ π.partner cState t.state

/-- Run the challenge stage of the BAKE experiment from initial store `st0`. -/
def bakeChallengeSession [Monad m] (lift : ProbCompLift m) {proto : BakeScheme m K UK TK W}
    (A : BakeAdversary proto) (uk : UK) (tk : TK) (st0 : proto.Store) :
    m (BakeChallengeResult proto × (A.State × BakeEnv proto × TK)) := do
  let u0 ← proto.U.init uk
  let (tr0, c0) := AKE.UAKE.recordOpt ⟨[]⟩ u0.opening 0
  let init : BakeEnv proto := ⟨c0, ⟨u0.state, tr0⟩, false, [], st0⟩
  let (st, env) ← (simulateQ (bakeOracleImpl lift proto tk) (A.challenge uk u0.opening)).run init
  let k0 ← (proto.U.output env.challenge.state : m _)
  pure (⟨k0.join, env.challenge.transcript, env.tSessions.map (·.transcript)⟩, (st, env, tk))

open Classical in
/-- Run the key-distinguishing stage of the partnered BAKE experiment, returning both the win bit
and the final environment. -/
def bakeFinalizePartneredWithEnv [Monad m] (lift : ProbCompLift m)
    {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (A : BakeAdversary proto) (st : A.State × BakeEnv proto × TK)
    (cr : BakeChallengeResult proto) (b : Bool) (K1 : Option K) :
    m (Bool × BakeEnv proto) := do
  let (aSt, env, tk) := st
  let Kb := if b then K1 else cr.K0
  let env := { env with challengeDone := true }
  let (b', env') ← (simulateQ (bakeOracleImpl lift proto tk) (A.post aSt Kb)).run env
  let win ←
    if decide (bakeRevealedPartnered π env'.challenge.state env'.tSessions) then
      lift.liftProbComp ($ᵗ Bool)
    else pure (b' == b)
  pure (win, env')

open Classical in
/-- Instrumented partnered BAKE experiment returning both the win outcome and the final
environment on every branch (including early authentication wins). -/
def bakeExpWithEnv [SampleableType K] [Monad m] (lift : ProbCompLift m)
    {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (A : BakeAdversary proto) : m (Bool × BakeEnv proto) := do
  let (uk, tk, st0) ← proto.setup
  let b ← lift.liftProbComp ($ᵗ Bool)
  let (cr, st) ← bakeChallengeSession lift A uk tk st0
  let (_, env, _) := st
  if cr.K0.isNone then
    bakeFinalizePartneredWithEnv lift π A st cr b none
  else if !decide (bakeAuthPartnered π env.challenge.state cr.challengeTr env.tSessions) then
    pure (true, env)
  else
    let K1 ← some <$> lift.liftProbComp ($ᵗ K)
    bakeFinalizePartneredWithEnv lift π A st cr b K1

/-- The partnered BAKE security experiment (first projection of `bakeExpWithEnv`). -/
def BakeExp [SampleableType K] [Monad m] (lift : ProbCompLift m)
    {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (A : BakeAdversary proto) : m Bool :=
  Prod.fst <$> bakeExpWithEnv lift π A

/-- Guess-bias advantage of `A` in the partnered BAKE experiment. -/
def bakeAdvantage [SampleableType K] [Monad m] (runtime : ProbCompRuntime m)
    {proto : BakeScheme m K UK TK W} (π : BakePartnering proto)
    (A : BakeAdversary proto) : ℝ :=
  |(runtime.evalDist (BakeExp runtime.toProbCompLift π A) {true}).toReal - 1 / 2|

/-! ### Generic lifting of a fixed-kind UAKE scheme and adversary into BAKE -/

/-- Lift any `AKE.UAKE.Scheme` to a `BakeScheme` with `Store := Unit`, ignoring `(kind, hasOPK)`
and making `rotateT` a no-op returning epoch `0`. -/
def BakeScheme.ofScheme [Monad m] (proto : AKE.UAKE.Scheme m K UK TK W) :
    BakeScheme m K UK TK W where
  rounds := proto.rounds
  Store := Unit
  setup := (fun p => (p.1, p.2, ())) <$> proto.setup
  U := proto.U
  TState := proto.T.State
  rotateT _ _ := pure (0, ())
  initT tk _ _ _ := (fun r => (r, ())) <$> proto.T.init tk
  stepT st w _ := (fun r => (r, ())) <$> proto.T.step st w
  outputT := proto.T.output

/-- Lift a partnering relation on `proto` to `BakeScheme.ofScheme proto`. -/
def BakePartnering.ofPartnering [Monad m] {proto : AKE.UAKE.Scheme m K UK TK W}
    (π : AKE.UAKE.Partnering proto) : BakePartnering (BakeScheme.ofScheme proto) where
  partner := π.partner

/-- Query translator mapping `AKE.UAKE.Op.openT` to `BakeOp.openT kind hasOPK` and forwarding all
other queries unchanged. -/
def embedFixedImpl (kind : UAKE.PrekeyKind) (hasOPK : Bool) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec K W)
      (OracleComp (unifSpec + bakeOracleSpec K W)) :=
  (show QueryImpl unifSpec (OracleComp (unifSpec + bakeOracleSpec K W)) from
    fun q => query (spec := unifSpec + bakeOracleSpec K W) (Sum.inl q)) +
  (show QueryImpl (AKE.UAKE.oracleSpec K W) (OracleComp (unifSpec + bakeOracleSpec K W)) from
    fun op => match op with
      | .openT => query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.openT kind hasOPK))
      | .stepT sid w => query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.stepT sid w))
      | .revealT sid => query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.revealT sid))
      | .stepChallenge w =>
          query (spec := unifSpec + bakeOracleSpec K W) (Sum.inr (.stepChallenge w)))

/-- Cross-monad embedding of a fixed-kind UAKE adversary into any BAKE scheme with the same
`(K, UK, W)` interface. -/
def embedFixed {m' : Type → Type} {TK' : Type}
    {old : AKE.UAKE.Scheme m K UK TK W} {bproto : BakeScheme m' K UK TK' W}
    (k : UAKE.PrekeyKind) (opk : Bool) (A : AKE.UAKE.Adversary old) :
    BakeAdversary bproto where
  State := A.State
  challenge uk w := simulateQ (embedFixedImpl (K := K) (W := W) k opk) (A.challenge uk w)
  post st ck := simulateQ (embedFixedImpl (K := K) (W := W) k opk) (A.post st ck)

/-- Helper: map a single `unifSpec + oracleSpec` query index to `unifSpec + bakeOracleSpec`. -/
private def embedFixedIndex (k : UAKE.PrekeyKind) (opk : Bool) :
    ℕ ⊕ AKE.UAKE.Op W → ℕ ⊕ BakeOp W
  | Sum.inl r => Sum.inl r
  | Sum.inr .openT => Sum.inr (.openT k opk)
  | Sum.inr (.stepT sid w) => Sum.inr (.stepT sid w)
  | Sum.inr (.revealT sid) => Sum.inr (.revealT sid)
  | Sum.inr (.stepChallenge w) => Sum.inr (.stepChallenge w)

/-- Helper: simulating `oa` through `embedFixedImpl` preserves predicated query bounds whenever
each translated query preserves the predicate. -/
private theorem embedFixedImpl_isQueryBoundP {α : Type} (k : UAKE.PrekeyKind) (opk : Bool)
    (P : ℕ ⊕ AKE.UAKE.Op W → Prop) [DecidablePred P]
    (Q : ℕ ⊕ BakeOp W → Prop) [DecidablePred Q]
    (hMap : ∀ q : ℕ ⊕ AKE.UAKE.Op W, Q (embedFixedIndex k opk q) → P q)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) α) (n : ℕ)
    (h : oa.IsQueryBoundP P n) :
    (simulateQ (embedFixedImpl (K := K) (W := W) k opk) oa).IsQueryBoundP Q n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => simp
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    have hStep : ∀ (q' : ℕ ⊕ BakeOp W) (hqp : Q q' → P q)
        (k' : (unifSpec + bakeOracleSpec K W).Range q' →
          OracleComp (unifSpec + bakeOracleSpec K W) α)
        (hih : ∀ m, (∀ u, (mx u).IsQueryBoundP P m) → ∀ v, (k' v).IsQueryBoundP Q m),
        ((liftM (OracleSpec.query (spec := unifSpec + bakeOracleSpec K W) q') >>= k')).IsQueryBoundP
          Q n := by
      intro q' hqp k' hih
      rw [isQueryBoundP_query_bind_iff]
      by_cases hq : Q q'
      · have hp : P q := hqp hq
        simp only [hq, ↓reduceIte, hp] at h ⊢
        exact ⟨h.1, hih (n - 1) h.2⟩
      · simp only [hq, ↓reduceIte]
        by_cases hp : P q
        · simp only [hp, ↓reduceIte] at h
          exact ⟨Or.inl not_false, fun v => (hih (n - 1) h.2 v).mono (Nat.sub_le n 1)⟩
        · simp only [hp, ↓reduceIte] at h
          exact ⟨Or.inl not_false, hih n h.2⟩
    cases q with
    | inl r =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        embedFixedImpl, QueryImpl.add_apply_inl, HasQuery.instOfMonadLift_query, monadLift_self]
      exact hStep (Sum.inl r) (hMap (Sum.inl r)) _ fun m hm u => ih u m (hm u)
    | inr op =>
      cases op with
      | openT =>
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          embedFixedImpl, QueryImpl.add_apply_inr, HasQuery.instOfMonadLift_query]
        exact hStep (Sum.inr (.openT k opk)) (hMap (Sum.inr .openT)) _ fun m hm u => ih u m (hm u)
      | stepT sid w =>
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          embedFixedImpl, QueryImpl.add_apply_inr, HasQuery.instOfMonadLift_query]
        exact hStep (Sum.inr (.stepT sid w)) (hMap (Sum.inr (.stepT sid w))) _ fun m hm u =>
          ih u m (hm u)
      | revealT sid =>
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          embedFixedImpl, QueryImpl.add_apply_inr, HasQuery.instOfMonadLift_query]
        exact hStep (Sum.inr (.revealT sid)) (hMap (Sum.inr (.revealT sid))) _ fun m hm u =>
          ih u m (hm u)
      | stepChallenge w =>
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          embedFixedImpl, QueryImpl.add_apply_inr, HasQuery.instOfMonadLift_query]
        exact hStep (Sum.inr (.stepChallenge w)) (hMap (Sum.inr (.stepChallenge w))) _ fun m hm u =>
          ih u m (hm u)

/-- Helper: every `OracleComp` makes zero queries satisfying `fun _ => False`. -/
private theorem isQueryBoundP_false_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) : oa.IsQueryBoundP (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl not_false, ih⟩

/-- Helper: simulating any computation through `embedFixedImpl` makes zero queries satisfying a
predicate false on the image of `embedFixedIndex`. -/
private theorem embedFixedImpl_zero {α : Type} (k : UAKE.PrekeyKind) (opk : Bool)
    (Q : ℕ ⊕ BakeOp W → Prop) [DecidablePred Q]
    (hZero : ∀ q : ℕ ⊕ AKE.UAKE.Op W, ¬ Q (embedFixedIndex k opk q))
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) α) :
    (simulateQ (embedFixedImpl (K := K) (W := W) k opk) oa).IsQueryBoundP Q 0 :=
  embedFixedImpl_isQueryBoundP k opk (fun _ => False) Q (fun q hq => hZero q hq) oa 0
    (isQueryBoundP_false_zero oa)

/-- Embedding a UAKE adversary within budget `b` yields a BAKE adversary within
`BakeBudget.ofUAKE b` and satisfying `FixedKind k`. -/
theorem embedFixed_within {m' : Type → Type} {TK' : Type}
    {old : AKE.UAKE.Scheme m K UK TK W} {bproto : BakeScheme m' K UK TK' W}
    (k : UAKE.PrekeyKind) (opk : Bool) (A : AKE.UAKE.Adversary old) (b : AKE.UAKE.Budget)
    (hβ : A.Within b) :
    (embedFixed (bproto := bproto) k opk A).Within (BakeBudget.ofUAKE b) ∧
    (embedFixed (bproto := bproto) k opk A).FixedKind k := by
  have hPhase : ∀ {α : Type} (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) α)
      (pb : AKE.UAKE.PhaseBudget),
      AKE.UAKE.WithinPhase oa pb →
      BakeWithinPhase (simulateQ (embedFixedImpl (K := K) (W := W) k opk) oa)
        ⟨pb.opens, 0, pb.steps, pb.challenges, pb.reveals, pb.unif⟩ := by
    intro α oa pb hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact embedFixedImpl_isQueryBoundP k opk AKE.UAKE.IsOpenQuery IsBakeOpenQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa _ hp.1
    · exact embedFixedImpl_zero k opk IsBakeRotateQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa
    · exact embedFixedImpl_isQueryBoundP k opk AKE.UAKE.IsStepQuery IsBakeStepQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa _ hp.2.1
    · exact embedFixedImpl_isQueryBoundP k opk AKE.UAKE.IsChallengeQuery IsBakeChallengeQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa _ hp.2.2.1
    · exact embedFixedImpl_isQueryBoundP k opk AKE.UAKE.IsRevealQuery IsBakeRevealQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa _ hp.2.2.2.1
    · exact embedFixedImpl_isQueryBoundP k opk AKE.UAKE.IsUnifQuery IsBakeUnifQuery
        (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
          cases op <;> simp [embedFixedIndex]) oa _ hp.2.2.2.2
  have hFix : ∀ {α : Type} (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) α),
      letI := Classical.propDecidable
      (simulateQ (embedFixedImpl (K := K) (W := W) k opk) oa).IsQueryBoundP
        (fun
          | .inr .rotateEpoch => True
          | .inr (.openT j _) => j ≠ k
          | _ => False) 0 := by
    classical
    intro α oa
    exact embedFixedImpl_zero k opk _
      (fun q => by cases q with | inl _ => simp [embedFixedIndex] | inr op =>
        cases op <;> simp [embedFixedIndex]) oa
  exact ⟨⟨fun uk w => hPhase _ _ (hβ.1 uk w), fun st ck => hPhase _ _ (hβ.2 st ck)⟩,
    ⟨fun uk w => hFix _, fun st ck => hFix _⟩⟩

/-- Generic exact equivalence: for any lawful monad `m`, running `embedFixed` against
`BakeScheme.ofScheme proto` gives the exact same advantage as running `A` directly in
`AKE.UAKE.PartneredExp` on `proto`. -/
theorem bakeExp_ofScheme_embedFixed [SampleableType K] [Monad m] [LawfulMonad m]
    (runtime : ProbCompRuntime m) {proto : AKE.UAKE.Scheme m K UK TK W}
    (π : AKE.UAKE.Partnering proto) (kind : UAKE.PrekeyKind) (opk : Bool)
    (A : AKE.UAKE.Adversary proto) :
    bakeAdvantage runtime (BakePartnering.ofPartnering π)
        (embedFixed (bproto := BakeScheme.ofScheme proto) kind opk A) =
      AKE.UAKE.partneredAdvantage runtime π A := by
  sorry

end

end Protocols.Models.PQXDHGen.BAKE

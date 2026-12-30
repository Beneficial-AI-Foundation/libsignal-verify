/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Defs

/-!
# The benign honest-relay adversary for UAKE

This module defines the generic benign adversary `honestRelay` (Dodis and Fiore 2017, Definition
12) that opens one session of the keyed party `T` and relays protocol messages verbatim between
the challenge session `U` and that session of `T` for up to `fuel` steps, then outputs `false`
with no post-stage queries.

1. **Exact execution correspondence (`challengeSession_honestRelay_eq_runHonest`).** Under
   `OutputsOnlyAtCompletion`, `PureOutput`, and `AtMostOneOpens`, the challenge session driven by
   `honestRelay p n` reproduces `p.U.runHonest p.T u t n` at the exact same `fuel = n`. Because
   `Party.runHonestLoop` records every message sent by either party whereas `opImpl` records an
   incoming message only when accepted, `relayView` recovers the sent-message list from the longer
   of `U`'s and `T`'s untimestamped transcript message lists.
2. **Experiment corollaries.** At `fuel = p.rounds + 1`, `relayScore` reproduces `agreementExp`,
   `HonestCompletionExp`, and `CorrectExp`.
3. **Ping-pong triviality and zero advantage.** `Scheme.TSpeaksLastHonest` states a sufficient
   structural condition for the WLOG T-speaks-last convention of Dodis and Fiore (2017, Section 3):
   the parity of `p.rounds` agrees with which party waits at `init`, and `U` never terminates while
   sending a message (`.acceptAndSend _ _ true`). Under `U.OutputsOnlyAtCompletion` and
   `TSpeaksLastHonest`, every accepting run of `honestRelay` is ping-pong (`isPingPong = true`),
   and on `ProbComp` its advantage is `0`.

Scope note: this module models benign execution of an abstract UAKE scheme (including the
synthetic three-message confirmation wrapper used for PQXDH's UAKE model). The benign relay stops
at the first rejected message, whereas `opImpl` itself drops rejected messages and keeps the
session open.
-/

open OracleSpec OracleComp

namespace AKE.UAKE

/-- Alternating relay loop between the challenge session (`U`) and session `sid` of `T`, bounded
by `fuel` step queries. `toT = true` delivers `w` to `T` via `stepT`; `toT = false` delivers `w`
to `U` via `stepChallenge`. No fallback message is needed: any `.inr ()` answer halts the loop. -/
def honestRelayLoop {K W : Type} (sid : ℕ) :
    ℕ → W → Bool → OracleComp (unifSpec + oracleSpec K W) Unit
  | 0, _, _ => pure ()
  | fuel + 1, w, true => do
      match ← liftM (OracleSpec.query (spec := unifSpec + oracleSpec K W)
          (.inr (.stepT sid w))) with
      | .inl w' => honestRelayLoop sid fuel w' false
      | .inr () => pure ()
  | fuel + 1, w, false => do
      match ← liftM (OracleSpec.query (spec := unifSpec + oracleSpec K W)
          (.inr (.stepChallenge w))) with
      | .inl w' => honestRelayLoop sid fuel w' true
      | .inr () => pure ()

/-- The generic benign (honest-relay) adversary: opens one session of `T`, relays messages
verbatim between `U` and `T` for up to `fuel` step queries, and guesses `false` in the
key-distinguishing stage with no queries. -/
def honestRelay {m : Type → Type} {K UK TK W : Type}
    (p : Scheme m K UK TK W) (fuel : ℕ) : Adversary p where
  State := Unit
  challenge _ uOpen := do
    let (sid, tOpen) ← liftM (OracleSpec.query (spec := unifSpec + oracleSpec K W) (.inr .openT))
    match uOpen, tOpen with
    | some w, _ => honestRelayLoop sid fuel w true
    | none, some w => honestRelayLoop sid fuel w false
    | none, none => pure ()
  post _ _ := pure false

/-- Worst-case query budget satisfied unconditionally by `honestRelay p fuel`: one `openT`,
at most `(fuel + 1) / 2` `stepT` queries and `(fuel + 1) / 2` `stepChallenge` queries in the
challenge stage, and zero queries in the post stage. For `fuel = 4`, this gives
`⟨⟨1, 2, 2, 0, 0⟩, PhaseBudget.zero⟩`, because `Adversary.Within` quantifies over all possible
opening inputs and oracle replies. -/
def honestRelayBudget (fuel : ℕ) : Budget :=
  ⟨⟨1, (fuel + 1) / 2, (fuel + 1) / 2, 0, 0⟩, PhaseBudget.zero⟩

/-- Auxiliary query bound for `honestRelayLoop` tracking the exact parity of `stepT` and
`stepChallenge` counts. -/
private theorem honestRelayLoop_within {K W : Type} (sid : ℕ) :
    ∀ (fuel : ℕ) (w : W) (toT : Bool),
      WithinPhase (honestRelayLoop (K := K) sid fuel w toT)
        ⟨0, (fuel + if toT then 1 else 0) / 2, (fuel + if toT then 0 else 1) / 2, 0, 0⟩
  | 0, _, _ => ⟨trivial, trivial, trivial, trivial, trivial⟩
  | fuel + 1, w, true => by
    have hstep : ∀ (p : (ℕ ⊕ Op W) → Prop) [DecidablePred p] (m : ℕ),
        (∀ w', (honestRelayLoop (K := K) sid fuel w' false).IsQueryBoundP p m) →
        (honestRelayLoop (K := K) sid (fuel + 1) w true).IsQueryBoundP p
          (if p (Sum.inr (.stepT sid w)) then m + 1 else m) := by
      intro p _ m ih
      simp only [honestRelayLoop]
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun r => ?_⟩
      · split_ifs with hp
        · right; omega
        · left; exact hp
      · cases r with
        | inl w' =>
          refine (ih w').mono ?_
          split_ifs <;> omega
        | inr u =>
          exact isQueryBoundP_pure _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [IsOpenQuery] using
        hstep IsOpenQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' false).1)
    · have h := hstep IsStepQuery ((fuel + 0) / 2)
        (fun w' => (honestRelayLoop_within sid fuel w' false).2.1)
      refine h.mono ?_
      simp only [IsStepQuery, ↓reduceIte]
      omega
    · have h := hstep IsChallengeQuery ((fuel + 1) / 2)
        (fun w' => (honestRelayLoop_within sid fuel w' false).2.2.1)
      refine h.mono ?_
      simp only [IsChallengeQuery, Bool.false_eq_true, ↓reduceIte]
      omega
    · simpa [IsRevealQuery] using
        hstep IsRevealQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' false).2.2.2.1)
    · simpa [IsUnifQuery] using
        hstep IsUnifQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' false).2.2.2.2)
  | fuel + 1, w, false => by
    have hstep : ∀ (p : (ℕ ⊕ Op W) → Prop) [DecidablePred p] (m : ℕ),
        (∀ w', (honestRelayLoop (K := K) sid fuel w' true).IsQueryBoundP p m) →
        (honestRelayLoop (K := K) sid (fuel + 1) w false).IsQueryBoundP p
          (if p (Sum.inr (.stepChallenge w)) then m + 1 else m) := by
      intro p _ m ih
      simp only [honestRelayLoop]
      refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨?_, fun r => ?_⟩
      · split_ifs with hp
        · right; omega
        · left; exact hp
      · cases r with
        | inl w' =>
          refine (ih w').mono ?_
          split_ifs <;> omega
        | inr u =>
          exact isQueryBoundP_pure _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [IsOpenQuery] using
        hstep IsOpenQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' true).1)
    · have h := hstep IsStepQuery ((fuel + 1) / 2)
        (fun w' => (honestRelayLoop_within sid fuel w' true).2.1)
      refine h.mono ?_
      simp only [IsStepQuery, Bool.false_eq_true, ↓reduceIte]
      omega
    · have h := hstep IsChallengeQuery ((fuel + 0) / 2)
        (fun w' => (honestRelayLoop_within sid fuel w' true).2.2.1)
      refine h.mono ?_
      simp only [IsChallengeQuery, Bool.false_eq_true, ↓reduceIte]
      omega
    · simpa [IsRevealQuery] using
        hstep IsRevealQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' true).2.2.2.1)
    · simpa [IsUnifQuery] using
        hstep IsUnifQuery 0 (fun w' => (honestRelayLoop_within sid fuel w' true).2.2.2.2)

/-- `honestRelay p fuel` satisfies `honestRelayBudget fuel` unconditionally. -/
theorem honestRelay_within {m : Type → Type} {K UK TK W : Type}
    (p : Scheme m K UK TK W) (fuel : ℕ) :
    (honestRelay p fuel).Within (honestRelayBudget fuel) := by
  refine ⟨fun _ uOpen => ?_, fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  have hcont : ∀ (sid : ℕ) (tOpen : Option W),
      WithinPhase
        (match uOpen, tOpen with
          | some w, _ => honestRelayLoop (K := K) sid fuel w true
          | none, some w => honestRelayLoop (K := K) sid fuel w false
          | none, none => pure ())
        ⟨0, (fuel + 1) / 2, (fuel + 1) / 2, 0, 0⟩ := by
    intro sid tOpen
    cases uOpen with
    | some w =>
      exact (honestRelayLoop_within sid fuel w true).mono
        ⟨le_rfl, by simp only [↓reduceIte]; omega,
          by simp only [↓reduceIte]; omega, le_rfl, le_rfl⟩
    | none =>
      cases tOpen with
      | some w =>
        exact (honestRelayLoop_within sid fuel w false).mono
          ⟨le_rfl, by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
            by simp only [Bool.false_eq_true, ↓reduceIte]; omega, le_rfl, le_rfl⟩
      | none =>
        exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
          isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  simp only [honestRelay, honestRelayBudget, WithinPhase]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [IsOpenQuery], fun r => ?_⟩
    rcases r with ⟨sid, tOpen⟩
    have h := (hcont sid tOpen).1
    simpa only [IsOpenQuery, ↓reduceIte, Nat.sub_self] using h
  · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [IsStepQuery], fun r => ?_⟩
    rcases r with ⟨sid, tOpen⟩
    have h := (hcont sid tOpen).2.1
    simpa only [IsStepQuery, Bool.false_eq_true, ↓reduceIte] using h
  · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [IsChallengeQuery], fun r => ?_⟩
    rcases r with ⟨sid, tOpen⟩
    have h := (hcont sid tOpen).2.2.1
    simpa only [IsChallengeQuery, Bool.false_eq_true, ↓reduceIte] using h
  · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [IsRevealQuery], fun r => ?_⟩
    rcases r with ⟨sid, tOpen⟩
    have h := (hcont sid tOpen).2.2.2.1
    simpa only [IsRevealQuery, Bool.false_eq_true, ↓reduceIte] using h
  · refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨by simp [IsUnifQuery], fun r => ?_⟩
    rcases r with ⟨sid, tOpen⟩
    have h := (hcont sid tOpen).2.2.2.2
    simpa only [IsUnifQuery, Bool.false_eq_true, ↓reduceIte] using h

/-- At most one party emits an opening message on `init` for any key pair in the support of
`p.setup`. -/
def Scheme.AtMostOneOpens {m : Type → Type} [Monad m] [MonadAttach m]
    {K UK TK W : Type} (p : Scheme m K UK TK W) : Prop :=
  ∀ u t, (u, t) ∈ support p.setup →
    ∀ a ∈ support (p.U.init u), ∀ b ∈ support (p.T.init t),
      ¬ (a.opening.isSome ∧ b.opening.isSome)

/-- Extracts the pair of final keys `(uKey, tKey)` and the list of sent messages from the result
and final environment of a single-session relay run. The message list is taken from the longer of
`U`'s and `T`'s untimestamped transcript entries, so it retains an opening or sent message even
when `fuel = 0` or the final delivery is rejected. -/
def relayView {m : Type → Type} {K UK TK W : Type} {p : Scheme m K UK TK W}
    (cr : ChallengeResult p) (e : Env p) : Option K × Option K × List W :=
  let t := e.tSessions[0]?
  let us := cr.challengeTr.entries.map Prod.fst
  let ts := (t.map fun s => s.transcript.entries.map Prod.fst).getD []
  (cr.K0, (t.bind (·.key)).join, if us.length < ts.length then ts else us)

/-- Runs `challengeSession` with `honestRelay p n` and extracts `relayView`. -/
def relayRun {m : Type → Type} [Monad m] {K UK TK W : Type}
    (l : ProbCompLift m) (p : Scheme m K UK TK W) (u : UK) (t : TK) (n : ℕ) :
    m (Option K × Option K × List W) := do
  let (cr, _, e, _) ← challengeSession l (honestRelay p n) u t
  pure (relayView cr e)

/-- Scores the two keys produced by `relayRun` at `fuel = p.rounds + 1` using `f`. -/
def relayScore {m : Type → Type} [Monad m] {K UK TK W : Type}
    (l : ProbCompLift m) (p : Scheme m K UK TK W) (f : Option K → Option K → Bool) : m Bool := do
  let (u, t) ← p.setup
  let (a, b, _) ← relayRun l p u t (p.rounds + 1)
  pure (f a b)

/-- Core honest-relay correspondence: under `OutputsOnlyAtCompletion`, `PureOutput`, and the
single-opener condition at `(u, t)`, running `challengeSession` with `honestRelay p n` and
projecting via `relayView` produces the exact same monadic computation as `p.U.runHonest p.T u t n`
(with the nested `Option` keys joined). -/
theorem challengeSession_honestRelay_eq_runHonest
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {K UK TK W : Type} (l : ProbCompLift m) (p : Scheme m K UK TK W)
    (hu : p.U.OutputsOnlyAtCompletion) (ht : p.T.OutputsOnlyAtCompletion)
    (pu : p.U.PureOutput) (pt : p.T.PureOutput) (u : UK) (t : TK)
    (ho : ∀ a ∈ support (p.U.init u), ∀ b ∈ support (p.T.init t),
      ¬ (a.opening.isSome ∧ b.opening.isSome))
    (n : ℕ) :
    relayRun l p u t n = (do
      let (a, b, ms) ← p.U.runHonest p.T u t n
      pure (a.join, b.join, ms)) := by
  sorry

open Classical in
/-- `honestRelay p (p.rounds + 1)` reproduces `agreementExp p`. -/
theorem honestRelay_reproduces_agreementExp
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {K UK TK W : Type} (l : ProbCompLift m) (p : Scheme m K UK TK W)
    (hw : p.WellFormed) (ho : p.AtMostOneOpens) :
    relayScore l p (fun a b => decide (a.isSome ∧ a = b)) = agreementExp p := by
  unfold relayScore agreementExp
  refine MonadAttach.bind_congr_of_forall_mem_support p.setup fun ⟨u, t⟩ hut => ?_
  dsimp only
  rw [challengeSession_honestRelay_eq_runHonest l p hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 u t
    (ho u t hut) (p.rounds + 1)]
  simp only [bind_assoc, pure_bind]

/-- `honestRelay p (p.rounds + 1)` reproduces `HonestCompletionExp p`. -/
theorem honestRelay_reproduces_honestCompletionExp
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {K UK TK W : Type} (l : ProbCompLift m) (p : Scheme m K UK TK W)
    (hw : p.WellFormed) (ho : p.AtMostOneOpens) :
    relayScore l p (fun a b => a.isSome && b.isSome) = HonestCompletionExp p := by
  unfold relayScore HonestCompletionExp
  refine MonadAttach.bind_congr_of_forall_mem_support p.setup fun ⟨u, t⟩ hut => ?_
  dsimp only
  rw [challengeSession_honestRelay_eq_runHonest l p hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 u t
    (ho u t hut) (p.rounds + 1)]
  simp only [bind_assoc, pure_bind]

/-- `honestRelay p (p.rounds + 1)` reproduces `CorrectExp p`. -/
theorem honestRelay_reproduces_correctExp
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {K UK TK W : Type} [DecidableEq K] (l : ProbCompLift m) (p : Scheme m K UK TK W)
    (hw : p.WellFormed) (ho : p.AtMostOneOpens) :
    relayScore l p (fun a b => decide (a = none ∨ b = none ∨ a = b)) = CorrectExp p := by
  unfold relayScore CorrectExp
  refine MonadAttach.bind_congr_of_forall_mem_support p.setup fun ⟨u, t⟩ hut => ?_
  dsimp only
  rw [challengeSession_honestRelay_eq_runHonest l p hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 u t
    (ho u t hut) (p.rounds + 1)]
  simp only [bind_assoc, pure_bind]

/-- Sufficient structural condition for the T-speaks-last convention of Dodis and Fiore (2017,
Section 3):
1. on every `(u, t)` in the support of `p.setup`, `U` waits when `p.rounds` is odd and `T` waits
   when `p.rounds` is even;
2. `U` never completes while sending a protocol message (`.acceptAndSend _ _ true`).

This predicate is stronger than the paper's informal convention and is stated structurally on `p`
without quantifying over `challengeSession` or `honestRelay`. -/
def Scheme.TSpeaksLastHonest {m : Type → Type} [Monad m] [MonadAttach m]
    {K UK TK W : Type} (p : Scheme m K UK TK W) : Prop :=
  (∀ u t, (u, t) ∈ support p.setup →
    ∀ a ∈ support (p.U.init u), ∀ b ∈ support (p.T.init t),
      if p.rounds % 2 == 1 then a.opening = none else b.opening = none) ∧
  (∀ s w s' w', Party.StepResult.acceptAndSend s' w' true ∉ support (p.U.step s w))

/-- Under `U.OutputsOnlyAtCompletion` and `TSpeaksLastHonest`, every accepting run of
`honestRelay p (p.rounds + 1)` produces a ping-pong challenge transcript (`isPingPong = true`). -/
theorem honestRelay_isPingPong
    {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m] [LawfulMonadAttach m]
    {K UK TK W : Type} [DecidableEq W] (l : ProbCompLift m) (p : Scheme m K UK TK W)
    (hu : p.U.OutputsOnlyAtCompletion) (hl : p.TSpeaksLastHonest) :
    ∀ u t, (u, t) ∈ support p.setup →
      ∀ x ∈ support (challengeSession l (honestRelay p (p.rounds + 1)) u t),
        x.1.K0.isSome → isPingPong x.1 = true := by
  sorry

/-- On `ProbComp`, `honestRelay p (p.rounds + 1)` has advantage `0` against any scheme satisfying
`U.OutputsOnlyAtCompletion` and `TSpeaksLastHonest`. -/
theorem honestRelay_advantage_eq_zero
    {K UK TK W : Type} [DecidableEq W] [SampleableType K]
    {p : Scheme ProbComp K UK TK W}
    (hu : p.U.OutputsOnlyAtCompletion) (hl : p.TSpeaksLastHonest) :
    advantage ProbCompRuntime.probComp (honestRelay p (p.rounds + 1)) = 0 := by
  sorry

end AKE.UAKE

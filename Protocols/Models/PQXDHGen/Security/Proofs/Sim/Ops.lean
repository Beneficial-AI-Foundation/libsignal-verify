/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Env

/-!
# One step of the `uakeSim` oracle

Each operation of `AKE.UAKE.opImpl` on the scheme `uakeSim prm H`, for any monad `n` and any
hooks `H`, is a party computation followed by a pure update of the environment:
- `opImpl_openT_run`: Bob's initialization, then `openNext` appends the session;
- `opImpl_stepT_run`: on a session that exists and has no key, Bob's step, then `tNext`;
- `opImpl_revealT_run`: no party computation, `revealNext`;
- `opImpl_stepChallenge_run`: unless the challenge is done, Alice's step, then `chalNext`.

`bobOut` is Bob's output, a pure function of his state (`recipient_output`).

The updates commute with the environment maps of `EnvMap` (`chalNext_envMap`, `tNext_envMap`,
`openNext_envMap`, `revealNext_envMap`), provided the map of Bob's states keeps his output.

`flatImpl` is the flattened handler of a scheme over `StateT σ ProbComp`, whose state is the
environment paired with `σ`, and `plainImpl` the handler of a scheme over `ProbComp`.
`flatImpl_inr_run` and `plainImpl_inr_run` reduce them to `opImpl` on the operations of the
experiment.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace OpSteps

open EnvMap

variable {t : Types} {Msg C : Type} {η τ : Type}

/-- Bob's output on a state: his root key once he is done. -/
def bobOut : BobState t η τ → Option (Option t.Key)
  | .done _ _ _ bv _ => some (some bv.keys.root)
  | _ => none

theorem bobOut_mapB {η₂ τ₂ : Type} (fη : η → η₂) (fτ : τ → τ₂) (st : BobState t η τ) :
    bobOut (mapB fη fτ st) = bobOut st := by
  cases st <;> rfl

variable {n : Type → Type} [Monad n] [DecidableEq Msg] (prm : UParams t) (H : Hooks t Msg C η τ n)

theorem recipient_output (st : (uakeSim prm H).T.State) :
    (uakeSim prm H).T.output st = pure (bobOut (st : BobState t η τ)) := by
  cases (st : BobState t η τ) <;> rfl

/-- The answer and the environment after a step of the challenge session on `w`. -/
def chalNext (e : AKE.UAKE.Env (uakeSim prm H)) (w : UMsg t C) :
    AKE.UAKE.Party.StepResult (AliceState t Msg τ) (UMsg t C) →
      (UMsg t C ⊕ Unit) × AKE.UAKE.Env (uakeSim prm H)
  | .reject => (.inr (), e)
  | .acceptAndSend st' w' done =>
      let r₁ := AKE.UAKE.recordOne e.challenge.transcript w e.clock
      let r₂ := AKE.UAKE.recordOne r₁.1 w' r₁.2
      (.inl w', { e with clock := r₂.2, challenge := ⟨st', r₂.1⟩, challengeDone := done })
  | .complete st' =>
      let r₁ := AKE.UAKE.recordOne e.challenge.transcript w e.clock
      (.inr (), { e with clock := r₁.2, challenge := ⟨st', r₁.1⟩, challengeDone := true })

/-- The answer and the environment after a step of the session `sid` of Bob, in state `ts`. -/
def tNext (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H))
    (w : UMsg t C) :
    AKE.UAKE.Party.StepResult (BobState t η τ) (UMsg t C) →
      (UMsg t C ⊕ Unit) × AKE.UAKE.Env (uakeSim prm H)
  | .reject => (.inr (), e)
  | .acceptAndSend st' w' done =>
      let r₁ := AKE.UAKE.recordOne ts.transcript w e.clock
      let r₂ := AKE.UAKE.recordOne r₁.1 w' r₁.2
      let ts' : AKE.UAKE.TSession (uakeSim prm H) :=
        ⟨st', r₂.1, if done then bobOut st' else none, ts.revealed⟩
      (.inl w', { e with clock := r₂.2, tSessions := e.tSessions.set sid ts' })
  | .complete st' =>
      let r₁ := AKE.UAKE.recordOne ts.transcript w e.clock
      let ts' : AKE.UAKE.TSession (uakeSim prm H) := ⟨st', r₁.1, bobOut st', ts.revealed⟩
      (.inr (), { e with clock := r₁.2, tSessions := e.tSessions.set sid ts' })

/-- The answer and the environment after opening a session of Bob. -/
def openNext (e : AKE.UAKE.Env (uakeSim prm H))
    (r : AKE.UAKE.Party.InitResult (BobState t η τ) (UMsg t C)) :
    (ℕ × Option (UMsg t C)) × AKE.UAKE.Env (uakeSim prm H) :=
  let r₁ := AKE.UAKE.recordOpt ⟨[]⟩ r.opening e.clock
  let ts' : AKE.UAKE.TSession (uakeSim prm H) := ⟨r.state, r₁.1, none, false⟩
  ((e.tSessions.length, r.opening), { e with clock := r₁.2, tSessions := e.tSessions ++ [ts'] })

/-- The answer and the environment after a reveal query on the session `sid`. -/
def revealNext (e : AKE.UAKE.Env (uakeSim prm H)) (sid : ℕ) :
    Option t.Key × AKE.UAKE.Env (uakeSim prm H) :=
  match e.tSessions[sid]? with
  | none => (none, e)
  | some ts => match ts.key with
    | none => (none, e)
    | some key => (key, { e with tSessions := e.tSessions.set sid { ts with revealed := true } })

variable [LawfulMonad n]

theorem opImpl_stepChallenge_run (tk : BobLT t) (w : UMsg t C)
    (e : AKE.UAKE.Env (uakeSim prm H)) :
    (AKE.UAKE.opImpl (uakeSim prm H) tk (.stepChallenge w)).run e =
      if e.challengeDone then pure (.inr (), e)
      else (initiator prm H).step e.challenge.state w >>= fun r => pure (chalNext prm H e w r) := by
  simp only [AKE.UAKE.opImpl, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rfl
  · simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      bind_assoc, pure_bind]
    congr 1
    funext r
    cases r <;> simp [chalNext, StateT.run_set] <;> rfl

theorem opImpl_stepT_run (tk : BobLT t) (sid : ℕ) (w : UMsg t C)
    (e : AKE.UAKE.Env (uakeSim prm H)) :
    (AKE.UAKE.opImpl (uakeSim prm H) tk (.stepT sid w)).run e =
      match e.tSessions[sid]? with
      | none => pure (.inr (), e)
      | some ts => match ts.key with
        | some _ => pure (.inr (), e)
        | none =>
          (recipient prm H).step ts.state w >>= fun r => pure (tNext prm H e sid ts w r) := by
  simp only [AKE.UAKE.opImpl, StateT.run_bind, StateT.run_get, pure_bind]
  rcases h : e.tSessions[sid]? with _ | ts
  · rfl
  rcases h2 : ts.key with _ | k
  · simp only [h2, StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      bind_assoc, pure_bind]
    congr 1
    funext r
    cases r with
    | reject => rfl
    | acceptAndSend st' w' done =>
      cases done <;> simp [tNext, StateT.run_set, recipient_output] <;> rfl
    | complete st' => simp [tNext, StateT.run_set, recipient_output]; rfl
  · simp only [h2]; rfl

theorem opImpl_openT_run (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H)) :
    (AKE.UAKE.opImpl (uakeSim prm H) tk .openT).run e =
      (recipient prm H).init tk >>= fun r => pure (openNext prm H e r) := by
  simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
    StateT.run_lift, bind_assoc, pure_bind]
  congr 1
  funext r
  simp [openNext, StateT.run_set]; rfl

theorem opImpl_revealT_run (tk : BobLT t) (sid : ℕ) (e : AKE.UAKE.Env (uakeSim prm H)) :
    (AKE.UAKE.opImpl (uakeSim prm H) tk (.revealT sid)).run e =
      pure (revealNext prm H e sid) := by
  simp only [AKE.UAKE.opImpl, StateT.run_bind, StateT.run_get, pure_bind, revealNext]
  rcases h : e.tSessions[sid]? with _ | ts
  · rfl
  rcases h2 : ts.key with _ | k
  · simp only [h2]; rfl
  · simp [h2, StateT.run_set]; rfl

section Commute

variable {prm}
variable {η₁ τ₁ η₂ τ₂ : Type} {n₁ n₂ : Type → Type} [Monad n₁] [Monad n₂]
  {H₁ : Hooks t Msg C η₁ τ₁ n₁} {H₂ : Hooks t Msg C η₂ τ₂ n₂}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)

theorem chalNext_envMap (e : AKE.UAKE.Env (uakeSim prm H₁)) (w : UMsg t C)
    (r : AKE.UAKE.Party.StepResult (AliceState t Msg τ₁) (UMsg t C)) :
    Prod.map id (envMap (H₂ := H₂) fA fB) (chalNext prm H₁ e w r) =
      chalNext prm H₂ (envMap fA fB e) w (mapR fA r) := by
  cases r <;> rfl

theorem tNext_envMap (hout : ∀ st, bobOut (fB st) = bobOut st)
    (e : AKE.UAKE.Env (uakeSim prm H₁)) (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁))
    (w : UMsg t C) (r : AKE.UAKE.Party.StepResult (BobState t η₁ τ₁) (UMsg t C)) :
    Prod.map id (envMap (H₂ := H₂) fA fB) (tNext prm H₁ e sid ts w r) =
      tNext prm H₂ (envMap fA fB e) sid (tsMap fB ts) w (mapR fB r) := by
  cases r with
  | reject => rfl
  | acceptAndSend st w' d =>
    simp only [tNext, Prod.map, id, envMap, List.map_set, mapR, tsMap, hout]
  | complete st =>
    simp only [tNext, Prod.map, id, envMap, List.map_set, mapR, tsMap, hout]

theorem openNext_envMap (e : AKE.UAKE.Env (uakeSim prm H₁))
    (r : AKE.UAKE.Party.InitResult (BobState t η₁ τ₁) (UMsg t C)) :
    Prod.map id (envMap (H₂ := H₂) fA fB) (openNext prm H₁ e r) =
      openNext prm H₂ (envMap fA fB e) (mapI fB r) := by
  cases r <;> simp [openNext, envMap, mapI, tsMap]

theorem revealNext_envMap (e : AKE.UAKE.Env (uakeSim prm H₁)) (sid : ℕ) :
    Prod.map id (envMap (H₂ := H₂) fA fB) (revealNext prm H₁ e sid) =
      revealNext prm H₂ (envMap fA fB e) sid := by
  simp only [revealNext, envMap, List.getElem?_map]
  rcases h : e.tSessions[sid]? with _ | ts
  · rfl
  · rcases h2 : ts.key with _ | k
    · simp [h2, tsMap, envMap]
    · simp [h2, tsMap, List.map_set, envMap]

end Commute

section Handlers

variable {prm}
variable {σ : Type}

/-- The flattened handler of a scheme over `StateT σ ProbComp`: its state is the environment
paired with `σ`. -/
noncomputable abbrev flatImpl (H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeSim prm H) × σ) ProbComp) :=
  (AKE.UAKE.oracleImpl (ProbCompLift.ofMonadLift (StateT σ ProbComp)) (uakeSim prm H)
    tk).flattenStateT

/-- The handler of a scheme over `ProbComp`. -/
noncomputable abbrev plainImpl (H : Hooks t Msg C η τ ProbComp) (tk : BobLT t) :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C))
      (StateT (AKE.UAKE.Env (uakeSim prm H)) ProbComp) :=
  AKE.UAKE.oracleImpl ProbCompRuntime.probComp.toProbCompLift (uakeSim prm H) tk

theorem flatImpl_inr_run (H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t)
    (op : AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ) :
    ((flatImpl H tk) (Sum.inr op)).run (e, s) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        ((AKE.UAKE.opImpl (uakeSim prm H) tk op).run e).run s := rfl

theorem plainImpl_inr_run (H : Hooks t Msg C η τ ProbComp) (tk : BobLT t)
    (op : AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H)) :
    ((plainImpl H tk) (Sum.inr op)).run e = (AKE.UAKE.opImpl (uakeSim prm H) tk op).run e := rfl

theorem flatImpl_inl_run (H : Hooks t Msg C η τ (StateT σ ProbComp)) (tk : BobLT t) (u : ℕ)
    (e : AKE.UAKE.Env (uakeSim prm H)) (s : σ) :
    ((flatImpl H tk) (Sum.inl u)).run (e, s) =
      (fun a => (a, (e, s))) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (((StateT.lift (StateT.lift (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)) :
      StateT (AKE.UAKE.Env (uakeSim prm H)) (StateT σ ProbComp) _).run e).run s) = _
  simp [StateT.run_lift]

theorem plainImpl_inl_run (H : Hooks t Msg C η τ ProbComp) (tk : BobLT t) (u : ℕ)
    (e : AKE.UAKE.Env (uakeSim prm H)) :
    ((plainImpl H tk) (Sum.inl u)).run e =
      (fun a => (a, e)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := by
  change ((StateT.lift (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) :
    StateT (AKE.UAKE.Env (uakeSim prm H)) ProbComp _).run e) = _
  simp [StateT.run_lift]

end Handlers

end OpSteps

end Protocols.Models.PQXDHGen.UAKE

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.Sim.Flatten

/-!
# Per-operation query bounds of the reductions

Each reduction of `Reductions.lean` runs `uakeSim prm H` with hooks `H` over
`StateT (RedState t) (OracleComp (unifSpec + S))`. `HookBound H q c` bounds the queries in `q`
that each hook makes by the costs `c`. `opBound` turns these bounds into a bound for each
operation of the experiment's handler, for every hooks: `openT` calls the session hook,
`stepT` calls Bob's three hooks, and `stepChallenge` calls Alice's three hooks. After the
challenge stage `challengeDone` holds, every operation keeps it (`challengeDone_pres`), and a
`stepChallenge` query then calls no hook (`opBound_done`).

`chStage_bound` and `poStage_bound` bound the two stages with `Flatten.stage_bound`, and
`simRun_bound` and `simChallenge_bound` add them up. For each reduction, the hook bounds are
proved by unfolding the hooks (`hookBound_*`), and the theorems `*_within_aux` restate the
query-bound theorems of `QueryBounds.lean`.

The bound `1` on the encryption queries of `aeRed₆` uses a credit instead of a cost per
operation: Alice encrypts with the game's oracle only on her step from `start` to `sent`, so
the credit `[Alice in start]` pays for it (`aeRed₆_enc_credit`).
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace QueryBoundsSteps

open Flatten

variable {ιS : Type} {S : OracleSpec.{0, 0} ιS} {ρ α : Type}
variable {q : ℕ ⊕ ιS → Prop} [DecidablePred q]
variable {t : Types} {Msg C η τ : Type}

/-- The query costs of the seven hooks other than the setup. -/
structure HookCosts where
  /-- The cost of `openT`. -/
  openT : ℕ
  /-- The cost of `bobKeys`. -/
  bobKeys : ℕ
  /-- The cost of `bobDec`. -/
  bobDec : ℕ
  /-- The cost of `bobEnc`. -/
  bobEnc : ℕ
  /-- The cost of `alice`. -/
  alice : ℕ
  /-- The cost of `aliceEnc`. -/
  aliceEnc : ℕ
  /-- The cost of `aliceDec`. -/
  aliceDec : ℕ

/-- Each hook of `H` makes at most its cost in `c` of queries in `q`, from every state. -/
def HookBound (H : Hooks t Msg C η τ (StateT ρ (OracleComp (unifSpec + S))))
    (q : ℕ ⊕ ιS → Prop) [DecidablePred q] (c : HookCosts) : Prop :=
  (∀ tk, SBound (H.openT tk) q c.openT) ∧
  (∀ tk s h w, SBound (H.bobKeys tk s h w) q c.bobKeys) ∧
  (∀ g k ad x, SBound (H.bobDec g k ad x) q c.bobDec) ∧
  (∀ g k ad m, SBound (H.bobEnc g k ad m) q c.bobEnc) ∧
  (∀ uk B, SBound (H.alice uk B) q c.alice) ∧
  (∀ g k ad m, SBound (H.aliceEnc g k ad m) q c.aliceEnc) ∧
  (∀ g k ad x, SBound (H.aliceDec g k ad x) q c.aliceDec)

/-- The cost of one operation of the experiment's handler in the challenge stage. -/
def opCost {W : Type} (c : HookCosts) : ℕ ⊕ AKE.UAKE.Op W → ℕ
  | .inl _ => 0
  | .inr .openT => c.openT
  | .inr (.stepT _ _) => c.bobKeys + c.bobDec + c.bobEnc
  | .inr (.revealT _) => 0
  | .inr (.stepChallenge _) => c.alice + c.aliceEnc + c.aliceDec

/-- The cost of one operation once `challengeDone` holds: a `stepChallenge` query is free. -/
def opCostPo {W : Type} (c : HookCosts) : ℕ ⊕ AKE.UAKE.Op W → ℕ
  | .inr (.stepChallenge _) => 0
  | i => opCost c i

/-- Proves a bound `SBound x q k` for a hook body `x` built from binds, branches, state
operations, lifted draws (with `hq`, no query of `q` is uniform) and single queries. -/
macro "hook_bound" hq:term : tactic => `(tactic| repeat' (first
  | with_reducible exact SBound.mono (SBound.liftProb $hq _) (Nat.zero_le _)
  | ((with_reducible refine SBound.oneQuery_le _ ?_); simp; done)
  | with_reducible refine SBound.bind_zero (SBound.liftProb $hq _) (fun _ => ?_)
  | with_reducible refine SBound.bind_zero SBound.get (fun _ => ?_)
  | with_reducible refine SBound.bind_zero (SBound.modify _) (fun _ => ?_)
  | with_reducible refine SBound.bind_zero (SBound.set _) (fun _ => ?_)
  | ((with_reducible refine SBound.bind_oneQuery ?hk (fun _ => ?_)); case hk => simp)
  | with_reducible apply SBound.ite
  | with_reducible_and_instances exact SBound.pure _ _
  | split
  | (beta_reduce; split)
  | simp only [bind_assoc, pure_bind]
  | (exfalso; contradiction)))

section Party

variable [DecidableEq Msg] (prm : UParams t)
  (H : Hooks t Msg C η τ (StateT ρ (OracleComp (unifSpec + S)))) (c : HookCosts)

/-- Bob's initialization makes at most `c.openT` queries in `q`. -/
theorem sbound_T_init (hH : HookBound H q c) (tk : BobLT t) :
    SBound ((uakeSim prm H).T.init tk) q c.openT := by
  obtain ⟨hO, -⟩ := hH
  simp only [uakeSim, recipient]
  split
  · exact SBound.pure _ _
  · refine SBound.bind (hO _) (fun _ => ?_) (le_refl _)
    split <;> exact SBound.pure _ _

/-- Bob's step makes at most `c.bobKeys + c.bobDec + c.bobEnc` queries in `q`. -/
theorem sbound_T_step (hH : HookBound H q c) (st : BobState t η τ) (w : UMsg t C) :
    SBound ((uakeSim prm H).T.step st w) q (c.bobKeys + c.bobDec + c.bobEnc) := by
  obtain ⟨-, hK, hBD, hBE, -⟩ := hH
  simp only [uakeSim, recipient]
  split
  · refine SBound.bind (hK _ _ _ _) (fun _ => ?_) (by omega)
    split
    · exact SBound.pure _ _
    · refine SBound.bind (hBD _ _ _ _) (fun _ => ?_) (by omega)
      split
      · exact SBound.pure _ _
      · exact SBound.bind (hBE _ _ _ _) (fun _ => SBound.pure _ _) (by omega)
  · exact SBound.pure _ _

/-- Alice's step makes at most `c.alice + c.aliceEnc + c.aliceDec` queries in `q`. -/
theorem sbound_U_step (hH : HookBound H q c) (st : AliceState t Msg τ) (w : UMsg t C) :
    SBound ((uakeSim prm H).U.step st w) q (c.alice + c.aliceEnc + c.aliceDec) := by
  obtain ⟨-, -, -, -, hA, hAE, hAD⟩ := hH
  simp only [uakeSim, initiator]
  split
  · refine SBound.bind (hA _ _) (fun _ => ?_) (by omega)
    split
    · exact SBound.pure _ _
    · exact SBound.bind (hAE _ _ _ _) (fun _ => SBound.pure _ _) (by omega)
  · refine SBound.bind (hAD _ _ _ _) (fun _ => ?_) (by omega)
    split <;> exact SBound.pure _ _
  · exact SBound.pure _ _

/-- Bob's output makes no query. -/
theorem sbound_T_output (st : BobState t η τ) : SBound ((uakeSim prm H).T.output st) q 0 := by
  simp only [uakeSim, recipient]
  split <;> exact SBound.pure _ _

/-- Alice's output makes no query. -/
theorem sbound_U_output (st : AliceState t Msg τ) :
    SBound ((uakeSim prm H).U.output st) q 0 := by
  simp only [uakeSim, initiator]
  split <;> exact SBound.pure _ _

/-- Alice's initialization makes no query. -/
theorem sbound_U_init (uk : AliceLT t Msg) : SBound ((uakeSim prm H).U.init uk) q 0 := by
  simp only [uakeSim, initiator]
  exact SBound.pure _ _

variable (lift : ProbCompLift (StateT ρ (OracleComp (unifSpec + S))))

/-- **Per-operation bound.** Each operation of the experiment's handler over `uakeSim prm H`
makes at most `opCost c i` queries in `q`, from every environment. -/
theorem opBound (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) (tk : BobLT t) (i : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) :
    EBound ((AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) i) q (opCost c i) := by
  rcases i with n | _ | ⟨sid, w⟩ | sid | w <;>
    simp only [AKE.UAKE.oracleImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, opCost]
  · exact EBound.lift (hlift _)
  all_goals simp only [AKE.UAKE.opImpl]
  all_goals
    have hTi := sbound_T_init prm H c hH
    have hTs := sbound_T_step prm H c hH
    have hUs := sbound_U_step prm H c hH
    have hTo := sbound_T_output (q := q) prm H
    repeat' (first
      | with_reducible refine EBound.bind_zero EBound.get (fun _ => ?_)
      | with_reducible refine EBound.bind_zero (EBound.set _) (fun _ => ?_)
      | with_reducible refine EBound.bind_zero (EBound.pure _ 0) (fun _ => ?_)
      | with_reducible refine EBound.bind (EBound.lift (hTi _)) (fun _ => ?_) (by omega)
      | with_reducible refine EBound.bind (EBound.lift (hTs _ _)) (fun _ => ?_) (by omega)
      | with_reducible refine EBound.bind (EBound.lift (hUs _ _)) (fun _ => ?_) (by omega)
      | with_reducible refine EBound.bind (EBound.lift (hTo _)) (fun _ => ?_) (by omega)
      | with_reducible apply EBound.ite
      | split
      | exact EBound.pure _ _)

/-- Every operation keeps `challengeDone`. -/
theorem challengeDone_pres (tk : BobLT t) (i : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm H)) (he : e.challengeDone = true) :
    EPresAt (fun e : AKE.UAKE.Env (uakeSim prm H) => e.challengeDone = true) e
      ((AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) i) := by
  rcases i with n | _ | ⟨sid, w⟩ | sid | w <;>
    simp only [AKE.UAKE.oracleImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  · exact EPresAt.lift (inv := fun e : AKE.UAKE.Env (uakeSim prm H) => e.challengeDone = true)
      he _
  all_goals simp only [AKE.UAKE.opImpl]
  all_goals repeat' (first
    | with_reducible refine EPresAt.get_bind ?_
    | with_reducible refine EPresAt.set_bind ?_
    | with_reducible refine EPresAt.lift_bind (fun _ => ?_)
    | split
    | simp only [pure_bind]
    | refine EPresAt.pure ?_ _)
  all_goals exact he

/-- Once `challengeDone` holds, each operation makes at most `opCostPo c i` queries in `q`. -/
theorem opBound_done (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) (tk : BobLT t) (i : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (e : AKE.UAKE.Env (uakeSim prm H)) (he : e.challengeDone = true) :
    SBound (((AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) i).run e) q (opCostPo c i) := by
  rcases i with n | _ | ⟨sid, w⟩ | sid | w
  · exact opBound prm H c lift hlift hH tk _ e
  · exact opBound prm H c lift hlift hH tk _ e
  · exact opBound prm H c lift hlift hH tk _ e
  · exact opBound prm H c lift hlift hH tk _ e
  · simp only [AKE.UAKE.oracleImpl, QueryImpl.add_apply_inr, AKE.UAKE.opImpl, opCostPo,
      StateT.run_bind, StateT.run_get, pure_bind, he, ite_true]
    exact SBound.pure _ _

variable {A' : AKE.UAKE.Adversary (uakeSim prm H)}

/-- The challenge stage makes at most `n` queries in `q` when the adversary makes at most `n`
queries in `p` and each operation costs at most `[p i]`. -/
theorem chStage_bound (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) {p : ℕ ⊕ AKE.UAKE.Op (UMsg t C) → Prop} [DecidablePred p]
    (hp : ∀ i, opCost c i ≤ if p i then 1 else 0) (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (n : ℕ)
    (h : oa.IsQueryBoundP p n) (e : AKE.UAKE.Env (uakeSim prm H)) :
    SBound ((simulateQ (AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) oa).run e) q n :=
  stage_bound _ (fun _ => True) (opCost c) (fun _ _ _ _ _ _ => trivial)
    (fun i e _ => opBound prm H c lift hlift hH tk i e) hp oa n h e trivial

/-- The key-distinguishing stage, from an environment with `challengeDone`, makes at most `n`
queries in `q` when the adversary makes at most `n` queries in `p` and each operation costs at
most `[p i]` once `challengeDone` holds. -/
theorem poStage_bound (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) {p : ℕ ⊕ AKE.UAKE.Op (UMsg t C) → Prop} [DecidablePred p]
    (hp : ∀ i, opCostPo c i ≤ if p i then 1 else 0) (tk : BobLT t)
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α) (n : ℕ)
    (h : oa.IsQueryBoundP p n) (e : AKE.UAKE.Env (uakeSim prm H)) (he : e.challengeDone = true) :
    SBound ((simulateQ (AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) oa).run e) q n :=
  stage_bound _ (fun e => e.challengeDone = true) (opCostPo c)
    (fun i e he => challengeDone_pres prm H lift tk i e he)
    (fun i e he => opBound_done prm H c lift hlift hH tk i e he) hp oa n h e he

/-- `simRun` over `uakeSim prm H` makes at most `nch + npo` queries in `q`, when the adversary's
challenge stage makes at most `nch` queries in `pch`, its key-distinguishing stage at most `npo`
queries in `ppo`, and each operation costs at most one query of the matching predicate. -/
theorem simRun_bound [SampleableType t.Key] (hsetup : SBound H.setup q 0)
    (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) (A' : AKE.UAKE.Adversary (uakeSim prm H))
    {pch ppo : ℕ ⊕ AKE.UAKE.Op (UMsg t C) → Prop} [DecidablePred pch] [DecidablePred ppo]
    (hpch : ∀ i, opCost c i ≤ if pch i then 1 else 0)
    (hppo : ∀ i, opCostPo c i ≤ if ppo i then 1 else 0) (nch npo : ℕ)
    (hch : ∀ uk w, (A'.challenge uk w).IsQueryBoundP pch nch)
    (hpo : ∀ st k, (A'.post st k).IsQueryBoundP ppo npo) :
    SBound (simRun lift A') q (nch + npo) :=
  simRun_sbound lift A' nch npo hsetup hlift (sbound_U_init prm H) (sbound_U_output prm H)
    (fun tk uk w e => chStage_bound prm H c lift hlift hH hpch tk _ nch (hch uk w) e)
    (fun tk st k e he => poStage_bound prm H c lift hlift hH hppo tk _ npo (hpo st k) e he)

/-- `simChallenge` over `uakeSim prm H` makes at most `nch` queries in `q`, when the
adversary's challenge stage makes at most `nch` queries in `pch` and each operation costs at
most `[pch i]`. -/
theorem simChallenge_bound (hsetup : SBound H.setup q 0)
    (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hH : HookBound H q c) (A' : AKE.UAKE.Adversary (uakeSim prm H))
    {pch : ℕ ⊕ AKE.UAKE.Op (UMsg t C) → Prop} [DecidablePred pch]
    (hpch : ∀ i, opCost c i ≤ if pch i then 1 else 0) (nch : ℕ)
    (hch : ∀ uk w, (A'.challenge uk w).IsQueryBoundP pch nch) :
    SBound (simChallenge lift A') q nch :=
  simChallenge_sbound lift A' nch hsetup (sbound_U_init prm H) (sbound_U_output prm H)
    (fun tk uk w e => chStage_bound prm H c lift hlift hH hpch tk _ nch (hch uk w) e)

/-- The credit after a step of Alice from `st`: unchanged on a rejection, else the credit of
her new state. -/
def stepCredit {σ W : Type} (Φs : σ → ℕ) (st : σ) : AKE.UAKE.Party.StepResult σ W → ℕ
  | .reject => Φs st
  | .acceptAndSend st' _ _ => Φs st'
  | .complete st' => Φs st'

/-- **Per-operation credit.** If Bob's steps make no query in `q` and each step of Alice, from
`st`, is paid by the credit `Φs st` and leaves the credit `stepCredit Φs st` of its result, then
every operation, followed by a continuation, satisfies the credit condition for the credit
`Φs` of Alice's state. -/
theorem opCred (hlift : ∀ {γ : Type} (x : ProbComp γ), SBound (lift.liftProbComp x) q 0)
    (hTi : ∀ tk, SBound ((uakeSim prm H).T.init tk) q 0)
    (hTs : ∀ st w, SBound ((uakeSim prm H).T.step st w) q 0)
    (Φs : AliceState t Msg τ → ℕ)
    (hU : ∀ st w, SCred q (stepCredit Φs st) (Φs st) ((uakeSim prm H).U.step st w))
    (tk : BobLT t) (i : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H)) :
    ECred q (fun e : AKE.UAKE.Env (uakeSim prm H) => Φs e.challenge.state)
      (Φs e.challenge.state) e ((AKE.UAKE.oracleImpl lift (uakeSim prm H) tk) i) := by
  have hTo := sbound_T_output (q := q) prm H
  rcases i with n | _ | ⟨sid, w⟩ | sid | w <;>
    simp only [AKE.UAKE.oracleImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  · exact ECred.lift (hlift _) le_rfl
  all_goals simp only [AKE.UAKE.opImpl]
  all_goals repeat' (first
    | with_reducible refine ECred.get_bind ?_
    | with_reducible refine ECred.set_bind ?_
    | with_reducible refine ECred.lift_bind_zero (hTi _) (fun _ => ?_)
    | with_reducible refine ECred.lift_bind_zero (hTs _ _) (fun _ => ?_)
    | with_reducible refine ECred.lift_bind_zero (hTo _) (fun _ => ?_)
    | with_reducible refine ECred.lift_bind (hU _ _) (fun _ => ?_)
    | split
    | simp only [pure_bind]
    | refine ECred.pure _ ?_)
  all_goals exact le_rfl

end Party

/-- A computation makes no query of a predicate that holds of no index. -/
theorem isQueryBoundP_false {ιA : Type} {specA : OracleSpec.{0, 0} ιA}
    (oa : OracleComp specA α) : oa.IsQueryBoundP (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ a 0
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl id, fun u => by simp [ih u]⟩

/-- A bind whose first part makes no query in `q`. -/
theorem isQueryBoundP_bind_zero {β : Type} {oa : OracleComp (unifSpec + S) α}
    {f : α → OracleComp (unifSpec + S) β} {k : ℕ} (h : oa.IsQueryBoundP q 0)
    (hf : ∀ a, (f a).IsQueryBoundP q k) : (oa >>= f).IsQueryBoundP q k :=
  (isQueryBoundP_bind h fun a _ => hf a).mono (by omega)

/-- A lifted draw makes no query in `q` when `q` holds of no uniform-sampling query. -/
theorem isQueryBoundP_liftM_zero (hq : ∀ i, ¬ q (Sum.inl i)) (y : ProbComp α) :
    (liftM y : OracleComp (unifSpec + S) α).IsQueryBoundP q 0 :=
  (isQueryBoundP_liftComp_inr_zero S y).of_imp fun i hi => by
    cases i with
    | inl i => exact absurd hi (hq i)
    | inr i => rfl

/-- A query of index `i` followed by `f`. -/
theorem isQueryBoundP_query_bind_le {β : Type} (i : ℕ ⊕ ιS)
    {f : (unifSpec + S).Range i → OracleComp (unifSpec + S) β} {k : ℕ}
    (hk : (if q i then 1 else 0) ≤ k) (hf : ∀ u, (f u).IsQueryBoundP q (k - if q i then 1 else 0)) :
    (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i >>= f).IsQueryBoundP q k :=
  (isQueryBoundP_bind (n := if q i then 1 else 0) (by
    change (liftM (OracleSpec.query (spec := unifSpec + S) i) :
      OracleComp (unifSpec + S) _).IsQueryBoundP q _
    rw [isQueryBoundP_query_iff]; by_cases h : q i <;> simp [h]) fun u _ => hf u).mono
    (by omega)

/-- A query in `q` followed by `f` spends one unit of the bound. -/
theorem isQueryBoundP_query_bind_pos {β : Type} {i : ℕ ⊕ ιS}
    {f : (unifSpec + S).Range i → OracleComp (unifSpec + S) β} {k : ℕ} (hi : q i) (hk : 1 ≤ k)
    (hf : ∀ u, (f u).IsQueryBoundP q (k - 1)) :
    (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i >>= f).IsQueryBoundP q k :=
  isQueryBoundP_query_bind_le i (by simp [hi, hk]) (by simpa [hi] using hf)

/-- A query outside `q` followed by `f` spends nothing. -/
theorem isQueryBoundP_query_bind_neg {β : Type} {i : ℕ ⊕ ιS}
    {f : (unifSpec + S).Range i → OracleComp (unifSpec + S) β} {k : ℕ} (hi : ¬ q i)
    (hf : ∀ u, (f u).IsQueryBoundP q k) :
    (query (m := OracleComp (unifSpec + S)) (spec := unifSpec + S) i >>= f).IsQueryBoundP q k :=
  isQueryBoundP_query_bind_le i (by simp [hi]) (by simpa [hi] using hf)

/-- Proves a bound for the body of a reduction from the bound `h` of its run of the
experiment: lifted draws make no query in `q`. -/
macro "red_bound" hq:term "," h:term : tactic => `(tactic| repeat' (first
  | exact isQueryBoundP_pure _ _ _
  | refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_zero $hq _) (fun _ => ?_)
  | refine (isQueryBoundP_bind (m := 0) ($h _) (fun _ _ => ?_)).mono (by omega)
  | (refine isQueryBoundP_query_bind_neg ?hi (fun _ => ?_); case hi => simp)
  | (refine isQueryBoundP_query_bind_pos ?hi ?hk (fun _ => ?_); case hi => simp
     case hk => omega)
  | split
  | simp only [bind_assoc, pure_bind]))

/-- Splits `HookBound` into its seven hook bounds. -/
macro "hook_split" : tactic => `(tactic|
  refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩)

variable [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]

section Sig

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
  (uk : AliceLT t Msg) (tk : BobLT t)

/-- The signing queries of one `openT` call of `sigRed`: one for a one-time key, none for a
last-resort key. -/
def signCost : PrekeyKind → ℕ
  | .oneTime => 1
  | .lastResort => 0

/-- In the hooks of `sigRed`, only `openT` signs, once for a one-time key. -/
theorem hookBound_sig_sign :
    HookBound (sigHooks o ae prm msg hasOPK kind notion uk tk)
      (· matches Sum.inr (Sum.inl _)) ⟨signCost kind, 0, 0, 0, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.Bytes ⊕ t.Pub)) matches Sum.inr (Sum.inl _)) := by simp
  hook_split <;> simp only [sigHooks, signQ, agreeQ] <;> cases kind <;>
    (try simp only [signCost]) <;> hook_bound hq

/-- In the hooks of `sigRed`, only Bob's key hook queries the agreement oracle, at most once. -/
theorem hookBound_sig_agree :
    HookBound (sigHooks o ae prm msg hasOPK kind notion uk tk)
      (· matches Sum.inr (Sum.inr _)) ⟨0, 1, 0, 0, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.Bytes ⊕ t.Pub)) matches Sum.inr (Sum.inr _)) := by simp
  hook_split <;> simp only [sigHooks, signQ, agreeQ] <;> hook_bound hq

/-- The signing bound of `sigRed`: the signed prekey, the last-resort key, and one signature
per opening of a one-time key in the challenge stage. -/
theorem sigRed_within_sign (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + mult kind β) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.Bytes ⊕ t.Pub)) matches Sum.inr (Sum.inl _)) := by simp
  cases kind
  · simp only [sigRed, mult]
    red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
        (hookBound_sig_sign o ae prm msg hasOPK .oneTime notion _ _)
        ⟨A.State, A.challenge, A.post⟩ (pch := AKE.UAKE.IsOpenQuery)
        (by rintro (_ | _ | _ | _ | _) <;> simp [opCost, signCost])
        _ (fun uk w => (hβ.1 uk w).1))
  · simp only [sigRed, mult]
    red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
        (hookBound_sig_sign o ae prm msg hasOPK .lastResort notion _ _)
        ⟨A.State, A.challenge, A.post⟩ (pch := fun _ => False)
        (by rintro (_ | _ | _ | _ | _) <;> simp [opCost, signCost])
        0 (fun uk w => isQueryBoundP_false _))

/-- The agreement bound of `sigRed`: one agreement query per `stepT` query. -/
theorem sigRed_within_agree (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.Pub) :
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.steps := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.Bytes ⊕ t.Pub)) matches Sum.inr (Sum.inr _)) := by simp
  cases kind <;> simp only [sigRed] <;>
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_sig_agree o ae prm msg hasOPK _ notion _ _)
      ⟨A.State, A.challenge, A.post⟩ (pch := AKE.UAKE.IsStepQuery)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.1))

end Sig

section ODH

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (uk : AliceLT t Msg)
  (tk : BobLT t)

/-- In the hooks of the `GenODH` reductions, only Alice's hook queries the challenge oracle, at
most once. -/
theorem hookBound_odh_chal :
    HookBound (odhHooks o ae prm msg hasOPK kind uk tk)
      (· matches Sum.inr (Sum.inr _)) ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inr _)) := by simp
  refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
  simp only [odhHooks, odhDeriveQ, odhChalQ] <;> hook_bound hq

/-- In the hooks of the `GenODH` reductions, only Bob's key hook queries the derivation oracle, at
most once. -/
theorem hookBound_odh_der :
    HookBound (odhHooks o ae prm msg hasOPK kind uk tk)
      (· matches Sum.inr (Sum.inl _)) ⟨0, 1, 0, 0, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inl _)) := by simp
  refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
  simp only [odhHooks, odhDeriveQ, odhChalQ] <;> hook_bound hq

/-- The challenge bound of `odhRed₆`: the challenge stage makes at most one challenge query per
`stepChallenge` query of the adversary, and the key-distinguishing stage none. -/
theorem odhRed₆_within_chal (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inr _)) := by simp
  have hsim : ∀ uk tk, SBound
      (simRun (proto := uakeSim prm (odhHooks o ae prm msg hasOPK kind uk tk))
      (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GODHSpec t))) :=
        instMonadLiftTOfMonadLift ProbComp (OracleComp (GODHSpec t)) _
      ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GODHSpec t))))
      ⟨A.State, A.challenge, A.post⟩) (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
    intro uk tk
    have := simRun_bound prm _ ⟨0, 0, 0, 0, 1, 0, 0⟩ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_odh_chal o ae prm msg hasOPK kind uk tk) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsChallengeQuery) (ppo := fun _ => False)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      β.ch.challenges 0 (fun uk w => (hβ.1 uk w).2.2.1) (fun st k => isQueryBoundP_false _)
    simpa using this
  simp only [odhRed₆]
  red_bound hq, hsim _ _

/-- The derivation bound of `odhRed₆`: one derivation query per `stepT` query of either stage. -/
theorem odhRed₆_within_der (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inl _)) := by simp
  simp only [odhRed₆]
  red_bound hq, (simRun_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_odh_der o ae prm msg hasOPK kind _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsStepQuery) (ppo := AKE.UAKE.IsStepQuery)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      _ _ (fun uk w => (hβ.1 uk w).2.1) (fun st k => (hβ.2 st k).2.1))

/-- The derivation bound of `odhRed₅`: one derivation query per `stepT` query. -/
theorem odhRed₅_within_der (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inl _)) := by simp
  simp only [odhRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_odh_der o ae prm msg hasOPK kind _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsStepQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.1))

/-- The challenge bound of `odhRed₅`: one challenge query per `stepChallenge` query. -/
theorem odhRed₅_within_chal (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (GTemplate t ⊕ GChallenge t)) matches
    Sum.inr (Sum.inr _)) := by simp
  simp only [odhRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_odh_chal o ae prm msg hasOPK kind _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsChallengeQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.2.1))

end ODH

section CCA

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (pkS : t.PK) (skS : t.SK)
  (slot : ℕ) (uk : AliceLT t Msg) (tk : BobLT t)

/-- In the hooks of the `GenINDCCA` reductions, only Bob's key hook queries the decapsulation
oracle, at most once. -/
theorem hookBound_cca_dec :
    HookBound (ccaHooks o ae prm msg hasOPK kind pkS skS slot uk tk)
      (· matches Sum.inr (Sum.inl _)) ⟨0, 1, 0, 0, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inl _)) := by simp
  hook_split <;> simp only [ccaHooks, ccaDecQ, ccaChalQ, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- In the hooks of the `GenINDCCA` reductions, only Alice's hook queries the challenge oracle, at
most once. -/
theorem hookBound_cca_chal :
    HookBound (ccaHooks o ae prm msg hasOPK kind pkS skS slot uk tk)
      (· matches Sum.inr (Sum.inr _)) ⟨0, 0, 0, 0, 1, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inr _)) := by simp
  hook_split <;> simp only [ccaHooks, ccaDecQ, ccaChalQ, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- The decapsulation bound of `ccaRed₅`: one query per `stepT` query. -/
theorem ccaRed₅_within_dec (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inl _)) := by simp
  simp only [ccaRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_cca_dec o ae prm msg hasOPK kind _ _ _ _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsStepQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.1))

/-- The challenge bound of `ccaRed₅`: one query per `stepChallenge` query. -/
theorem ccaRed₅_within_chal (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inr _)) := by simp
  simp only [ccaRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_cca_chal o ae prm msg hasOPK kind _ _ _ _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsChallengeQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.2.1))

/-- The decapsulation bound of `ccaRed₆`: one query per `stepT` query of either stage. -/
theorem ccaRed₆_within_dec (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inl _)) := by simp
  simp only [ccaRed₆]
  red_bound hq, (simRun_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_cca_dec o ae prm msg hasOPK kind _ _ _ _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsStepQuery) (ppo := AKE.UAKE.IsStepQuery)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      _ _ (fun uk w => (hβ.1 uk w).2.1) (fun st k => (hβ.2 st k).2.1))

/-- The challenge bound of `ccaRed₆`: one query per `stepChallenge` query of the challenge stage,
and none after it. -/
theorem ccaRed₆_within_chal (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (t.CT ⊕ Unit)) matches Sum.inr (Sum.inr _)) := by simp
  have hsim := fun pkS skS slot uk tk => simRun_bound
      (q := fun (i : ℕ ⊕ (t.CT ⊕ Unit)) => i matches Sum.inr (Sum.inr _))
      prm _ ⟨0, 0, 0, 0, 1, 0, 0⟩ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_cca_chal o ae prm msg hasOPK kind pkS skS slot uk tk)
      ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsChallengeQuery) (ppo := fun _ => False)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      _ 0 (fun uk w => (hβ.1 uk w).2.2.1) (fun st k => isQueryBoundP_false _)
  simp only [Nat.add_zero] at hsim
  simp only [ccaRed₆]
  red_bound hq, hsim _ _ _ _ _

end CCA

section PRF

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (pkS : t.PK) (skS : t.SK)
  (slot : ℕ) (uk : AliceLT t Msg) (tk : BobLT t)

/-- In the hooks of the `GenPRF` reductions, Bob's key hook and Alice's hook each query the
derivation oracle at most once. -/
theorem hookBound_prf :
    HookBound (prfHooks o ae prm msg hasOPK kind pkS skS slot uk tk)
      (· matches Sum.inr _) ⟨0, 1, 0, 0, 1, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ GIn t) matches Sum.inr _) := by simp
  hook_split <;> simp only [prfHooks, prfQ, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- The challenge-stage bound of the `GenPRF` reductions: one derivation query per `stepT` and
per `stepChallenge` query. -/
theorem prf_hch (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (uk : AliceLT t Msg) (w : Option (UMsg t C)) :
    (A.challenge uk w).IsQueryBoundP
      (fun i => AKE.UAKE.IsStepQuery i ∨ AKE.UAKE.IsChallengeQuery i)
      (β.ch.steps + β.ch.challenges) :=
  (hβ.1 uk w).2.1.or_add (hβ.1 uk w).2.2.1

/-- The derivation bound of `prfRed₅`. -/
theorem prfRed₅_bound (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (prfRed₅ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.ch.challenges) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ GIn t) matches Sum.inr _) := by simp
  simp only [prfRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_prf o ae prm msg hasOPK kind _ _ _ _ _) ⟨A.State, A.challenge, A.post⟩
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (prf_hch o ae prm msg hasOPK kind A β hβ))

/-- The run of the experiment in the `GenPRF` reductions of both stages makes at most
`β.ch.steps + β.po.steps + β.ch.challenges` derivation queries. -/
theorem prf_sim (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (pkS : t.PK) (skS : t.SK) (slot : ℕ)
    (uk : AliceLT t Msg) (tk : BobLT t) :
    SBound (simRun (proto := uakeSim prm (prfHooks o ae prm msg hasOPK kind pkS skS slot uk tk))
      (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (GPRFSpec t))) :=
        instMonadLiftTOfMonadLift ProbComp (OracleComp (GPRFSpec t)) _
      ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (GPRFSpec t))))
      ⟨A.State, A.challenge, A.post⟩) (· matches Sum.inr _)
        (β.ch.steps + β.po.steps + β.ch.challenges) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ GIn t) matches Sum.inr _) := by simp
  refine (simRun_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_prf o ae prm msg hasOPK kind pkS skS slot uk tk) ⟨A.State, A.challenge, A.post⟩
      (ppo := AKE.UAKE.IsStepQuery)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      _ _ (prf_hch o ae prm msg hasOPK kind A β hβ) (fun st k => (hβ.2 st k).2.1)).mono ?_
  omega

/-- The derivation bound of `prfRed₆`. -/
theorem prfRed₆_bound (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (prfRed₆ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ GIn t) matches Sum.inr _) := by simp
  simp only [prfRed₆]
  red_bound hq, (prf_sim o ae prm msg hasOPK kind A β hβ _ _ _ _ _)

/-- The derivation bound of `prfHitRed`: the run of `prfRed₆` and one final query. -/
theorem prfHitRed_bound (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (prfHitRed o ae prm msg hasOPK kind freshIn A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges + 1) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ GIn t) matches Sum.inr _) := by simp
  simp only [prfHitRed]
  repeat' (first
    | exact isQueryBoundP_pure _ _ _
    | refine isQueryBoundP_bind_zero (isQueryBoundP_liftM_zero hq _) (fun _ => ?_)
    | refine (isQueryBoundP_bind (m := 1)
        (prf_sim o ae prm msg hasOPK kind A β hβ _ _ _ _ _ _) (fun _ _ => ?_)).mono le_rfl
    | (refine isQueryBoundP_query_bind_pos ?hi ?hk (fun _ => ?_); case hi => simp
       case hk => omega)
    | split)

end PRF

section AE5

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
  (dummyKey : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)

/-- With the post-quantum ratchet key in the game's slot, only Bob's encryption with tag `true`
queries the encryption oracle. -/
theorem hookBound_ae₅_enc :
    HookBound (aeHooks o ae prm msg hasOPK kind notion false dummyKey uk tk)
      (· matches Sum.inr (Sum.inl _)) ⟨0, 0, 0, 1, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inl _)) := by simp
  hook_split <;> simp only [aeHooks, aeEncQ, aeDecQ, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- With the post-quantum ratchet key in the game's slot, only Alice's decryption with tag `true`
queries the decryption oracle. -/
theorem hookBound_ae₅_dec :
    HookBound (aeHooks o ae prm msg hasOPK kind notion false dummyKey uk tk)
      (· matches Sum.inr (Sum.inr _)) ⟨0, 0, 0, 0, 0, 0, 1⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inr _)) := by simp
  hook_split <;> simp only [aeHooks, aeEncQ, aeDecQ, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- The encryption bound of `aeRed₅`: one query per `stepT` query. -/
theorem aeRed₅_within_enc (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
      (· matches Sum.inr (Sum.inl _)) β.ch.steps := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inl _)) := by simp
  simp only [aeRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_ae₅_enc o ae prm msg hasOPK kind notion _ _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsStepQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.1))

/-- The decryption bound of `aeRed₅`: one query per `stepChallenge` query. -/
theorem aeRed₅_within_dec (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
      (· matches Sum.inr (Sum.inr _)) β.ch.challenges := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inr _)) := by simp
  simp only [aeRed₅]
  red_bound hq, (simChallenge_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_ae₅_dec o ae prm msg hasOPK kind notion _ _ _) ⟨A.State, A.challenge, A.post⟩
      (pch := AKE.UAKE.IsChallengeQuery) (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      _ (fun uk w => (hβ.1 uk w).2.2.1))

end AE5

section AE

variable (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
  (dummyKey : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)

/-- With the chain key in the game's slot, only Alice's encryption with tag `true` queries the
encryption oracle. -/
theorem hookBound_ae₆_enc :
    HookBound (aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk)
      (· matches Sum.inr (Sum.inl _)) ⟨0, 0, 0, 0, 0, 1, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inl _)) := by simp
  refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
  simp only [aeHooks, aeEncQ, aeDecQ, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- With the chain key in the game's slot, only Bob's decryption with tag `true` queries the
decryption oracle. -/
theorem hookBound_ae₆_dec :
    HookBound (aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk)
      (· matches Sum.inr (Sum.inr _)) ⟨0, 0, 1, 0, 0, 0, 0⟩ := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inr _)) := by simp
  refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
  simp only [aeHooks, aeEncQ, aeDecQ, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_false] <;> hook_bound hq

/-- The credit of Alice's state: one encryption while she is in `start`. -/
def startCredit {τ : Type} : AliceState t Msg τ → ℕ
  | .start _ => 1
  | _ => 0

/-- The credit of Alice's state is at most one. -/
theorem startCredit_le_one {τ : Type} (st : AliceState t Msg τ) : startCredit st ≤ 1 := by
  cases st <;> simp [startCredit]

/-- Each step of Alice in the reduction `aeRed₆` is paid by the credit `startCredit`: from
`start` she makes at most one encryption query and leaves `start` when she makes it. -/
theorem aeRed₆_alice_credit (st : AliceState t Msg Bool) (w : UMsg t C) :
    SCred (· matches Sum.inr (Sum.inl _)) (stepCredit startCredit st) (startCredit st)
      ((uakeSim prm (aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk)).U.step
        st w) := by
  obtain ⟨-, -, -, -, hA, hAE, hAD⟩ := hookBound_ae₆_enc o ae prm msg hasOPK kind notion
    dummyKey uk tk
  simp only [uakeSim, initiator]
  split
  · refine SCred.bind (Ψx := fun _ => 1) (SCred.of_sbound (hA _ _) (Nat.zero_le _)
      fun _ => le_refl _) fun a => ?_
    split
    · exact SCred.pure _ (le_refl _)
    · exact SCred.bind (Ψx := fun _ => 0) (SCred.of_sbound (hAE _ _ _ _) (le_refl _)
        fun _ => le_refl _) fun _ => SCred.pure _ (le_refl _)
  · refine SCred.bind (Ψx := fun _ => 0) (SCred.of_sbound (hAD _ _ _ _) (le_refl _)
      fun _ => le_refl _) fun a => ?_
    split
    · split <;> exact SCred.pure _ (le_refl _)
    · exact SCred.pure _ (le_refl _)
  · exact SCred.pure _ (le_refl _)

/-- **Encryption bound of `aeRed₆`.** The challenge stage makes at most one encryption query,
paid by the credit of Alice in `start`; the key-distinguishing stage makes none. -/
theorem aeRed₆_within_enc (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
      (· matches Sum.inr (Sum.inl _)) 1 := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inl _)) := by simp
  have hsim : ∀ dummyKey uk tk, SBound (simRun
      (proto := uakeSim prm (aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk))
      (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (AESpec t Msg C))) :=
        instMonadLiftTOfMonadLift ProbComp (OracleComp (AESpec t Msg C)) _
      ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (AESpec t Msg C))))
      ⟨A.State, A.challenge, A.post⟩) (· matches Sum.inr (Sum.inl _)) 1 := by
    intro dummyKey uk tk
    have hH := hookBound_ae₆_enc o ae prm msg hasOPK kind notion dummyKey uk tk
    have h := simRun_sbound _ ⟨A.State, A.challenge, A.post⟩ 1 0 (SBound.pure _ _)
      (SBound.liftRoute hq)
      (sbound_U_init prm _) (sbound_U_output prm _)
      (fun tk' uk' w e => (stage_credit _ (fun e => startCredit e.challenge.state)
        (p := fun _ => False)
        (fun i e r => by
          simp only [ite_false, Nat.zero_add]
          exact opCred prm _ _ (SBound.liftRoute hq) (sbound_T_init prm _ _ hH)
            (sbound_T_step prm _ _ hH) startCredit
            (aeRed₆_alice_credit o ae prm msg hasOPK kind notion dummyKey uk tk) tk' i e r)
        _ 0 (isQueryBoundP_false _) e).mono (by
          rw [Nat.zero_add]; exact startCredit_le_one _))
      (fun tk' st k e he => poStage_bound prm _ _ _ (SBound.liftRoute hq) hH
        (p := fun _ => False)
        (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost]) tk' _ 0
        (isQueryBoundP_false _) e he)
    simpa using h
  simp only [aeRed₆]
  red_bound hq, hsim _ _ _

/-- **Decryption bound of `aeRed₆`.** Each `stepT` query of either stage makes at most one
decryption query, and no other operation makes one. -/
theorem aeRed₆_within_dec (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
      (· matches Sum.inr (Sum.inr _)) (β.ch.steps + β.po.steps) := by
  have hq : ∀ i, ¬ ((Sum.inl i : ℕ ⊕ (((t.Pub × t.Pub × t.PK) × Msg) ⊕
    ((t.Pub × t.Pub × t.PK) × C))) matches Sum.inr (Sum.inr _)) := by simp
  have hsim : ∀ dummyKey uk tk, SBound (simRun
      (proto := uakeSim prm (aeHooks o ae prm msg hasOPK kind notion true dummyKey uk tk))
      (letI : MonadLiftT ProbComp (StateT (RedState t) (OracleComp (AESpec t Msg C))) :=
        instMonadLiftTOfMonadLift ProbComp (OracleComp (AESpec t Msg C)) _
      ProbCompLift.ofMonadLift (StateT (RedState t) (OracleComp (AESpec t Msg C))))
      ⟨A.State, A.challenge, A.post⟩) (· matches Sum.inr (Sum.inr _))
        (β.ch.steps + β.po.steps) := fun dummyKey uk tk =>
    simRun_bound prm _ _ _ (SBound.pure _ _) (SBound.liftRoute hq)
      (hookBound_ae₆_dec o ae prm msg hasOPK kind notion dummyKey uk tk)
      ⟨A.State, A.challenge, A.post⟩ (pch := AKE.UAKE.IsStepQuery) (ppo := AKE.UAKE.IsStepQuery)
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCost])
      (by rintro (_ | _ | _ | _ | _) <;> simp [opCostPo, opCost])
      _ _ (fun uk w => (hβ.1 uk w).2.1) (fun st k => (hβ.2 st k).2.1)
  simp only [aeRed₆]
  red_bound hq, hsim _ _ _

end AE


/-! ### The query-bound theorems of `QueryBounds.lean` -/

section Statements

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]

/-- `sigRed` makes at most `1 + mult kind β` signing queries and at most `β.ch.steps` agreement
queries. -/
theorem sigRed_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.Pub) :
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (1 + mult kind β) ∧
    ((sigRed o ae prm msg hasOPK kind notion A).main pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.steps :=
  ⟨sigRed_within_sign o ae prm msg hasOPK kind notion A β hβ pk,
    sigRed_within_agree o ae prm msg hasOPK kind notion A β hβ pk⟩

/-- `odhRed₅` makes at most `β.ch.steps` derivation queries and at most `β.ch.challenges` challenge
queries. -/
theorem odhRed₅_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    ((odhRed₅ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges :=
  ⟨odhRed₅_within_der o ae prm msg hasOPK kind A β hβ bpub,
    odhRed₅_within_chal o ae prm msg hasOPK kind A β hβ bpub⟩

/-- `odhRed₆` makes at most `β.ch.steps + β.po.steps` derivation queries and at most
`β.ch.challenges` challenge queries. -/
theorem odhRed₆_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (bpub : t.Pub) :
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) ∧
    ((odhRed₆ o ae prm msg hasOPK kind A).run bpub).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges :=
  ⟨odhRed₆_within_der o ae prm msg hasOPK kind A β hβ bpub,
    odhRed₆_within_chal o ae prm msg hasOPK kind A β hβ bpub⟩

/-- `ccaRed₅` makes at most `β.ch.steps` decapsulation queries and at most `β.ch.challenges`
challenge queries. -/
theorem ccaRed₅_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    ((ccaRed₅ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges :=
  ⟨ccaRed₅_within_dec o ae prm msg hasOPK kind A β hβ pk,
    ccaRed₅_within_chal o ae prm msg hasOPK kind A β hβ pk⟩

/-- `ccaRed₆` makes at most `β.ch.steps + β.po.steps` decapsulation queries and at most
`β.ch.challenges` challenge queries. -/
theorem ccaRed₆_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) (pk : t.PK) :
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) (β.ch.steps + β.po.steps) ∧
    ((ccaRed₆ o ae prm msg hasOPK kind A β).run pk).IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges :=
  ⟨ccaRed₆_within_dec o ae prm msg hasOPK kind A β hβ pk,
    ccaRed₆_within_chal o ae prm msg hasOPK kind A β hβ pk⟩

/-- `prfRed₅` makes at most `β.ch.steps + β.ch.challenges` derivation queries. -/
theorem prfRed₅_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (prfRed₅ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.ch.challenges) :=
  prfRed₅_bound o ae prm msg hasOPK kind A β hβ

/-- `prfRed₆` makes at most `β.ch.steps + β.po.steps + β.ch.challenges` derivation queries. -/
theorem prfRed₆_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (prfRed₆ o ae prm msg hasOPK kind A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges) :=
  prfRed₆_bound o ae prm msg hasOPK kind A β hβ

/-- `prfHitRed` makes at most `β.ch.steps + β.po.steps + β.ch.challenges + 1` derivation queries. -/
theorem prfHitRed_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (freshIn : List (GIn t) → GIn t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    (prfHitRed o ae prm msg hasOPK kind freshIn A β).run.IsQueryBoundP
        (· matches Sum.inr _) (β.ch.steps + β.po.steps + β.ch.challenges + 1) :=
  prfHitRed_bound o ae prm msg hasOPK kind freshIn A β hβ

/-- `aeRed₅` makes at most `β.ch.steps` encryption queries and at most `β.ch.challenges`
decryption queries. -/
theorem aeRed₅_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) β.ch.steps ∧
    (aeRed₅ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) β.ch.challenges :=
  ⟨aeRed₅_within_enc o ae prm msg hasOPK kind notion A β hβ,
    aeRed₅_within_dec o ae prm msg hasOPK kind notion A β hβ⟩

/-- `aeRed₆` makes at most one encryption query and at most `β.ch.steps + β.po.steps` decryption
queries. -/
theorem aeRed₆_within_aux [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] (o : Ops t)
    (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C) (prm : UParams t) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (notion : Notion)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) (β : AKE.UAKE.Budget)
    (hβ : A.Within β) :
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inl _)) 1 ∧
    (aeRed₆ o ae prm msg hasOPK kind notion A).run.IsQueryBoundP
        (· matches Sum.inr (Sum.inr _)) (β.ch.steps + β.po.steps) :=
  ⟨aeRed₆_within_enc o ae prm msg hasOPK kind notion A,
    aeRed₆_within_dec o ae prm msg hasOPK kind notion A β hβ⟩

end Statements

end QueryBoundsSteps

end Protocols.Models.PQXDHGen.UAKE

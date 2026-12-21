/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Reductions
import Protocols.ToVCVio.OracleComp.QueryTracking.QueryBoundTransfer

/-!
# Lifted draws in the reductions

The reductions of `Reductions.lean` lift `ProbComp` draws into
`StateT σ (OracleComp (unifSpec + S))` by two routes. The hooks use the default `liftM`. The
reduction bodies build their `ProbCompLift` from the instance
`instMonadLiftTOfMonadLift ProbComp (OracleComp (unifSpec + S)) _`, whose lift is
`StateT.lift (liftComp x _)`. `liftM_eq_letI_route` shows that both routes agree, and
`liftM_run_eq_liftComp` computes the run of a lifted draw.

A lifted draw asks only uniform-sampling queries, so it makes no query of a game oracle
(`isQueryBoundP_liftM_run_zero`). Under a game handler whose uniform part forwards to `ProbComp`,
a lifted draw runs as itself and leaves the game state unchanged: `run_withUnif_liftComp` for
`AEAD.withUnif` and `run_jointImpl_liftComp` for the joint signature handler.
-/

open OracleSpec OracleComp

namespace Protocols.Models.PQXDHGen.UAKE

namespace Lift

variable {ιS : Type} {S : OracleSpec.{0, 0} ιS} {σ α : Type}

/-- The default `liftM` into `StateT σ (OracleComp (unifSpec + S))` is the lift of the reduction
bodies. -/
theorem liftM_eq_letI_route (x : ProbComp α) :
    (liftM x : StateT σ (OracleComp (unifSpec + S)) α) =
      (@liftM ProbComp (StateT σ (OracleComp (unifSpec + S)))
        (instMonadLiftTOfMonadLift ProbComp (OracleComp (unifSpec + S)) _) α x) := by
  change (StateT.mk fun s => liftComp ((StateT.lift x : StateT σ ProbComp α).run s)
      (unifSpec + S)) = StateT.lift (liftComp x (unifSpec + S))
  apply StateT.ext
  intro s
  simp only [StateT.run_mk, StateT.run_lift, liftComp_bind, liftComp_pure]

/-- The run of a lifted draw is the lifted draw paired with the unchanged state. -/
theorem liftM_run_eq_liftComp (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ (OracleComp (unifSpec + S)) α).run s =
      liftComp ((fun a => (a, s)) <$> x) (unifSpec + S) := by
  change liftComp ((StateT.lift x : StateT σ ProbComp α).run s) (unifSpec + S) = _
  simp [StateT.run_lift]

/-- A lifted draw makes no query of the game oracles `S`. -/
theorem isQueryBoundP_liftM_run_zero (x : ProbComp α) (s : σ) :
    ((liftM x : StateT σ (OracleComp (unifSpec + S)) α).run s).IsQueryBoundP
      (· matches Sum.inr _) 0 := by
  change (liftComp ((StateT.lift x : StateT σ ProbComp α).run s) (unifSpec + S)).IsQueryBoundP
    (· matches Sum.inr _) 0
  exact isQueryBoundP_liftComp_inr_zero S _

/-- Under `AEAD.withUnif`, a lifted draw runs as itself and keeps the game state. -/
theorem run_withUnif_liftComp (impl : QueryImpl S (StateT σ ProbComp)) (x : ProbComp α)
    (g : σ) :
    (simulateQ (AEAD.withUnif impl) (liftComp x (unifSpec + S))).run g =
      (fun a => (a, g)) <$> x := by
  induction x using OracleComp.inductionOn generalizing g with
  | pure a => simp
  | query_bind t k ih =>
    have h1 : (simulateQ (AEAD.withUnif impl) (liftComp (liftM (OracleSpec.query t) : ProbComp _)
        (unifSpec + S))).run g =
        (fun a => (a, g)) <$> (liftM (OracleSpec.query t) : ProbComp _) := by
      rw [liftComp_query]
      change (simulateQ (AEAD.withUnif impl)
        (liftM (OracleSpec.query (spec := unifSpec + S) (Sum.inl t)))).run g = _
      rw [simulateQ_query]
      simp [AEAD.withUnif, QueryImpl.liftTarget]
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind]
    simp only [ih]

variable {M PK SK Sg X Y : Type}

/-- Under the joint signature handler, a lifted draw runs as itself and keeps the signing log. -/
theorem run_jointImpl_liftComp (sigAlg : SignatureAlg ProbComp M PK SK Sg) (agree : SK → X → Y)
    (pk : PK) (sk : SK) (x : ProbComp α) (l : List M) :
    (simulateQ (SignatureAlg.jointImpl sigAlg agree pk sk)
      (liftComp x (SignatureAlg.JointSpec M Sg X Y))).run l = (fun a => (a, l)) <$> x := by
  induction x using OracleComp.inductionOn generalizing l with
  | pure a => simp
  | query_bind t k ih =>
    have h1 : (simulateQ (SignatureAlg.jointImpl sigAlg agree pk sk)
        (liftComp (liftM (OracleSpec.query t) : ProbComp _)
          (SignatureAlg.JointSpec M Sg X Y))).run l =
        (fun a => (a, l)) <$> (liftM (OracleSpec.query t) : ProbComp _) := by
      simp [SignatureAlg.jointImpl]
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind]
    simp only [ih]

end Lift

end Protocols.Models.PQXDHGen.UAKE

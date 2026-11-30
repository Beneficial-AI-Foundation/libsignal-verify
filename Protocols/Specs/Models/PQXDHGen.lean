/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest

/-!
# Spec summary: the PQXDH model with fallible primitives

This file freezes `pqxdh_correct` and its two component statements in
`Protocols/Models/PQXDHGen/Honest.lean`. The components state completion of the honest run and
agreement of its two views. Each theorem is restated with `recall` and has a `#guard_msgs` check on
the axioms it depends on.

The proofs of `honest_completion` and `honest_joint` are deferred. Their closures and the closure of
`pqxdh_correct` carry the stub marker. The theorems take the model's requirements as hypotheses.
-/

/-! ## Correctness of the honest run -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.honest_completion
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1

/--
info: 'Protocols.Models.PQXDHGen.honest_completion' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.honest_completion

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open scoped ENNReal in
recall Protocols.Models.PQXDHGen.honest_joint
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    1 - δ ≤ Pr{let x ← honestRun o c}[joint x]

/--
info: 'Protocols.Models.PQXDHGen.honest_joint' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.honest_joint

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open scoped ENNReal in
recall Protocols.Models.PQXDHGen.pqxdh_correct
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect o δ) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1 ∧
      1 - δ ≤ Pr{let x ← honestRun o c}[joint x]

/--
info: 'Protocols.Models.PQXDHGen.pqxdh_correct' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.pqxdh_correct

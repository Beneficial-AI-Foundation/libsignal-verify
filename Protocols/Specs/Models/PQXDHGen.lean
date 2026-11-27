/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest

/-!
# Spec summary: the PQXDH model with fallible primitives

This file freezes the two correctness theorems of `Protocols/Models/PQXDHGen/Honest.lean`: the
completion of the honest run and the agreement of its two views. Each theorem is restated with
`recall` and has a `#guard_msgs` check on the axioms it depends on.

The proofs of both theorems are deferred, so the closure of each carries the stub marker. Their
premises are the predicates of the model, which the theorems take as data.
-/

/-! ## Correctness of the honest run -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.honest_completion
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeLaw o valid good)
    (hCanonical : CanonicalLaw o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshLaw o) (hc : Honest o valid c) (hDec : DecapsLaw o shape cipher good) :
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
    (hSign : SignValid o valid) (hAgree : AgreeLaw o valid good)
    (hCanonical : CanonicalLaw o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshLaw o) (hc : Honest o valid c) (δ : ℝ≥0∞) (hδ : KemLaw o δ) :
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

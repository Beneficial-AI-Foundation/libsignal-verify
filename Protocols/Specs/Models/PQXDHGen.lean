/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Honest
import Protocols.Specs.AxiomSets

/-!
# Spec summary: the PQXDH model with fallible primitives

This file freezes `pqxdh_keyAgreement_correct` and its two component statements in
`Protocols/Models/PQXDHGen/Honest.lean`. The components state that the honest run returns both keys
and that its two views agree. The file also freezes the two statements that relate the Kyber premise
`KemDeltaCorrect` to the experiment `kemOK`. Each theorem is restated with `recall` and has a check
on the axioms it depends on, a `#guard_msgs` check or a `guard_axioms` check.

The theorems take the model's requirements as hypotheses.
-/

open Protocols.AxiomSets

/-! ## Correctness of the honest run -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
recall Protocols.Models.PQXDHGen.honest_returnsKeys
    {t : Types} (o : Ops t) (c : Inputs t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (hPQ : PqKeysShape o shape) (hDraw : AliceDrawValid o valid shape good cipher)
    (hSign : SignValid o valid) (hAgree : AgreeSymm o valid good)
    (hCanonical : PubCanonical o valid) (hDerive : DeriveReturns o good)
    (hFresh : FreshNoReuse o) (hc : Honest o valid c) (hDec : DecapsReturns o shape cipher good) :
    Pr{let x ← honestRun o c}[x.isSome = true] = 1

/--
info: 'Protocols.Models.PQXDHGen.honest_returnsKeys' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.honest_returnsKeys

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
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.honest_joint

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open scoped ENNReal in
recall Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct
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
info: 'Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct

/-! ## The Kyber correctness bridge

`KemDeltaCorrect o δ` says that `δ` bounds the correctness error of `kemOf o`, the KEM scheme of the
Kyber operations of `o`. The first statement below says that the success mass of the correctness
experiment of `kemOf o` under the `ProbComp` runtime is the probability that the experiment `kemOK`
returns `true`. The second says that `kemOf o` is `δ`-correct if and only if this probability is at
least `1 - δ`. Each statement has a `guard_axioms` check against a named set of
`Protocols/Specs/AxiomSets.lean`. -/

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open Classical in
recall Protocols.Models.PQXDHGen.kemOf_correctnessExperiment
    {t : Types} (o : Ops t) :
    ProbCompRuntime.probComp.evalDist (kemOf o).correctnessExperiment {true} =
      Pr{let b ← kemOK o}[b = true]

guard_axioms Protocols.Models.PQXDHGen.kemOf_correctnessExperiment = standardAxioms

open OracleSpec OracleComp Protocols.Models.PQXDHGen in
open scoped ENNReal in
open Classical in
recall Protocols.Models.PQXDHGen.kemOf_deltaCorrect_iff
    {t : Types} (o : Ops t) (δ : ℝ≥0∞) :
    (kemOf o).deltaCorrect ProbCompRuntime.probComp δ ↔
      1 - δ ≤ Pr{let b ← kemOK o}[b = true]

guard_axioms Protocols.Models.PQXDHGen.kemOf_deltaCorrect_iff = standardAxioms

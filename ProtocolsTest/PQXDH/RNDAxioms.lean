/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.ChoiceProbComp
import Protocols.PQXDH.Security.ChoiceDraws
import ProtocolsTest.PQXDH.RNDFixtures

/-!
# Axiom checks for choice-tree probability semantics and randomness schedules

This file freezes the axiom closures of:
* every proved core theorem in `Protocols/Realization/ChoiceProbComp.lean` (standard axioms only,
  zero `sorryAx`);
* the four deferred statements (`choiceProbOutput_bind`, `osRng_choiceDrawsFresh`,
  `osRng_choiceDrawSchedule_prFail`, `osRng_choiceDrawSchedule_prFail_le`), recording `sorryAx`;
* every named fixture theorem in `ProtocolsTest/PQXDH/RNDFixtures.lean` (standard axioms only,
  zero `sorryAx`).
-/

/-! ## Proved core theorems (`ChoiceProbComp.lean`, zero `sorryAx`) -/

/--
info: 'Protocols.Realization.interpretFuel_evalDist_mono' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_evalDist_mono

/--
info: 'Protocols.Realization.interpretFuel_prFail_anti' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_prFail_anti

/--
info: 'Protocols.Realization.interpretFuel_stable' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_stable

/--
info: 'Protocols.Realization.choiceProbOutput_eq_of_fuelSuffices' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choiceProbOutput_eq_of_fuelSuffices

/--
info: 'Protocols.Realization.choicePrFail_eq_of_fuelSuffices' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choicePrFail_eq_of_fuelSuffices

/--
info: 'Protocols.Realization.interpretFuel_bind' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_bind

/--
info: 'Protocols.Realization.interpretFuel_toChoice' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_toChoice

/--
info: 'Protocols.Realization.interpretFuel_toChoice_bind' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.interpretFuel_toChoice_bind

/--
info: 'Protocols.Realization.choiceProbOutput_toChoice' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choiceProbOutput_toChoice

/--
info: 'Protocols.Realization.choicePrFail_toChoice' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choicePrFail_toChoice

/--
info: 'Protocols.Realization.choice_mass' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choice_mass

/--
info: 'Protocols.Realization.ChoiceHandler.exists_answers' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.ChoiceHandler.exists_answers

/--
info: 'Protocols.Realization.IsIdealOsRngHandler.isFallible' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.IsIdealOsRngHandler.isFallible

/--
info: 'Protocols.Realization.exists_idealOsRngHandler' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.exists_idealOsRngHandler

/-! ## Deferred statements (expected `sorryAx`) -/

/--
info: 'Protocols.Realization.choiceProbOutput_bind' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.choiceProbOutput_bind

/--
info: 'Protocols.PQXDH.osRng_choiceDrawsFresh' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.osRng_choiceDrawsFresh

/--
info: 'Protocols.PQXDH.osRng_choiceDrawSchedule_prFail' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.osRng_choiceDrawSchedule_prFail

/--
info: 'Protocols.PQXDH.osRng_choiceDrawSchedule_prFail_le' depends on axioms:
 [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.osRng_choiceDrawSchedule_prFail_le

/-! ## Fixture theorems (`RNDFixtures.lean`, zero `sorryAx`) -/

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_exists_answers_u32' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_exists_answers_u32

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_exists_answers_fill32' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_exists_answers_fill32

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_exists_answers_bool' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_exists_answers_bool

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_jointSat_idealOsRng' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_jointSat_idealOsRng

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_fallible_witness_and_bound_lt_half' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_fallible_witness_and_bound_lt_half

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_ok_agrees' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_ok_agrees

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_fail_agrees' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_fail_agrees

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_div_agrees' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_div_agrees

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_fuel_zero_is_fault' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_fuel_zero_is_fault

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_half_fault_choice' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_half_fault_choice

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_unused_draw_fault_preserved' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_unused_draw_fault_preserved

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_two_equal_draws_distinct' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_two_equal_draws_distinct

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_collapsed_single_draw_eq_one' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_collapsed_single_draw_eq_one

/--
info: 'Protocols.PQXDH.RNDFixtures.rnd_schedule_single_step_completes' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.RNDFixtures.rnd_schedule_single_step_completes

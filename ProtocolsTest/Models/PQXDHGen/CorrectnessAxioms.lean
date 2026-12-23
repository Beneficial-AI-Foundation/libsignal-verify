/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Correctness
import ProtocolsTest.AxiomSets

/-!
# Axiom checks: correctness of the PQXDH model with fallible primitives

This file freezes the axiom closures of the three headline correctness statements of
`Protocols/Models/PQXDHGen/Correctness.lean`: `pqxdh_keyAgreement_correct`,
`honest_firstMessageSent` and `pqxdh_correct`. It also freezes the closure of `honestRun_ad`
(`Protocols/Models/PQXDHGen/Correctness/FirstMessage.lean`), on the associated data of the honest
run. All four depend on the three standard axioms only. The first has a `#guard_msgs` check on
`#print axioms`, and the other three have a `guard_axioms` check against `standardAxioms`
(`ProtocolsTest/AxiomSets.lean`). The build fails when a closure changes. The file does not restate
the statements: `Protocols/Models/PQXDHGen/Correctness.lean` and the files of its `Correctness/`
folder hold them.
-/

open Protocols.AxiomSets

/-! ## Headline statements -/

/--
info: 'Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDHGen.pqxdh_keyAgreement_correct

guard_axioms Protocols.Models.PQXDHGen.honest_firstMessageSent = standardAxioms

guard_axioms Protocols.Models.PQXDHGen.pqxdh_correct = standardAxioms

/-! ## Associated data of the honest run -/

guard_axioms Protocols.Models.PQXDHGen.honestRun_ad = standardAxioms

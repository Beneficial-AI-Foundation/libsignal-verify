/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDH

/-!
# Axiom checks: the abstract PQXDH model

This file freezes the axiom closures of the four endpoint theorems of the abstract model in
`Protocols/Models/PQXDH/`. The perfect correctness of the initiator and of the recipient
(`UAKE/Correctness.lean`) and their well-formedness (`UAKE/WellFormed.lean`) depend on the three
standard axioms only. Each theorem has a `#guard_msgs` check on `#print axioms`, and the build
fails when a closure changes. The file does not restate the statements: the files of
`Protocols/Models/PQXDH/UAKE/` hold them.
-/

/-! ## Correctness -/

/--
info: 'Protocols.Models.PQXDH.uakeInitiator_perfectlyCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeInitiator_perfectlyCorrect

/--
info: 'Protocols.Models.PQXDH.uakeRecipient_perfectlyCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeRecipient_perfectlyCorrect

/-! ## Well-formedness -/

/--
info: 'Protocols.Models.PQXDH.uakeInitiator_wellFormed' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeInitiator_wellFormed

/--
info: 'Protocols.Models.PQXDH.uakeRecipient_wellFormed' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeRecipient_wellFormed

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDH

/-!
# Axiom checks: the abstract PQXDH model

This file freezes the axiom closures of the six endpoint theorems of the abstract model in
`Protocols/Models/PQXDH/`. The perfect correctness of the initiator and of the recipient
(`UAKE/Correctness.lean`) and their well-formedness (`UAKE/WellFormed.lean`) depend on the three
standard axioms only. The two security theorems `uakeInitiator_secure_dh` and
`uakeInitiator_secure_pq` (`UAKE/Security.lean`) also depend on `sorryAx`, from the admitted hops
that `Protocols/LEDGER.md` lists. Each theorem has a `#guard_msgs` check on `#print axioms`, and the
build fails when a closure changes. The file does not restate the statements: the files of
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

/-! ## Security -/

/--
info: 'Protocols.Models.PQXDH.uakeInitiator_secure_dh' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeInitiator_secure_dh

/--
info: 'Protocols.Models.PQXDH.uakeInitiator_secure_pq' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Models.PQXDH.uakeInitiator_secure_pq

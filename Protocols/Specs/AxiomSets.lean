/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Lean

/-!
# Named axiom sets and the command `guard_axioms`

A `#guard_msgs` check on `#print axioms` writes out the closure of one declaration: the axioms
that it depends on. Many declarations have the same closure. This file writes each such closure
once, as a named `AxiomSet`, and the command `guard_axioms` checks a declaration against a set
by its name.

`guard_axioms c = S` computes the axioms of `c` with `Lean.collectAxioms`, the function that
`#print axioms` uses, and compares them with the names of `S` as sets. When the two differ, it
fails with an error that names the axioms of `c` that `S` lacks (added) and the names of `S`
that are not axioms of `c` (removed). It also fails when `S` names an axiom twice. A set is
written out by hand: nothing computes it from the declarations that are checked against it.
-/

namespace Protocols.AxiomSets

open Lean Elab Command

/-- A set of axiom names, written as a list without repetitions. -/
abbrev AxiomSet := List Name

/-- `guard_axioms c = S` fails unless the axioms that `c` depends on, the names that
`#print axioms c` prints, are exactly the names of the axiom set `S`. -/
syntax (name := guardAxioms) "guard_axioms " ident " = " ident : command

@[command_elab guardAxioms]
def elabGuardAxioms : CommandElab
  | `(guard_axioms $c = $s) => do
    let cName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let sName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    let expected ← liftCoreM <| unsafe evalConstCheck AxiomSet ``AxiomSet sName
    if expected.eraseDups.length != expected.length then
      throwError "the axiom set '{sName}' names an axiom twice"
    let actual := (← liftCoreM <| collectAxioms cName).toList
    let added := (actual.filter (· ∉ expected)).mergeSort (·.lt ·)
    let removed := (expected.filter (· ∉ actual)).mergeSort (·.lt ·)
    unless added.isEmpty && removed.isEmpty do
      throwError "the axioms of '{cName}' differ from the axiom set '{sName}'\n\
        added (axioms of '{cName}' not in the set): {added}\n\
        removed (names of the set that are not axioms of '{cName}'): {removed}"
  | _ => throwUnsupportedSyntax

/-- No axioms. -/
def noAxioms : AxiomSet :=
  []

/-- Propositional extensionality only. -/
def propextOnly : AxiomSet :=
  [`propext]

/-- The three standard axioms of Lean: propositional extensionality, choice and the soundness of
quotients. -/
def standardAxioms : AxiomSet :=
  [`propext,
   `Classical.choice,
   `Quot.sound]

end Protocols.AxiomSets

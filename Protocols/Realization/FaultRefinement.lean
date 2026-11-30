/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Realization.RustOracleComp
import VCVio.ProgramLogic.Relational.Basic

/-!
# Refinement of a model by extracted code that may fault

A protocol model is a computation `y : ProbComp β`. The extracted code that realises it is a
computation `x : RustOracleComp unifSpec α`, which returns a value, draws randomness, or stops
with a fault (a panic or non-termination). A representation relation `R : α → β → Prop` links a
value of the code to a value of the model.

`Refines x R y` couples the whole distribution of `x.run`, including its faults, with the
distribution of `y`. When `x` returns a value `a`, the model's value `b` satisfies `R a b`. When `x`
faults, the relation puts no condition on the model's value. A Rust function reports a protocol
error as an ordinary value of `α`, so a returned error is related to the model like any other
value, and only a panic or non-termination is a fault. The coupling divides by no probability of
success.

`FaultsOr x R y` is the statement for a deterministic computation `x : Result α` and one value `y`:
every value that `x` returns is related to `y`. A panic and non-termination satisfy it. `ExitRel`
relates the result of a step of the code, with the state that it returned, to the result of a step
of the model, with a tag that records the last random call that the model's step reached. It holds
when the code's value, mapped by the representation `rep`, is the model's, and the code's state
is the state `st` of the model's tag.

`refines_step`, `refines_draw` and `refines_bind` build a refinement from a deterministic step, a
shared draw and a bind. `refines_event` transfers the probability of an event. The event `p` of the
code and the event `q` of the model must agree on related values. The probability of `p` in the code
is at most the probability of `q` in the model. The probability of `q` in the model is at most the
probability of `p` in the code plus the probability of a fault, because on the mass of a fault the
code's value is missing. The second inequality is what transfers a lower bound of the model to the
code. The proofs of the four theorems are deferred.
-/

open OracleSpec OracleComp Aeneas Aeneas.Std
open OracleComp.ProgramLogic.Relational

namespace Protocols.Realization

variable {α β γ η ε σ τ : Type}

/-- `FaultsOr x R y` expresses deterministic partial correctness: every returned value must satisfy
`R` with `y`, and a panic or non-termination satisfies the relation. Absence of faults is stated
separately: for PQXDH, `callerSteps_joint_ok` and `callerRun_noFault` state it under their
hypotheses. A protocol error that the code returns, and a Kyber decapsulation that returns another
secret, are returned values and not faults. -/
def FaultsOr (x : Result α) (R : α → β → Prop) (y : β) : Prop :=
  ∀ a, x = .ok a → R a y

/-- `Refines x R y` is a partial-correctness coupling of the distributions of `x.run` and `y`:
returned values must satisfy `R`, and a panic or non-termination satisfies the relation with every
model value. For PQXDH, `callerSteps_joint_ok` and `callerRun_noFault` address the absence of
faults under their hypotheses, while protocol errors and mismatched Kyber secrets are returned
values. -/
def Refines (x : RustOracleComp unifSpec α) (R : α → β → Prop) (y : ProbComp β) : Prop :=
  RelTriple x.run y fun v b =>
    match v with
    | .error _ => True
    | .ok a => R a b

/-- The result `v` of a step of the code, a value or an error with a state, and the result `w` of a
step of the model, a value or an error with a tag: the code's value or error, mapped by `rep`, is
the model's, and the code's state is the state `st` of the model's tag. -/
def ExitRel (rep : α → β) (st : τ → σ)
    (v : Except ε α × σ) (w : Except ε β × τ) : Prop :=
  v.1.map rep = w.1 ∧ v.2 = st w.2

/-- A deterministic computation `x` whose returned values are related to `b` refines the model
`pure b`. Proof deferred. -/
theorem refines_step (x : Result α) (R : α → β → Prop) (b : β) (h : FaultsOr x R b) :
    Refines (liftResult x) R (pure b) := by
  sorry

/-- A draw `x` refines the model that maps `f` over it, along the graph of `f`. Proof deferred. -/
theorem refines_draw (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => b = f a) (f <$> x) := by
  sorry

/-- Refinement is preserved by bind. If `x` refines `y` along `R`, and each continuation `k a`
refines `l b` along `S` for related `a` and `b`, then `x >>= k` refines `y >>= l` along `S`.
Proof deferred. -/
theorem refines_bind (x : RustOracleComp unifSpec α) (R : α → β → Prop)
    (y : ProbComp β) (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop)
    (l : β → ProbComp η) (hx : Refines x R y)
    (hk : ∀ a b, R a b → Refines (k a) S (l b)) :
    Refines (x >>= k) S (y >>= l) := by
  sorry

/-- A refinement transfers the probability of an event. If the event `p` of the code and the event
`q` of the model agree on related values, then the probability of `p` in the code is at most the
probability of `q` in the model, and the probability of `q` in the model is at most the probability
of `p` in the code plus the probability of a fault. Proof deferred. -/
theorem refines_event (x : RustOracleComp unifSpec α) (R : α → β → Prop)
    (y : ProbComp β) (h : Refines x R y) (p : α → Prop) (q : β → Prop)
    (hpq : ∀ a b, R a b → (p a ↔ q b)) :
    letI : MeasurableSpace α := ⊤
    (Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b]) ∧
    (Pr{let b ← y}[q b] ≤ Pr{let a ← x}[p a] + rustRuntime.prFail x) := by
  sorry

end Protocols.Realization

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
code.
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
`pure b`. -/
theorem refines_step (x : Result α) (R : α → β → Prop) (b : β) (h : FaultsOr x R b) :
    Refines (liftResult x) R (pure b) := by
  unfold Refines
  cases x using Result.cases with
  | ret a =>
    rw [liftResult_ok, ExceptT.run_pure]
    exact relTriple_pure_pure (h a rfl)
  | vis i k =>
    cases i with
    | fail e =>
      have hk : Result.vis (.fail e) k = (Result.fail e : Result α) := by
        rw [Result.fail_eq_vis]
        congr
        funext x
        exact x.elim
      rw [hk, liftResult_fail, ExceptT.run_throw]
      exact relTriple_pure_pure trivial
  | div =>
    rw [liftResult_div, RustOracleComp.div, ExceptT.run_throw]
    exact relTriple_pure_pure trivial

/-- A draw `x` refines the model that maps `f` over it, along the graph of `f`. -/
theorem refines_draw (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => b = f a) (f <$> x) := by
  unfold Refines
  rw [ExceptT.run_liftM]
  exact relTriple_map (relTriple_refl_of_mem_support x fun _ _ => rfl)

/-- Refinement is preserved by bind. If `x` refines `y` along `R`, and each continuation `k a`
refines `l b` along `S` for related `a` and `b`, then `x >>= k` refines `y >>= l` along `S`. -/
theorem refines_bind (x : RustOracleComp unifSpec α) (R : α → β → Prop)
    (y : ProbComp β) (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop)
    (l : β → ProbComp η) (hx : Refines x R y)
    (hk : ∀ a b, R a b → Refines (k a) S (l b)) :
    Refines (x >>= k) S (y >>= l) := by
  unfold Refines at hx ⊢
  rw [ExceptT.run_bind]
  refine relTriple_bind hx fun v b hvb => ?_
  cases v with
  | error e =>
    refine relTriple_post_mono
      (relTriple_prod (P := fun w => w = Except.error e) (Q := fun _ => True)
        (fun w hw => by simpa using hw) fun _ _ => trivial) ?_
    rintro w _ ⟨rfl, -⟩
    trivial
  | ok a =>
    exact hk a b hvb

/-- A refinement transfers the probability of an event. If the event `p` of the code and the event
`q` of the model agree on related values, then the probability of `p` in the code is at most the
probability of `q` in the model, and the probability of `q` in the model is at most the probability
of `p` in the code plus the probability of a fault. -/
theorem refines_event (x : RustOracleComp unifSpec α) (R : α → β → Prop)
    (y : ProbComp β) (h : Refines x R y) (p : α → Prop) (q : β → Prop)
    (hpq : ∀ a b, R a b → (p a ↔ q b)) :
    letI : MeasurableSpace α := ⊤
    (Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b]) ∧
    (Pr{let b ← y}[q b] ≤ Pr{let a ← x}[p a] + rustRuntime.prFail x) := by
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hx : Pr{let a ← x}[p a] = Pr{let v ← x.run}[∃ a, v = Except.ok a ∧ p a] := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
      ExceptT.evalDist_apply]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, hpa, hva⟩ => ⟨a, hva.symm, hpa⟩,
      fun ⟨a, hva, hpa⟩ => ⟨a, hpa, hva.symm⟩⟩
  have hf : rustRuntime.prFail x = Pr{let v ← x.run}[v.toBool = false] :=
    probFailure_rustRuntime x
  refine ⟨?_, ?_⟩
  · rw [hx]
    refine prEvent_le_of_relTriple h ?_
    rintro v b hvb ⟨a, rfl, hpa⟩
    exact (hpq a b hvb).1 hpa
  · calc Pr{let b ← y}[q b]
        ≤ Pr{let v ← x.run}[(∃ a, v = Except.ok a ∧ p a) ∨ v.toBool = false] := by
          refine prEvent_le_of_relTriple (relTriple_symm h) ?_
          intro b v hvb hq
          cases v with
          | error e => exact Or.inr rfl
          | ok a => exact Or.inl ⟨a, rfl, (hpq a b hvb).2 hq⟩
      _ ≤ Pr{let v ← x.run}[∃ a, v = Except.ok a ∧ p a] +
            Pr{let v ← x.run}[v.toBool = false] := prEvent_or_le _ _ _
      _ = Pr{let a ← x}[p a] + rustRuntime.prFail x := by rw [hx, hf]

end Protocols.Realization

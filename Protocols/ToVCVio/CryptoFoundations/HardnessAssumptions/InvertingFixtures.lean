/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
# An adversary that inverts the group action

Let a field `F` act on a group `G`, and let `g : G`. Given `X = a • g` and `Y = b • g`, the
adversary `invertingGapDHAdversary F` uses `Function.invFun` to pick `a'` such that `a' • g = X`,
and returns `a' • Y`. This adversary makes no oracle queries. From `a' • g = a • g`, it follows
that `a' • (b • g) = (a * b) • g`, without assuming that `a ↦ a • g` is injective. Thus
`gapDH_inverting_advantage_one` proves that this adversary wins the gap Diffie-Hellman game
`gapDHExp` with probability `1`.

Lean puts no limit on the computation of a term of type `GapDHAdversary F G`. Hence, for any
`ε < 1`, it is false that every adversary that makes no oracle queries has gap Diffie-Hellman
advantage at most `ε`. The theorem `gapDH_bounded_premise_false` proves this.

The definitions in this file are AI-written.
-/

open OracleSpec OracleComp ENNReal

namespace DiffieHellman

variable (F : Type) [Field F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G]

/-- The adversary that inverts `a ↦ a • g` on `X` using `Function.invFun` and applies the
result to `Y`. It makes no oracle queries. -/
noncomputable def invertingGapDHAdversary : GapDHAdversary F G :=
  fun g X Y => pure ((Function.invFun (fun a : F => a • g) X) • Y)

/-- The inverting adversary wins the gap Diffie-Hellman game with probability `1`. -/
theorem gapDH_inverting_advantage_one (g : G) :
    gapDHAdvantage (F := F) g (invertingGapDHAdversary F) = 1 := by
  have invFun_smul_smul : ∀ a b : F,
      Function.invFun (fun a' : F => a' • g) (a • g) • (b • g) = (a * b) • g := by
    intro a b
    have h : Function.invFun (fun a' : F => a' • g) (a • g) • g = a • g :=
      Function.invFun_eq (f := fun a' : F => a' • g) ⟨a, rfl⟩
    calc Function.invFun (fun a' : F => a' • g) (a • g) • (b • g)
        = b • (Function.invFun (fun a' : F => a' • g) (a • g) • g) := by
          rw [smul_smul, smul_smul, mul_comm]
      _ = b • (a • g) := by rw [h]
      _ = (a * b) • g := by rw [smul_smul, mul_comm]
  unfold gapDHAdvantage
  rw [(prEvent_eq_one_iff _ _).2]
  · simp
  intro x hx
  simp only [gapDHExp, invertingGapDHAdversary, simulateQ_pure, pure_bind,
    invFun_smul_smul] at hx
  simpa using hx

/-- For `ε < 1`, it is false that every adversary that makes no oracle queries has gap
Diffie-Hellman advantage at most `ε`. -/
theorem gapDH_bounded_premise_false (g : G) (ε : ℝ) (hε : ε < 1) :
    ¬ ∀ D : GapDHAdversary F G,
        (∀ g' X Y : G, (D g' X Y).IsQueryBoundP (fun _ => True) 0) →
        gapDHAdvantage (F := F) g D ≤ ε := by
  intro h
  have hle := h (invertingGapDHAdversary F) (fun _ _ _ => isQueryBoundP_pure _ _ _)
  rw [gapDH_inverting_advantage_one] at hle
  linarith

end DiffieHellman

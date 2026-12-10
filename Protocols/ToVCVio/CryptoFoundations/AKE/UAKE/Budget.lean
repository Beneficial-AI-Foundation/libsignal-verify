/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Partnering

/-!
# Query budgets of a UAKE adversary

A budget bounds the number of queries of each kind that a UAKE adversary makes in each stage:
`openT`, `stepT`, `stepChallenge`, `revealT`, and uniform sampling. `PhaseBudget` holds the five
bounds of one stage. `Budget` holds the bounds `ch` of the challenge stage and `po` of the
key-distinguishing stage. `Adversary.Within A β` states that every run of each stage of `A` makes
at most the number of queries of each kind allowed by `β`. The definition uses `IsQueryBoundP` on
the query index type `ℕ ⊕ Op W` of `unifSpec + oracleSpec K W`. In the key-distinguishing stage,
the challenge session is already done, so a `stepChallenge` query steps no party. The field
`β.po.challenges` still bounds the number of these queries.

`Adversary.Within.mono` shows that a larger budget still bounds the adversary.
`Adversary.Within.opensAtMostPerPhase` derives the opening bound `Adversary.OpensAtMostPerPhase`
of `Partnering.lean` from a budget. `Adversary.Within` generalizes that bound, which has the body
of `Adversary.OpensAtMost` of Galois Inc., to all five kinds of queries.
-/

open OracleSpec OracleComp

namespace AKE.UAKE

/-- The query bounds of one stage of a UAKE adversary. -/
structure PhaseBudget where
  /-- The number of `openT` queries. -/
  opens : ℕ
  /-- The number of `stepT` queries. -/
  steps : ℕ
  /-- The number of `stepChallenge` queries. -/
  challenges : ℕ
  /-- The number of `revealT` queries. -/
  reveals : ℕ
  /-- The number of uniform-sampling queries. -/
  unif : ℕ

/-- The query bounds of a UAKE adversary: `ch` for its challenge stage and `po` for its
key-distinguishing stage. -/
structure Budget where
  /-- The bounds of the challenge stage. -/
  ch : PhaseBudget
  /-- The bounds of the key-distinguishing stage. -/
  po : PhaseBudget

/-- The stage budget with every bound `0`. -/
def PhaseBudget.zero : PhaseBudget := ⟨0, 0, 0, 0, 0⟩

/-- The budget with every bound `0`. -/
def Budget.zero : Budget := ⟨PhaseBudget.zero, PhaseBudget.zero⟩

/-- Each bound of `b` is at most the matching bound of `b'`. -/
def PhaseBudget.Le (b b' : PhaseBudget) : Prop :=
  b.opens ≤ b'.opens ∧ b.steps ≤ b'.steps ∧ b.challenges ≤ b'.challenges ∧
    b.reveals ≤ b'.reveals ∧ b.unif ≤ b'.unif

/-- Each stage budget of `β` is at most the matching stage budget of `β'`. -/
def Budget.Le (β β' : Budget) : Prop := β.ch.Le β'.ch ∧ β.po.Le β'.po

/-- The query is an `openT` query. -/
abbrev IsOpenQuery {W : Type} (i : ℕ ⊕ Op W) : Prop := (i matches Sum.inr .openT) = true

/-- The query is a `stepT` query. -/
abbrev IsStepQuery {W : Type} (i : ℕ ⊕ Op W) : Prop := (i matches Sum.inr (.stepT _ _)) = true

/-- The query is a `stepChallenge` query. -/
abbrev IsChallengeQuery {W : Type} (i : ℕ ⊕ Op W) : Prop :=
  (i matches Sum.inr (.stepChallenge _)) = true

/-- The query is a `revealT` query. -/
abbrev IsRevealQuery {W : Type} (i : ℕ ⊕ Op W) : Prop := (i matches Sum.inr (.revealT _)) = true

/-- The query is a uniform-sampling query. -/
abbrev IsUnifQuery {W : Type} (i : ℕ ⊕ Op W) : Prop := (i matches Sum.inl _) = true

/-- Every run of `oa` makes at most the number of queries of each kind that `b` allows. -/
def WithinPhase {K W α : Type} (oa : OracleComp (unifSpec + oracleSpec K W) α)
    (b : PhaseBudget) : Prop :=
  oa.IsQueryBoundP IsOpenQuery b.opens ∧ oa.IsQueryBoundP IsStepQuery b.steps ∧
    oa.IsQueryBoundP IsChallengeQuery b.challenges ∧
    oa.IsQueryBoundP IsRevealQuery b.reveals ∧ oa.IsQueryBoundP IsUnifQuery b.unif

/-- Every run of the challenge stage of `A` is within `β.ch`, and every run of its
key-distinguishing stage is within `β.po`. -/
def Adversary.Within {m : Type → Type} {K UK TK W : Type} {proto : Scheme m K UK TK W}
    (A : Adversary proto) (β : Budget) : Prop :=
  (∀ uk w, WithinPhase (A.challenge uk w) β.ch) ∧ (∀ st k, WithinPhase (A.post st k) β.po)

/-- A larger stage budget also bounds the computation. -/
theorem WithinPhase.mono {K W α : Type} {oa : OracleComp (unifSpec + oracleSpec K W) α}
    {b b' : PhaseBudget} (h : WithinPhase oa b) (hle : b.Le b') : WithinPhase oa b' :=
  ⟨h.1.mono hle.1, h.2.1.mono hle.2.1, h.2.2.1.mono hle.2.2.1, h.2.2.2.1.mono hle.2.2.2.1,
    h.2.2.2.2.mono hle.2.2.2.2⟩

/-- A larger budget also bounds the adversary. -/
theorem Adversary.Within.mono {m : Type → Type} {K UK TK W : Type}
    {proto : Scheme m K UK TK W} {A : Adversary proto} {β β' : Budget}
    (h : A.Within β) (hle : β.Le β') : A.Within β' :=
  ⟨fun uk w => (h.1 uk w).mono hle.1, fun st k => (h.2 st k).mono hle.2⟩

/-- A budget bounds the `openT` queries of each stage by the larger of its two opening
bounds. -/
theorem Adversary.Within.opensAtMostPerPhase {m : Type → Type} {K UK TK W : Type}
    {proto : Scheme m K UK TK W} {A : Adversary proto} {β : Budget} (h : A.Within β) :
    A.OpensAtMostPerPhase (max β.ch.opens β.po.opens) :=
  ⟨fun uk w => (h.1 uk w).1.mono (le_max_left _ _),
    fun st k => (h.2 st k).1.mono (le_max_right _ _)⟩

end AKE.UAKE

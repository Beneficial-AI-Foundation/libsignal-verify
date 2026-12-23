/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Games

/-!
# Union bounds on the bad events

`prEvent_or_le_add_and_not` bounds the probability of `A ∨ B` by the probability of `A` plus the
probability of `B` without `A`. The bounds `badProb_dh_le_aux` and `badProb_pq_le_aux` apply it to
the bad events of each notion in its logged run, and pass to real numbers, where every term is a
probability and hence finite.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace Union

/-- The probability of `A ∨ B` is at most the probability of `A` plus the probability of `B`
without `A`. -/
theorem prEvent_or_le_add_and_not {γ : Type} (mx : ProbComp γ) (A B : γ → Prop) :
    Pr{let x ← mx}[A x ∨ B x] ≤ Pr{let x ← mx}[A x] + Pr{let x ← mx}[B x ∧ ¬ A x] :=
  (prEvent_mono mx _ _ fun x h => by
    by_cases hA : A x
    · exact Or.inl hA
    · exact Or.inr ⟨h.resolve_left hA, hA⟩).trans (prEvent_or_le mx _ _)

/-- The same bound for Boolean events. -/
theorem prEvent_bor_le {γ : Type} (mx : ProbComp γ) (a b : γ → Bool) :
    Pr{let x ← mx}[(a x || b x) = true] ≤
      Pr{let x ← mx}[a x = true] + Pr{let x ← mx}[(b x && !a x) = true] :=
  (prEvent_mono mx _ _ fun x h => by
    simpa only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] using h).trans
    ((prEvent_or_le_add_and_not mx (fun x => a x = true) (fun x => b x = true)).trans
      (add_le_add le_rfl (prEvent_mono mx _ _ fun x h => by simpa using h)))

/-- Passing a bound `x ≤ y + z` with finite `y` and `z` to real numbers. -/
theorem toReal_le_add {x y z : ℝ≥0∞} (hy : y ≠ ⊤) (hz : z ≠ ⊤) (h : x ≤ y + z) :
    x.toReal ≤ y.toReal + z.toReal := by
  rw [← toReal_add hy hz]
  exact toReal_mono (add_ne_top.2 ⟨hy, hz⟩) h

/-- A probability is finite. -/
theorem prEvent_ne_top {γ : Type} (mx : ProbComp γ) (E : γ → Prop) :
    Pr{let x ← mx}[E x] ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top (prEvent_le_one _)

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- Union bound on the bad events of the Diffie-Hellman notion: `sigBad`, and `preHit` without
`sigBad`. -/
theorem badProb_dh_le_aux (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    badProb o ae prm msg hasOPK kind .dh A ≤
      sigBadProb o ae prm msg hasOPK kind .dh A + preHitProb o ae prm msg hasOPK kind A := by
  simp only [badProb, sigBadProb, preHitProb]
  exact toReal_le_add (prEvent_ne_top _ _) (prEvent_ne_top _ _) (prEvent_bor_le _ _ _)

/-- Union bound on the bad events of the post-quantum notion: `sigBad`, `coll`, and `decapsErr`
without either. -/
theorem badProb_pq_le_aux (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    badProb o ae prm msg hasOPK kind .pq A ≤
      sigBadProb o ae prm msg hasOPK kind .pq A + collProb o ae prm msg hasOPK kind A +
        decapsErrProb o ae prm msg hasOPK kind A := by
  simp only [badProb, sigBadProb, collProb, decapsErrProb]
  set mx := loggedRun o ae prm msg hasOPK kind .pq A
  have h1 := prEvent_bor_le mx
    (fun x => sigBad kind x.1.tk x.1.envCh || coll kind x.1.envCh x.1.envPo)
    (fun x => decapsErr o x.1.tk x.1.envPo x.2)
  have h2 := prEvent_or_le mx (fun x => sigBad kind x.1.tk x.1.envCh = true)
    (fun x => coll kind x.1.envCh x.1.envPo = true)
  have h3 : Pr{let x ← mx}[(sigBad kind x.1.tk x.1.envCh ||
      coll kind x.1.envCh x.1.envPo) = true] ≤
      Pr{let x ← mx}[sigBad kind x.1.tk x.1.envCh = true] +
        Pr{let x ← mx}[coll kind x.1.envCh x.1.envPo = true] :=
    (prEvent_mono mx _ _ fun x h => by simpa only [Bool.or_eq_true] using h).trans h2
  have hle := h1.trans (add_le_add h3 le_rfl)
  rw [← toReal_add (prEvent_ne_top _ _) (prEvent_ne_top _ _)]
  exact toReal_le_add (add_ne_top.2 ⟨prEvent_ne_top _ _, prEvent_ne_top _ _⟩)
    (prEvent_ne_top _ _) hle

end Union

end Protocols.Models.PQXDHGen.UAKE

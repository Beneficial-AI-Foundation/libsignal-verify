/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Until-bad comparisons and frozen marks for stateful simulations

`bind_bridge` compares two two-stage computations on every event that excludes a bad mark, when
the first stages agree off the mark, the second stages agree off the mark from every good
reachable input, and the mark persists. `untilBad_inv` lifts this to two simulations over a
common state whose steps agree off `bad` and for which `bad` is absorbing on an invariant.
`prEvent_bad_eq` and `prEvent_le_add_bad` turn such an agreement into equal bad mass and into the
bound `Pr[O] ≤ Pr'[O] + Pr'[bad]`.

A frozen mark `g : σ → Option β` is `none` until one step sets it and never changes after.
`prEvent_bind_frozen_eq` and `prEvent_simulateQ_frozen_eq` show that two computations put the same
mass on each final mark value when they agree on every event that keeps the mark unset and put
the same mass on each newly set value.
-/
open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace OracleComp

/-- Two measures that agree on every subset of `G` give the same integral to every function
that vanishes off `G`. -/
theorem lintegral_eq_of_restrict_good {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    (G : Set α) (hG : MeasurableSet G)
    (hμν : ∀ A, MeasurableSet A → μ (A ∩ G) = ν (A ∩ G)) (φ : α → ℝ≥0∞) :
    ∫⁻ a, G.indicator φ a ∂μ = ∫⁻ a, G.indicator φ a ∂ν := by
  have hres : μ.restrict G = ν.restrict G := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hμν A hA]
  rw [lintegral_indicator hG, lintegral_indicator hG, hres]

variable {α β : Type}

/-- An event after a bind, as an integral over the first stage. -/
theorem prEvent_bind_two (mx : ProbComp α) (f : α → ProbComp β) (E : α → β → Prop) :
    Pr{let a ← mx; let b ← f a}[E a b] =
      (letI : MeasurableSpace α := ⊤; ∫⁻ a, Pr{let b ← f a}[E a b] ∂𝒟[mx]) := by
  let _ : MeasurableSpace α := ⊤
  have h : Pr{let a ← mx; let b ← f a}[E a b] = prEvent (mx >>= fun a => (E a) <$> f a) := rfl
  rw [h, prEvent_bind_of_discrete]

/-- The two-stage bridge on reachable outputs with a shared invariant. -/
theorem bind_bridge (mx₁ mx₂ : ProbComp α) (f₁ f₂ : α → ProbComp β)
    (Inv badA : α → Prop) (badB : α → β → Prop)
    (hInv₁ : ∀ a ∈ support mx₁, Inv a) (hInv₂ : ∀ a ∈ support mx₂, Inv a)
    (h₁ : ∀ q : α → Prop, Pr{let a ← mx₁}[q a ∧ ¬badA a] = Pr{let a ← mx₂}[q a ∧ ¬badA a])
    (h₂ : ∀ a, Inv a → ¬badA a → ∀ q : β → Prop,
      Pr{let b ← f₁ a}[q b ∧ ¬badB a b] = Pr{let b ← f₂ a}[q b ∧ ¬badB a b])
    (hm₁ : ∀ a ∈ support mx₁, badA a → ∀ b ∈ support (f₁ a), badB a b)
    (hm₂ : ∀ a ∈ support mx₂, badA a → ∀ b ∈ support (f₂ a), badB a b)
    (q : α → β → Prop) :
    Pr{let a ← mx₁; let b ← f₁ a}[q a b ∧ ¬badB a b] =
      Pr{let a ← mx₂; let b ← f₂ a}[q a b ∧ ¬badB a b] := by
  let _ : MeasurableSpace α := ⊤
  rw [prEvent_bind_two, prEvent_bind_two]
  -- the good reachable first-stage outputs
  let G : Set α := {a | Inv a ∧ ¬badA a}
  let ψ : α → ℝ≥0∞ := fun a => Pr{let b ← f₁ a}[q a b ∧ ¬badB a b]
  -- a marked reachable output scores zero
  have hzero : ∀ (f : α → ProbComp β) (a : α), (∀ b ∈ support (f a), badB a b) →
      Pr{let b ← f a}[q a b ∧ ¬badB a b] = 0 := by
    intro f a hb
    rw [prEvent_eq_zero_iff]
    intro b hb' hq
    exact hq.2 (hb b hb')
  have hside₁ : ∀ a ∈ support mx₁, Pr{let b ← f₁ a}[q a b ∧ ¬badB a b] = G.indicator ψ a := by
    intro a ha
    by_cases hbad : badA a
    · rw [Set.indicator_of_notMem (show a ∉ G from fun h => h.2 hbad),
        hzero f₁ a (hm₁ a ha hbad)]
    · rw [Set.indicator_of_mem (show a ∈ G from ⟨hInv₁ a ha, hbad⟩)]
  have hside₂ : ∀ a ∈ support mx₂, Pr{let b ← f₂ a}[q a b ∧ ¬badB a b] = G.indicator ψ a := by
    intro a ha
    by_cases hbad : badA a
    · rw [Set.indicator_of_notMem (show a ∉ G from fun h => h.2 hbad),
        hzero f₂ a (hm₂ a ha hbad)]
    · rw [Set.indicator_of_mem (show a ∈ G from ⟨hInv₂ a ha, hbad⟩)]
      exact (h₂ a (hInv₂ a ha) hbad (q a)).symm
  calc ∫⁻ a, Pr{let b ← f₁ a}[q a b ∧ ¬badB a b] ∂𝒟[mx₁]
      = ∫⁻ a, G.indicator ψ a ∂𝒟[mx₁] :=
        lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx₁ hside₁)
    _ = ∫⁻ a, G.indicator ψ a ∂𝒟[mx₂] := by
        refine lintegral_eq_of_restrict_good _ _ G MeasurableSet.of_discrete
          (fun A _ => ?_) ψ
        have e₁ := prEvent_eq_evalDist_of_discrete mx₁ fun a => (a ∈ A ∧ Inv a) ∧ ¬badA a
        have e₂ := prEvent_eq_evalDist_of_discrete mx₂ fun a => (a ∈ A ∧ Inv a) ∧ ¬badA a
        have hset : A ∩ G = {a | (a ∈ A ∧ Inv a) ∧ ¬badA a} := by
          ext a
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, G]
          tauto
        rw [hset, ← e₁, ← e₂]
        exact h₁ fun a => a ∈ A ∧ Inv a
    _ = ∫⁻ a, Pr{let b ← f₂ a}[q a b ∧ ¬badB a b] ∂𝒟[mx₂] :=
        (lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx₂ hside₂)).symm

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- Two simulations over a common state agree on every event that excludes `bad`, when their
steps agree off `bad` from every reachable state satisfying `inv`, and `bad` is absorbing on
`inv`. -/
theorem untilBad_inv (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (inv bad : σ → Prop)
    (hinv₁ : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hinv₂ : ∀ t s, inv s → ∀ z ∈ support ((impl₂ t).run s), inv z.2)
    (h_agree : ∀ t s, inv s → ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] = Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_abs₁ : ∀ t s, inv s → bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_abs₂ : ∀ t s, inv s → bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[p z ∧ ¬bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s}[p z ∧ ¬bad z.2] := by
  -- `inv ∧ bad` is preserved along a whole simulation
  have hstay : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
      (∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2) →
      (∀ t s, inv s → bad s → ∀ z ∈ support ((impl t).run s), bad z.2) →
      ∀ (oa : OracleComp spec α) s, inv s → bad s →
        ∀ w ∈ support ((simulateQ impl oa).run s), bad w.2 := by
    intro impl hi ha oa s hs hb w hw
    exact (simulateQ_run_preserves_inv_of_query impl (fun s => inv s ∧ bad s)
      (fun t s h z hz => ⟨hi t s h.1 z hz, ha t s h.1 h.2 z hz⟩) oa s ⟨hs, hb⟩ w hw).2
  induction oa using OracleComp.inductionOn generalizing s p with
  | pure a => rfl
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    have key := bind_bridge ((impl₁ t).run s) ((impl₂ t).run s)
      (fun z => (simulateQ impl₁ (k z.1)).run z.2) (fun z => (simulateQ impl₂ (k z.1)).run z.2)
      (fun z => inv z.2) (fun z => bad z.2) (fun _ w => bad w.2)
      (hinv₁ t s hs) (hinv₂ t s hs)
      (fun q => by
        by_cases hb : bad s
        · rw [(prEvent_eq_zero_iff _ _).2 (fun z hz h => h.2 (h_abs₁ t s hs hb z hz)),
            (prEvent_eq_zero_iff _ _).2 (fun z hz h => h.2 (h_abs₂ t s hs hb z hz))]
        · exact h_agree t s hs hb q)
      (fun z hz _ q => ih z.1 z.2 hz q)
      (fun z hz hb w hw => hstay impl₁ hinv₁ h_abs₁ _ _ (hinv₁ t s hs z hz) hb w hw)
      (fun z hz hb w hw => hstay impl₂ hinv₂ h_abs₂ _ _ (hinv₂ t s hs z hz) hb w hw)
      (fun _ w => p w)
    simpa [map_bind] using key

/-- Equal bad mass: the complement of `bad` has the same probability. -/
theorem prEvent_bad_eq {γ : Type} (mx₁ mx₂ : ProbComp γ) (bad : γ → Prop)
    (h : Pr{let z ← mx₁}[True ∧ ¬bad z] = Pr{let z ← mx₂}[True ∧ ¬bad z]) :
    Pr{let z ← mx₁}[bad z] = Pr{let z ← mx₂}[bad z] := by
  have h' : Pr{let z ← mx₁}[¬bad z] = Pr{let z ← mx₂}[¬bad z] := by simpa using h
  have n₁ := prEvent_not_eq_one_sub mx₁ fun z => ¬bad z
  have n₂ := prEvent_not_eq_one_sub mx₂ fun z => ¬bad z
  simp only [not_not] at n₁ n₂
  rw [n₁, n₂, h']

/-- Coefficient one: an event of the first run is at most its probability in the second run plus
the bad mass of the second run. -/
theorem prEvent_le_add_bad {γ : Type} (mx₁ mx₂ : ProbComp γ) (bad O : γ → Prop)
    (hgood : ∀ q : γ → Prop, Pr{let z ← mx₁}[q z ∧ ¬bad z] = Pr{let z ← mx₂}[q z ∧ ¬bad z]) :
    Pr{let z ← mx₁}[O z] ≤ Pr{let z ← mx₂}[O z] + Pr{let z ← mx₂}[bad z] := by
  let _ : MeasurableSpace γ := ⊤
  have hbad := prEvent_bad_eq mx₁ mx₂ bad (hgood fun _ => True)
  calc Pr{let z ← mx₁}[O z]
      ≤ Pr{let z ← mx₁}[O z ∧ ¬bad z] + Pr{let z ← mx₁}[bad z] := by
        rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
          prEvent_eq_evalDist_of_discrete]
        refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
        by_cases hb : bad z
        · exact Or.inr hb
        · exact Or.inl ⟨hz, hb⟩
    _ = Pr{let z ← mx₂}[O z ∧ ¬bad z] + Pr{let z ← mx₂}[bad z] := by rw [hgood O, hbad]
    _ ≤ Pr{let z ← mx₂}[O z] + Pr{let z ← mx₂}[bad z] := by
        gcongr
        exact prEvent_mono _ _ _ fun z h => h.1

section Frozen
variable {β γ' : Type}

/-- **Frozen mark across one bind.** Two two-stage computations put the same mass on each final
mark value when the prefix mark persists, the unmarked prefixes agree, the prefix marks have
equal mass, and the continuations put equal mass on each newly set value. -/
theorem prEvent_bind_frozen_eq {γ δ : Type} (mx₁ mx₂ : ProbComp γ) (f₁ f₂ : γ → ProbComp δ)
    (gA : γ → Option β) (gB : δ → Option β) (Inv : γ → Prop)
    (hInv₁ : ∀ a ∈ support mx₁, Inv a) (hInv₂ : ∀ a ∈ support mx₂, Inv a)
    (hpers₁ : ∀ a ∈ support mx₁, ∀ w, gA a = some w → ∀ b ∈ support (f₁ a), gB b = some w)
    (hpers₂ : ∀ a ∈ support mx₂, ∀ w, gA a = some w → ∀ b ∈ support (f₂ a), gB b = some w)
    (hpre : ∀ q : γ → Prop,
      Pr{let a ← mx₁}[q a ∧ gA a = none] = Pr{let a ← mx₂}[q a ∧ gA a = none])
    (hmark : ∀ w, Pr{let a ← mx₁}[gA a = some w] = Pr{let a ← mx₂}[gA a = some w])
    (hcont : ∀ a, Inv a → gA a = none → ∀ w,
      Pr{let b ← f₁ a}[gB b = some w] = Pr{let b ← f₂ a}[gB b = some w])
    (v : β) :
    Pr{let a ← mx₁; let b ← f₁ a}[gB b = some v] =
      Pr{let a ← mx₂; let b ← f₂ a}[gB b = some v] := by
  classical
  let _ : MeasurableSpace γ := ⊤
  have e : ∀ (mx : ProbComp γ) (f : γ → ProbComp δ),
      Pr{let a ← mx; let b ← f a}[gB b = some v] =
        ∫⁻ a, Pr{let b ← f a}[gB b = some v] ∂𝒟[mx] := fun mx f => by
    have h : Pr{let a ← mx; let b ← f a}[gB b = some v] =
        prEvent (mx >>= fun a => (fun b => gB b = some v) <$> f a) := rfl
    rw [h, prEvent_bind_of_discrete]
  let U : Set γ := {a | Inv a ∧ gA a = none}
  let M : Set γ := {a | gA a = some v}
  let φ : γ → ℝ≥0∞ := fun a => Pr{let b ← f₁ a}[gB b = some v]
  -- on the support, the continuation's mass is `φ` off the mark, `1` on `v`, `0` on another value
  have side : ∀ (mx : ProbComp γ) (f : γ → ProbComp δ), (∀ a ∈ support mx, Inv a) →
      (∀ a ∈ support mx, ∀ w, gA a = some w → ∀ b ∈ support (f a), gB b = some w) →
      (∀ a, Inv a → gA a = none → Pr{let b ← f a}[gB b = some v] = φ a) →
      ∀ a ∈ support mx, Pr{let b ← f a}[gB b = some v] = U.indicator φ a + M.indicator 1 a := by
    intro mx f hI hP hφ a ha
    rcases hg : gA a with _ | w
    · rw [Set.indicator_of_mem (show a ∈ U from ⟨hI a ha, hg⟩),
        Set.indicator_of_notMem (show a ∉ M by simp [M, hg]), add_zero]
      exact hφ a (hI a ha) hg
    · rw [Set.indicator_of_notMem (show a ∉ U by simp [U, hg]), zero_add]
      by_cases hw : w = v
      · subst hw
        rw [Set.indicator_of_mem (show a ∈ M from hg), Pi.one_apply]
        exact OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun b hb => hP a ha _ hg b hb
      · rw [Set.indicator_of_notMem (show a ∉ M by simp [M, hg, hw])]
        refine (OracleComp.prEvent_eq_zero_iff _ _).2 fun b hb h => hw ?_
        rw [hP a ha _ hg b hb] at h
        exact Option.some_injective _ h
  have total : ∀ (mx : ProbComp γ), (∀ A : Set γ, Pr{let a ← mx}[a ∈ A ∧ gA a = none] =
      Pr{let a ← mx₁}[a ∈ A ∧ gA a = none]) → Pr{let a ← mx}[gA a = some v] =
      Pr{let a ← mx₁}[gA a = some v] →
      ∫⁻ a, (U.indicator φ a + M.indicator 1 a) ∂𝒟[mx] =
        ∫⁻ a, (U.indicator φ a + M.indicator 1 a) ∂𝒟[mx₁] := by
    intro mx hA hM
    rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
      lintegral_indicator_one MeasurableSet.of_discrete,
      lintegral_indicator_one MeasurableSet.of_discrete]
    congr 1
    · refine lintegral_eq_of_restrict_good _ _ U MeasurableSet.of_discrete (fun A _ => ?_) φ
      have hset : A ∩ U = {a | (a ∈ A ∧ Inv a) ∧ gA a = none} := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, U]; tauto
      rw [hset, ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
      exact hA {a | a ∈ A ∧ Inv a}
    · rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
      exact hM
  rw [e, e, lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx₁
      (side mx₁ f₁ hInv₁ hpers₁ fun _ _ _ => rfl)),
    lintegral_congr_ae (ae_evalDist_of_forall_mem_support mx₂
      (side mx₂ f₂ hInv₂ hpers₂ fun a hI hn => (hcont a hI hn v).symm))]
  exact (total mx₂ (fun A => (hpre fun a => a ∈ A).symm) (hmark v).symm).symm

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}

/-- **Frozen mark across a simulation.** Two simulations over a common state put the same mass on
each final mark value when their steps agree on every event that keeps the mark unset, put the
same mass on each newly fired value, and keep a set mark. -/
theorem prEvent_simulateQ_frozen_eq (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (inv : σ → Prop) (g : σ → Option β)
    (hinv₁ : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hinv₂ : ∀ t s, inv s → ∀ z ∈ support ((impl₂ t).run s), inv z.2)
    (hfrozen₁ : ∀ t s w, inv s → g s = some w → ∀ z ∈ support ((impl₁ t).run s), g z.2 = some w)
    (hfrozen₂ : ∀ t s w, inv s → g s = some w → ∀ z ∈ support ((impl₂ t).run s), g z.2 = some w)
    (hagree : ∀ t s, inv s → g s = none → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ g z.2 = none] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ g z.2 = none])
    (hfire : ∀ t s, inv s → g s = none → ∀ w,
      Pr{let z ← (impl₁ t).run s}[g z.2 = some w] = Pr{let z ← (impl₂ t).run s}[g z.2 = some w])
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (v : β) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[g z.2 = some v] =
      Pr{let z ← (simulateQ impl₂ oa).run s}[g z.2 = some v] := by
  classical
  -- a set mark persists along a whole run
  have stay : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
      (∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2) →
      (∀ t s w, inv s → g s = some w → ∀ z ∈ support ((impl t).run s), g z.2 = some w) →
      ∀ (oa : OracleComp spec α) s w, inv s → g s = some w →
        ∀ z ∈ support ((simulateQ impl oa).run s), g z.2 = some w := by
    intro impl hi hf oa s w hs hw z hz
    exact (simulateQ_run_preserves_inv_of_query impl (fun s => inv s ∧ g s = some w)
      (fun t s h z hz => ⟨hi t s h.1 z hz, hf t s w h.1 h.2 z hz⟩) oa s ⟨hs, hw⟩ z hz).2
  induction oa using OracleComp.inductionOn generalizing s v with
  | pure a => rfl
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    have key := prEvent_bind_frozen_eq ((impl₁ t).run s) ((impl₂ t).run s)
      (fun z => (simulateQ impl₁ (k z.1)).run z.2) (fun z => (simulateQ impl₂ (k z.1)).run z.2)
      (fun z => g z.2) (fun w => g w.2) (fun z => inv z.2)
      (hinv₁ t s hs) (hinv₂ t s hs)
      (fun z hz w hw b hb => stay impl₁ hinv₁ hfrozen₁ _ _ w (hinv₁ t s hs z hz) hw b hb)
      (fun z hz w hw b hb => stay impl₂ hinv₂ hfrozen₂ _ _ w (hinv₂ t s hs z hz) hw b hb)
      (fun q => by
        rcases hg : g s with _ | w₀
        · exact hagree t s hs hg q
        · rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz h => by
              rw [hfrozen₁ t s w₀ hs hg z hz] at h; simp at h,
            (OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz h => by
              rw [hfrozen₂ t s w₀ hs hg z hz] at h; simp at h])
      (fun w => by
        rcases hg : g s with _ | w₀
        · exact hfire t s hs hg w
        · by_cases hw : w₀ = w
          · subst hw
            rw [OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun z hz =>
                hfrozen₁ t s w₀ hs hg z hz,
              OracleComp.prEvent_eq_one_of_forall_mem_support _ _ fun z hz =>
                hfrozen₂ t s w₀ hs hg z hz]
          · rw [(OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz h => hw (by
                rw [hfrozen₁ t s w₀ hs hg z hz] at h; exact Option.some_injective _ h),
              (OracleComp.prEvent_eq_zero_iff _ _).2 fun z hz h => hw (by
                rw [hfrozen₂ t s w₀ hs hg z hz] at h; exact Option.some_injective _ h)])
      (fun z hz _ w => ih z.1 z.2 hz w) v
    simpa only [map_bind] using key

end Frozen

end OracleComp

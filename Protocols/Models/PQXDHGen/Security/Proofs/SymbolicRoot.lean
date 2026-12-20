/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.OracleComp.SimSemantics.UntilBad
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Weighted marginals of a two-stage game with a symbolic root

A `SymGame` runs a handler family `impl ρ` over a state in which one key is stored only as a
token; `ρ` interprets the token. World `b` draws `ρ`, runs the challenge stage, draws a
replacement key `K1` only when Alice output a key, delivers `if b then K1 else K0`, where `K0` is
Alice's output read from the boundary state (no key, a concrete fallback key, or the token), and
runs the post stage.

When every step other than a reveal of a token-positioned key is the same for all
interpretations, and such a reveal sets an absorbing mark `bad` (`SymGame.Good`):
* `world_prefix`: each event of the boundary pair has the same probability in both worlds;
* `world_none`: on `K0 = none` both worlds have the same distribution;
* `world_spare`: the conditional draw of `K1` equals an unconditional draw made in advance;
* `world_sym_noReveal`: on `K0 = sym` without a reveal both worlds have the same distribution;
  world `1` is rewritten by exchanging the two independent keys, and the two runs then differ only
  in the interpretation of the token;
* `symroot_weighted_marginal`: for the game that draws `b` and a final coin and outputs the coin
  under a mask and `guess == b` otherwise, and a weight `W` read at the boundary,
  `4 Pr[out ∧ W]` is within `N₀ + N₁` of `2 Pr[W]`, where `N_b` is the mass in world `b` of the
  token runs with a reveal and the charged event `Nq`. The mask must hold on every fallback run
  and on every token run with a reveal outside `Nq`.
-/

open MeasureTheory OracleSpec OracleComp
open scoped ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace SymbolicRoot

variable {α β : Type}
variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- `inv ∧ bad` persists along a whole simulation. -/
theorem bad_stays (impl : QueryImpl spec (StateT σ ProbComp)) (inv bad : σ → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (habs : ∀ t s, inv s → bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) (hb : bad s) :
    ∀ w ∈ support ((simulateQ impl oa).run s), bad w.2 := fun w hw =>
  (simulateQ_run_preserves_inv_of_query impl (fun s => inv s ∧ bad s)
    (fun t s h z hz => ⟨hinv t s h.1 z hz, habs t s h.1 h.2 z hz⟩) oa s ⟨hs, hb⟩ w hw).2

/-- `inv` persists along a whole simulation. -/
theorem inv_stays (impl : QueryImpl spec (StateT σ ProbComp)) (inv : σ → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (oa : OracleComp spec α) (s : σ) (hs : inv s) :
    ∀ w ∈ support ((simulateQ impl oa).run s), inv w.2 :=
  simulateQ_run_preserves_inv_of_query impl inv hinv oa s hs

/-! ## The symbolic world -/

/-- Alice's output at the stage boundary, read from the token state: no key, a concrete fallback
key, or the root token. -/
inductive K0Kind (K : Type) where
  | none
  | fallback (k : K)
  | sym

/-- Alice's output key when the root token is interpreted by `ρ`. -/
def K0Kind.key {K : Type} (ρ : K) : K0Kind K → Option K
  | .none => Option.none
  | .fallback k => some k
  | .sym => some ρ

/-- A two-stage game over a token state. -/
structure SymGame (ι : Type) (spec : OracleSpec.{0, 0} ι) (σ A K : Type) where
  /-- The handler under the interpretation `ρ` of the root token. -/
  impl : K → QueryImpl spec (StateT σ ProbComp)
  /-- The challenge-stage adversary. -/
  chal : OracleComp spec A
  /-- The post-stage adversary, given its state and the test key. -/
  post : A → Option K → OracleComp spec Bool
  /-- The initial token state. -/
  s₀ : σ
  /-- The stage-boundary map (`challengeDone := true`). -/
  bnd : σ → σ
  /-- Alice's output kind at the boundary. -/
  kind : σ → K0Kind K

namespace SymGame

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ A K : Type} [SampleableType K]
variable (G : SymGame ι spec σ A K)

/-- The challenge stage under the interpretation `ρ`. -/
def chalRun (ρ : K) : ProbComp (A × σ) := (simulateQ (G.impl ρ) G.chal).run G.s₀

/-- The post stage from the boundary state of `z`, with test key `Kb`. -/
def postRun (ρ : K) (z : A × σ) (Kb : Option K) : ProbComp (Bool × σ) :=
  (simulateQ (G.impl ρ) (G.post z.1 Kb)).run (G.bnd z.2)

/-- The replacement key, drawn only when Alice output a key. -/
def k1Draw (ρ : K) (z : A × σ) : ProbComp (Option K) :=
  if ((G.kind z.2).key ρ).isNone then pure none else some <$> ($ᵗ K)

/-- The test key of world `b`. -/
def testKey (b : Bool) (ρ : K) (z : A × σ) (K1 : Option K) : Option K :=
  if b then K1 else (G.kind z.2).key ρ

/-- World `b`. The observable is the boundary pair and the post pair. -/
def world (b : Bool) : ProbComp ((A × σ) × (Bool × σ)) :=
  ($ᵗ K) >>= fun ρ => G.chalRun ρ >>= fun z =>
    (fun w => (z, w)) <$> (G.k1Draw ρ z >>= fun K1 => G.postRun ρ z (G.testKey b ρ z K1))

/-- Every event of the boundary pair has the same probability in both worlds: the challenge
stage does not read `b`, and the rest is lossless. -/
theorem world_prefix (b : Bool) (Q : A × σ → Prop) :
    Pr{let y ← G.world b}[Q y.1] = Pr{let z ← ($ᵗ K) >>= G.chalRun}[Q z] := by
  unfold world
  refine prEvent_bind_congr _ _ _ _ _ fun ρ => ?_
  conv_rhs => rw [← bind_pure (G.chalRun ρ)]
  refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
  rw [prEvent_map]
  by_cases hq : Q z
  · rw [prEvent_const_of_lossless _ (prEvent_true_eq_one _) hq]
    simp [hq]
  · rw [prEvent_const_of_not _ hq]
    simp [hq]

/-- On `K0 = none` both worlds have the same distribution: no replacement key is drawn and the
test key is `none` in both. -/
theorem world_none (P : (A × σ) × (Bool × σ) → Prop) :
    Pr{let y ← G.world false}[P y ∧ G.kind y.1.2 = .none] =
      Pr{let y ← G.world true}[P y ∧ G.kind y.1.2 = .none] := by
  unfold world
  refine prEvent_bind_congr _ _ _ _ _ fun ρ => ?_
  refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
  rw [prEvent_map, prEvent_map]
  by_cases h : G.kind z.2 = .none
  · have hk : G.k1Draw ρ z = pure none := by simp [k1Draw, h, K0Kind.key]
    simp [hk, testKey, h, K0Kind.key]
  · rw [prEvent_eq_zero_of_forall_not _ _ (fun w hw => h hw.2),
      prEvent_eq_zero_of_forall_not _ _ (fun w hw => h hw.2)]

/-- The test key of world `b` with an unconditional spare draw `k`. -/
def testKeyS (b : Bool) (ρ : K) (z : A × σ) (k : K) : Option K :=
  G.testKey b ρ z (if ((G.kind z.2).key ρ).isNone then none else some k)

/-- The post stage of world `b` with an unconditional spare draw `k`. -/
abbrev postS (b : Bool) (ρ : K) (z : A × σ) (k : K) : ProbComp (Bool × σ) :=
  G.postRun ρ z (G.testKeyS b ρ z k)

/-- The conditional draw of the replacement key equals an unconditional spare draw made before
the challenge stage and discarded when Alice output no key. -/
theorem world_spare (b : Bool) (E : (A × σ) × (Bool × σ) → Prop) :
    Pr{let y ← G.world b}[E y] =
      Pr{let ρ ← ($ᵗ K); let k ← ($ᵗ K); let z ← G.chalRun ρ; let w ← G.postS b ρ z k}[
        E (z, w)] := by
  unfold world
  simp only [map_bind, Functor.map_map]
  refine prEvent_bind_congr_of_support _ _ _ fun ρ _ => ?_
  rw [prEvent_bind_bind_swap ($ᵗ K) (G.chalRun ρ)]
  refine prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  by_cases h : ((G.kind z.2).key ρ).isNone
  · have hk : G.k1Draw ρ z = pure none := by simp [k1Draw, h]
    simp only [hk, pure_bind, postS, testKeyS, h, ite_true]
    exact (OracleComp.prEvent_bind_const _ _).symm
  · have hk : G.k1Draw ρ z = some <$> ($ᵗ K) := by simp [k1Draw, h]
    simp only [hk, postS, testKeyS, h, ite_false, bind_map_left, Bool.false_eq_true]

variable {G}

/-- The hypotheses on the token handler: an invariant, an absorbing reveal mark, agreement of all
interpretations before the mark, and a boundary map that keeps both. -/
structure Good (G : SymGame ι spec σ A K) (inv bad : σ → Prop) : Prop where
  inv₀ : inv G.s₀
  hinv : ∀ ρ t s, inv s → ∀ z ∈ support ((G.impl ρ t).run s), inv z.2
  habs : ∀ ρ t s, inv s → bad s → ∀ z ∈ support ((G.impl ρ t).run s), bad z.2
  hagree : ∀ ρ ρ' t s, inv s → ¬bad s → ∀ q : spec.Range t × σ → Prop,
    Pr{let z ← (G.impl ρ t).run s}[q z ∧ ¬bad z.2] =
      Pr{let z ← (G.impl ρ' t).run s}[q z ∧ ¬bad z.2]
  bnd_inv : ∀ s, inv s → inv (G.bnd s)
  bnd_bad : ∀ s, bad s → bad (G.bnd s)

omit [SampleableType K] in
/-- The core coupling. For fixed keys `a` and `c`, world `0` with root `a` and spare key `c`
and world `1` with root `c` and spare key `a` agree, on the token branch, on every event that
excludes a reveal. Both deliver `a`; they differ only in the interpretation of the token, which
no step reads before a reveal. -/
theorem sym_noReveal_pair {inv bad : σ → Prop} (hG : G.Good inv bad) (a c : K)
    (P : (A × σ) × (Bool × σ) → Prop) :
    Pr{let z ← G.chalRun a; let w ← G.postRun a z (G.testKeyS false a z c)}[
        P (z, w) ∧ G.kind z.2 = .sym ∧ ¬bad w.2] =
      Pr{let z ← G.chalRun c; let w ← G.postRun c z (G.testKeyS true c z a)}[
        P (z, w) ∧ G.kind z.2 = .sym ∧ ¬bad w.2] := by
  classical
  have key := bind_bridge (G.chalRun a) (G.chalRun c)
    (fun z => G.postRun a z (G.testKeyS false a z c))
    (fun z => G.postRun c z (G.testKeyS true c z a))
    (fun z => inv z.2) (fun z => bad z.2 ∨ G.kind z.2 ≠ .sym)
    (fun z w => bad w.2 ∨ G.kind z.2 ≠ .sym)
    (fun z hz => inv_stays _ inv (hG.hinv a) _ _ hG.inv₀ z hz)
    (fun z hz => inv_stays _ inv (hG.hinv c) _ _ hG.inv₀ z hz)
    (fun q => by
      have h := untilBad_inv (G.impl a) (G.impl c) inv bad (hG.hinv a) (hG.hinv c)
        (hG.hagree a c) (hG.habs a) (hG.habs c) G.chal G.s₀ hG.inv₀
        (fun z => q z ∧ G.kind z.2 = .sym)
      unfold chalRun
      rw [prEvent_congr _ _ (fun z => (q z ∧ G.kind z.2 = .sym) ∧ ¬bad z.2)
          (fun z => by tauto),
        prEvent_congr ((simulateQ (G.impl c) G.chal).run G.s₀) _
          (fun z => (q z ∧ G.kind z.2 = .sym) ∧ ¬bad z.2) (fun z => by tauto)]
      exact h)
    (fun z hz hnb q => by
      have hs : G.kind z.2 = .sym := by
        by_contra hne
        exact hnb (Or.inr hne)
      have h1 : G.testKeyS false a z c = some a := by simp [testKeyS, testKey, hs, K0Kind.key]
      have h2 : G.testKeyS true c z a = some a := by simp [testKeyS, testKey, hs, K0Kind.key]
      rw [h1, h2]
      unfold postRun
      have h := untilBad_inv (G.impl a) (G.impl c) inv bad (hG.hinv a) (hG.hinv c)
        (hG.hagree a c) (hG.habs a) (hG.habs c) (G.post z.1 (some a)) (G.bnd z.2)
        (hG.bnd_inv _ hz) q
      rw [prEvent_congr _ _ (fun w => q w ∧ ¬bad w.2) (fun w => by simp [hs]),
        prEvent_congr ((simulateQ (G.impl c) (G.post z.1 (some a))).run (G.bnd z.2)) _
          (fun w => q w ∧ ¬bad w.2) (fun w => by simp [hs])]
      exact h)
    (fun z hz hb w hw => by
      rcases hb with hb | hb
      · exact Or.inl (bad_stays _ inv bad (hG.hinv a) (hG.habs a) _ _
          (hG.bnd_inv _ (inv_stays _ inv (hG.hinv a) _ _ hG.inv₀ z hz)) (hG.bnd_bad _ hb) w hw)
      · exact Or.inr hb)
    (fun z hz hb w hw => by
      rcases hb with hb | hb
      · exact Or.inl (bad_stays _ inv bad (hG.hinv c) (hG.habs c) _ _
          (hG.bnd_inv _ (inv_stays _ inv (hG.hinv c) _ _ hG.inv₀ z hz)) (hG.bnd_bad _ hb) w hw)
      · exact Or.inr hb)
    (fun z w => P (z, w))
  simpa only [not_or, ne_eq, not_not, and_comm, and_left_comm] using key

/-- On `K0 = sym`, both worlds have the same distribution on every event that excludes a reveal. -/
theorem world_sym_noReveal {inv bad : σ → Prop} (hG : G.Good inv bad)
    (P : (A × σ) × (Bool × σ) → Prop) :
    Pr{let y ← G.world false}[P y ∧ G.kind y.1.2 = .sym ∧ ¬bad y.2.2] =
      Pr{let y ← G.world true}[P y ∧ G.kind y.1.2 = .sym ∧ ¬bad y.2.2] := by
  rw [G.world_spare false, G.world_spare true]
  conv_rhs => rw [prEvent_bind_bind_swap]
  refine prEvent_bind_congr_of_support _ _ _ fun a _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun c _ => ?_
  exact G.sym_noReveal_pair hG a c P

end SymGame

/-! ## The weighted centred bound -/

/-- Splitting an event by a second predicate. -/
theorem prEvent_split {γ : Type} (μ : ProbComp γ) (p q : γ → Prop) :
    Pr{let y ← μ}[p y] = Pr{let y ← μ}[p y ∧ q y] + Pr{let y ← μ}[p y ∧ ¬q y] := by
  let _ : MeasurableSpace γ := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    prEvent_eq_evalDist_of_discrete, ← measure_union _ MeasurableSet.of_discrete]
  · congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  · rw [Set.disjoint_left]
    intro y h1 h2
    exact h2.2 h1.2

/-- Events that agree on the support have equal probability. -/
theorem prEvent_congr_supp {γ : Type} (μ : ProbComp γ) (p q : γ → Prop)
    (h : ∀ y ∈ support μ, (p y ↔ q y)) : Pr{let y ← μ}[p y] = Pr{let y ← μ}[q y] := by
  let _ : MeasurableSpace γ := ⊤
  exact prEvent_congr_ae μ p q Measurable.of_discrete Measurable.of_discrete
    (ae_evalDist_of_forall_mem_support μ h)

/-- The final inequalities, on atoms. -/
theorem arith_core (AL PM₀ PM₁ N₀ N₁ Q₀ Q₁ : ℝ≥0∞) (hQ₀ : Q₀ ≤ 2 * N₀) (hQ₁ : Q₁ ≤ 2 * N₁) :
    2 * AL + (PM₀ + PM₁) + Q₀ + Q₁ ≤ (AL + PM₀ + N₀) + (AL + PM₁ + N₁) + (N₀ + N₁) ∧
    (AL + PM₀ + N₀) + (AL + PM₁ + N₁) ≤ 2 * AL + (PM₀ + PM₁) + Q₀ + Q₁ + (N₀ + N₁) := by
  constructor
  · calc 2 * AL + (PM₀ + PM₁) + Q₀ + Q₁ ≤ 2 * AL + (PM₀ + PM₁) + 2 * N₀ + 2 * N₁ := by
          gcongr
      _ = (AL + PM₀ + N₀) + (AL + PM₁ + N₁) + (N₀ + N₁) := by ring
  · calc (AL + PM₀ + N₀) + (AL + PM₁ + N₁) = 2 * AL + (PM₀ + PM₁) + 0 + 0 + (N₀ + N₁) := by
          ring
      _ ≤ 2 * AL + (PM₀ + PM₁) + Q₀ + Q₁ + (N₀ + N₁) := by gcongr <;> exact zero_le

/-- The weighted centred bound on two worlds, in atoms. The regions `Lr` (equal distributions),
`Mr` (masked) and `Qr` (charged) partition the outputs. On `Lr` the two worlds have the same
distribution; the weight `W` has the same mass; on `Mr` the mask holds. With
`M_b = Pr_b[W ∧ mask]` and `G_b = Pr_b[W ∧ ¬mask ∧ g = b]`, the sum `M₀ + M₁ + 2 (G₀ + G₁)`
(four times the probability that the game outputs `true` on `W`) is within `N₀ + N₁` of
`2 Pr[W]`, where `N_b = Pr_b[W ∧ Qr]`. -/
theorem weighted_arith {γ : Type} (μ₀ μ₁ : ProbComp γ) (W Mk Lr Mr Qr : γ → Prop)
    (g : γ → Bool)
    (hpart : ∀ y, (Lr y ∧ ¬Mr y ∧ ¬Qr y) ∨ (¬Lr y ∧ Mr y ∧ ¬Qr y) ∨ (¬Lr y ∧ ¬Mr y ∧ Qr y))
    (hL : ∀ P : γ → Prop, Pr{let y ← μ₀}[P y ∧ Lr y] = Pr{let y ← μ₁}[P y ∧ Lr y])
    (hW : Pr{let y ← μ₀}[W y] = Pr{let y ← μ₁}[W y])
    (hM₀ : ∀ y ∈ support μ₀, Mr y → Mk y) (hM₁ : ∀ y ∈ support μ₁, Mr y → Mk y) :
    Pr{let y ← μ₀}[W y ∧ Mk y] + Pr{let y ← μ₁}[W y ∧ Mk y] +
        2 * (Pr{let y ← μ₀}[W y ∧ ¬Mk y ∧ g y = false] +
          Pr{let y ← μ₁}[W y ∧ ¬Mk y ∧ g y = true]) ≤
      2 * Pr{let y ← μ₀}[W y] + (Pr{let y ← μ₀}[W y ∧ Qr y] + Pr{let y ← μ₁}[W y ∧ Qr y]) ∧
    2 * Pr{let y ← μ₀}[W y] ≤
      Pr{let y ← μ₀}[W y ∧ Mk y] + Pr{let y ← μ₁}[W y ∧ Mk y] +
        2 * (Pr{let y ← μ₀}[W y ∧ ¬Mk y ∧ g y = false] +
          Pr{let y ← μ₁}[W y ∧ ¬Mk y ∧ g y = true]) +
        (Pr{let y ← μ₀}[W y ∧ Qr y] + Pr{let y ← μ₁}[W y ∧ Qr y]) := by
  classical
  -- every event splits over the three regions
  have split3 : ∀ (μ : ProbComp γ) (X : γ → Prop),
      Pr{let y ← μ}[X y] =
        Pr{let y ← μ}[X y ∧ Lr y] + Pr{let y ← μ}[X y ∧ Mr y] + Pr{let y ← μ}[X y ∧ Qr y] := by
    intro μ X
    rw [prEvent_split μ X Lr, prEvent_split μ (fun y => X y ∧ ¬Lr y) Mr,
      prEvent_congr μ (fun y => (X y ∧ ¬Lr y) ∧ Mr y) (fun y => X y ∧ Mr y)
        (fun y => by have := hpart y; tauto),
      prEvent_congr μ (fun y => (X y ∧ ¬Lr y) ∧ ¬Mr y) (fun y => X y ∧ Qr y)
        (fun y => by have := hpart y; tauto)]
    ring
  -- on the masked region, the mask holds
  have hGM : ∀ (μ : ProbComp γ) (c : Bool), (∀ y ∈ support μ, Mr y → Mk y) →
      Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Mr y] = 0 := by
    intro μ c hM
    rw [prEvent_eq_zero_iff]
    intro y hy h
    exact h.1.2.1 (hM y hy h.2)
  have hMM : ∀ (μ : ProbComp γ), (∀ y ∈ support μ, Mr y → Mk y) →
      Pr{let y ← μ}[(W y ∧ Mk y) ∧ Mr y] = Pr{let y ← μ}[W y ∧ Mr y] := by
    intro μ hM
    refine prEvent_congr_supp μ _ _ fun y hy => ?_
    have := hM y hy
    tauto
  -- on the charged region, `M + 2 G ≤ 2 N`
  have hQ : ∀ (μ : ProbComp γ) (c : Bool),
      Pr{let y ← μ}[(W y ∧ Mk y) ∧ Qr y] + 2 * Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y] ≤
        2 * Pr{let y ← μ}[W y ∧ Qr y] := by
    intro μ c
    have hs := prEvent_split μ (fun y => W y ∧ Qr y) Mk
    have h1 : Pr{let y ← μ}[(W y ∧ Mk y) ∧ Qr y] = Pr{let y ← μ}[(W y ∧ Qr y) ∧ Mk y] :=
      prEvent_congr μ _ _ fun y => by tauto
    have h2 : Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y] ≤
        Pr{let y ← μ}[(W y ∧ Qr y) ∧ ¬Mk y] :=
      prEvent_mono μ _ _ fun y h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩
    have h3 : Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y] ≤ Pr{let y ← μ}[W y ∧ Qr y] :=
      prEvent_mono μ _ _ fun y h => ⟨h.1.1, h.2⟩
    calc Pr{let y ← μ}[(W y ∧ Mk y) ∧ Qr y] + 2 * Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y]
        = (Pr{let y ← μ}[(W y ∧ Mk y) ∧ Qr y] + Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y])
          + Pr{let y ← μ}[(W y ∧ ¬Mk y ∧ g y = c) ∧ Qr y] := by ring
      _ ≤ Pr{let y ← μ}[W y ∧ Qr y] + Pr{let y ← μ}[W y ∧ Qr y] := by
          gcongr
          rw [hs, h1]
          gcongr
      _ = 2 * Pr{let y ← μ}[W y ∧ Qr y] := by ring
  -- on the equal-distribution region, the three scored parts of world `0` give `Pr₀[W ∧ Lr]`
  have hLsum : Pr{let y ← μ₀}[(W y ∧ Mk y) ∧ Lr y] +
      Pr{let y ← μ₀}[(W y ∧ ¬Mk y ∧ g y = false) ∧ Lr y] +
      Pr{let y ← μ₀}[(W y ∧ ¬Mk y ∧ g y = true) ∧ Lr y] = Pr{let y ← μ₀}[W y ∧ Lr y] := by
    rw [prEvent_split μ₀ (fun y => W y ∧ Lr y) Mk,
      prEvent_split μ₀ (fun y => (W y ∧ Lr y) ∧ ¬Mk y) (fun y => g y = false),
      prEvent_congr μ₀ (fun y => (W y ∧ Lr y) ∧ Mk y) (fun y => (W y ∧ Mk y) ∧ Lr y)
        (fun y => by tauto),
      prEvent_congr μ₀ (fun y => ((W y ∧ Lr y) ∧ ¬Mk y) ∧ g y = false)
        (fun y => (W y ∧ ¬Mk y ∧ g y = false) ∧ Lr y) (fun y => by tauto),
      prEvent_congr μ₀ (fun y => ((W y ∧ Lr y) ∧ ¬Mk y) ∧ ¬g y = false)
        (fun y => (W y ∧ ¬Mk y ∧ g y = true) ∧ Lr y) (fun y => by
          cases g y <;> simp only [Bool.false_eq_true, not_true_eq_false, not_false_eq_true,
            and_true, and_false, Bool.true_eq_false] <;> tauto)]
    ring
  have hML := hL fun y => W y ∧ Mk y
  have hGL := hL fun y => W y ∧ ¬Mk y ∧ g y = true
  have hWL := hL W
  -- the atoms
  have eTot : Pr{let y ← μ₀}[W y ∧ Mk y] + Pr{let y ← μ₁}[W y ∧ Mk y] +
      2 * (Pr{let y ← μ₀}[W y ∧ ¬Mk y ∧ g y = false] +
        Pr{let y ← μ₁}[W y ∧ ¬Mk y ∧ g y = true]) =
      2 * Pr{let y ← μ₀}[W y ∧ Lr y] +
        (Pr{let y ← μ₀}[W y ∧ Mr y] + Pr{let y ← μ₁}[W y ∧ Mr y]) +
        (Pr{let y ← μ₀}[(W y ∧ Mk y) ∧ Qr y] +
          2 * Pr{let y ← μ₀}[(W y ∧ ¬Mk y ∧ g y = false) ∧ Qr y]) +
        (Pr{let y ← μ₁}[(W y ∧ Mk y) ∧ Qr y] +
          2 * Pr{let y ← μ₁}[(W y ∧ ¬Mk y ∧ g y = true) ∧ Qr y]) := by
    rw [split3 μ₀ (fun y => W y ∧ Mk y), split3 μ₁ (fun y => W y ∧ Mk y),
      split3 μ₀ (fun y => W y ∧ ¬Mk y ∧ g y = false),
      split3 μ₁ (fun y => W y ∧ ¬Mk y ∧ g y = true),
      hGM μ₀ false hM₀, hGM μ₁ true hM₁, hMM μ₀ hM₀, hMM μ₁ hM₁, ← hML, ← hGL, ← hLsum]
    ring
  have eW : 2 * Pr{let y ← μ₀}[W y] =
      (Pr{let y ← μ₀}[W y ∧ Lr y] + Pr{let y ← μ₀}[W y ∧ Mr y] + Pr{let y ← μ₀}[W y ∧ Qr y]) +
      (Pr{let y ← μ₀}[W y ∧ Lr y] + Pr{let y ← μ₁}[W y ∧ Mr y] +
        Pr{let y ← μ₁}[W y ∧ Qr y]) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hW]
    rw [split3 μ₀ W, split3 μ₁ W, hWL]
  have core := arith_core (Pr{let y ← μ₀}[W y ∧ Lr y]) (Pr{let y ← μ₀}[W y ∧ Mr y])
    (Pr{let y ← μ₁}[W y ∧ Mr y]) (Pr{let y ← μ₀}[W y ∧ Qr y]) (Pr{let y ← μ₁}[W y ∧ Qr y])
    _ _ (hQ μ₀ false) (hQ μ₁ true)
  rw [eTot, eW]
  exact core

/-- A uniform bit averages the two branches. -/
theorem prEvent_uniformBool_bind (F : Bool → ProbComp Prop) :
    prEvent (($ᵗ Bool) >>= F) = 2⁻¹ * (prEvent (F false) + prEvent (F true)) := by
  let _ : MeasurableSpace Bool := ⊤
  rw [prEvent_bind_of_discrete, MeasureTheory.lintegral_fintype]
  simp [SampleableType.evalDist_uniformSample_singleton]
  ring

/-- The score of a game that draws the bit `b`, runs world `b`, and draws the final coin: four
times its probability on `W` is `M₀ + M₁ + 2 (G₀ + G₁)`. -/
theorem coin_score {γ : Type} (μ : Bool → ProbComp γ) (mk g : γ → Bool) (W : γ → Prop) :
    4 * Pr{let b ← ($ᵗ Bool); let y ← μ b; let c ← ($ᵗ Bool)}[
        (if mk y then c else (g y == b)) = true ∧ W y] =
      Pr{let y ← μ false}[W y ∧ mk y = true] + Pr{let y ← μ true}[W y ∧ mk y = true] +
        2 * (Pr{let y ← μ false}[W y ∧ ¬mk y = true ∧ g y = false] +
          Pr{let y ← μ true}[W y ∧ ¬mk y = true ∧ g y = true]) := by
  have inner : ∀ b : Bool,
      prEvent (μ b >>= fun y => (fun c => (if mk y then c else (g y == b)) = true ∧ W y) <$>
        ($ᵗ Bool)) =
      2⁻¹ * (Pr{let y ← μ b}[W y ∧ mk y = true] +
        2 * Pr{let y ← μ b}[W y ∧ ¬mk y = true ∧ g y = b]) := by
    intro b
    conv_lhs => simp only [map_eq_bind_pure_comp]
    rw [prEvent_bind_bind_swap, prEvent_uniformBool_bind]
    have e0 : prEvent (μ b >>= fun y => (pure ∘ fun c => (if mk y then c else (g y == b)) = true ∧
        W y) false) = Pr{let y ← μ b}[W y ∧ ¬mk y = true ∧ g y = b] := by
      rw [map_eq_bind_pure_comp]
      refine congrArg prEvent (bind_congr fun y => ?_)
      simp only [Function.comp_apply]
      congr 1
      cases mk y <;> cases g y <;> cases b <;> simp
    have e1 : prEvent (μ b >>= fun y => (pure ∘ fun c => (if mk y then c else (g y == b)) = true ∧
        W y) true) = Pr{let y ← μ b}[W y ∧ (mk y = true ∨ g y = b)] := by
      rw [map_eq_bind_pure_comp]
      refine congrArg prEvent (bind_congr fun y => ?_)
      simp only [Function.comp_apply]
      congr 1
      cases mk y <;> cases g y <;> cases b <;> simp
    rw [e0, e1, prEvent_split (μ b) (fun y => W y ∧ (mk y = true ∨ g y = b)) (fun y => mk y = true),
      prEvent_congr (μ b) (fun y => (W y ∧ (mk y = true ∨ g y = b)) ∧ mk y = true)
        (fun y => W y ∧ mk y = true) (fun y => by tauto),
      prEvent_congr (μ b) (fun y => (W y ∧ (mk y = true ∨ g y = b)) ∧ ¬mk y = true)
        (fun y => W y ∧ ¬mk y = true ∧ g y = b) (fun y => by tauto)]
    ring
  rw [prEvent_uniformBool_bind, inner false, inner true]
  have h4 : (4 : ℝ≥0∞) * 2⁻¹ * 2⁻¹ = 1 := by
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc (4 : ℝ≥0∞) * 2⁻¹ * 2⁻¹ = (2 * 2⁻¹) * (2 * 2⁻¹) := by ring
      _ = 1 := by rw [h2, one_mul]
  calc 4 * (2⁻¹ * (2⁻¹ * (Pr{let y ← μ false}[W y ∧ mk y = true] +
          2 * Pr{let y ← μ false}[W y ∧ ¬mk y = true ∧ g y = false]) +
        2⁻¹ * (Pr{let y ← μ true}[W y ∧ mk y = true] +
          2 * Pr{let y ← μ true}[W y ∧ ¬mk y = true ∧ g y = true])))
      = (4 * 2⁻¹ * 2⁻¹) * (Pr{let y ← μ false}[W y ∧ mk y = true] +
          2 * Pr{let y ← μ false}[W y ∧ ¬mk y = true ∧ g y = false] +
          (Pr{let y ← μ true}[W y ∧ mk y = true] +
          2 * Pr{let y ← μ true}[W y ∧ ¬mk y = true ∧ g y = true])) := by ring
    _ = _ := by rw [h4, one_mul]; ring

namespace SymGame

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ A K : Type} [SampleableType K]

/-- **The symbolic-root weighted-marginal symmetry.** The game draws `b`, runs world `b` and
draws the final coin; it outputs the coin under the mask `mk` and `guess == b` otherwise. The
weight `W` is read from the boundary state (the DH `¬hit`, the PQ `T`). If the mask holds on
every fallback run and on every token run whose first reveal is not charged (`¬Nq`, a revealed
partner), then four times the scored mass is within `N₀ + N₁` of twice the weight, where
`N_b = Pr_b[W ∧ sym ∧ bad ∧ Nq]`. Equivalently
`|Pr[out ∧ W] - ½ Pr[W]| ≤ ½ · ½ (N₀ + N₁)`, the charged mass of the game. -/
theorem symroot_weighted_marginal (G : SymGame ι spec σ A K) {inv bad : σ → Prop}
    (hG : G.Good inv bad) (W : σ → Prop) (mk : (A × σ) × (Bool × σ) → Bool)
    (Nq : (A × σ) × (Bool × σ) → Prop)
    (hmF : ∀ b, ∀ y ∈ support (G.world b), ∀ k, G.kind y.1.2 = .fallback k → mk y = true)
    (hmS : ∀ b, ∀ y ∈ support (G.world b), G.kind y.1.2 = .sym → bad y.2.2 → ¬Nq y →
      mk y = true) :
    4 * Pr{let b ← ($ᵗ Bool); let y ← G.world b; let c ← ($ᵗ Bool)}[
        (if mk y then c else (y.2.1 == b)) = true ∧ W y.1.2] ≤
      2 * Pr{let y ← G.world false}[W y.1.2] +
        (Pr{let y ← G.world false}[W y.1.2 ∧ (G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ Nq y)] +
          Pr{let y ← G.world true}[W y.1.2 ∧ (G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ Nq y)]) ∧
    2 * Pr{let y ← G.world false}[W y.1.2] ≤
      4 * Pr{let b ← ($ᵗ Bool); let y ← G.world b; let c ← ($ᵗ Bool)}[
        (if mk y then c else (y.2.1 == b)) = true ∧ W y.1.2] +
        (Pr{let y ← G.world false}[W y.1.2 ∧ (G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ Nq y)] +
          Pr{let y ← G.world true}[W y.1.2 ∧ (G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ Nq y)]) := by
  classical
  let Lr : (A × σ) × (Bool × σ) → Prop := fun y =>
    G.kind y.1.2 = .none ∨ (G.kind y.1.2 = .sym ∧ ¬bad y.2.2)
  let Mr : (A × σ) × (Bool × σ) → Prop := fun y =>
    (∃ k, G.kind y.1.2 = .fallback k) ∨ (G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ ¬Nq y)
  let Qr : (A × σ) × (Bool × σ) → Prop := fun y =>
    G.kind y.1.2 = .sym ∧ bad y.2.2 ∧ Nq y
  have hpart : ∀ y, (Lr y ∧ ¬Mr y ∧ ¬Qr y) ∨ (¬Lr y ∧ Mr y ∧ ¬Qr y) ∨
      (¬Lr y ∧ ¬Mr y ∧ Qr y) := by
    intro y
    simp only [Lr, Mr, Qr]
    rcases h : G.kind y.1.2 with _ | k | _ <;> by_cases hb : bad y.2.2 <;>
      by_cases hn : Nq y <;> simp [hb, hn]
  have hL : ∀ P : (A × σ) × (Bool × σ) → Prop,
      Pr{let y ← G.world false}[P y ∧ Lr y] = Pr{let y ← G.world true}[P y ∧ Lr y] := by
    intro P
    have hs : ∀ b, Pr{let y ← G.world b}[P y ∧ Lr y] =
        Pr{let y ← G.world b}[P y ∧ G.kind y.1.2 = .none] +
          Pr{let y ← G.world b}[P y ∧ G.kind y.1.2 = .sym ∧ ¬bad y.2.2] := by
      intro b
      rw [prEvent_split (G.world b) (fun y => P y ∧ Lr y) (fun y => G.kind y.1.2 = .none),
        prEvent_congr (G.world b) (fun y => (P y ∧ Lr y) ∧ G.kind y.1.2 = .none)
          (fun y => P y ∧ G.kind y.1.2 = .none) (fun y => by simp only [Lr]; tauto),
        prEvent_congr (G.world b) (fun y => (P y ∧ Lr y) ∧ ¬G.kind y.1.2 = .none)
          (fun y => P y ∧ G.kind y.1.2 = .sym ∧ ¬bad y.2.2) (fun y => by
            simp only [Lr]
            rcases h : G.kind y.1.2 with _ | k | _ <;> simp)]
    rw [hs false, hs true, G.world_none P, G.world_sym_noReveal hG P]
  have hW : Pr{let y ← G.world false}[W y.1.2] = Pr{let y ← G.world true}[W y.1.2] := by
    rw [G.world_prefix false (fun z => W z.2), G.world_prefix true (fun z => W z.2)]
  have hM : ∀ b, ∀ y ∈ support (G.world b), Mr y → mk y = true := by
    intro b y hy h
    rcases h with ⟨k, hk⟩ | ⟨hs, hb, hn⟩
    · exact hmF b y hy k hk
    · exact hmS b y hy hs hb hn
  have key := weighted_arith (G.world false) (G.world true) (fun y => W y.1.2)
    (fun y => mk y = true) Lr Mr Qr (fun y => y.2.1) hpart hL hW (hM false) (hM true)
  rw [coin_score G.world mk (fun y => y.2.1) (fun y => W y.1.2)]
  exact ⟨key.1, key.2⟩

end SymGame

end SymbolicRoot

end Protocols.Models.PQXDHGen.UAKE

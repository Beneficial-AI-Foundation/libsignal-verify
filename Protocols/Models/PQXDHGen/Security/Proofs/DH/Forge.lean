/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Coupling

/-!
# The forgery bound of the Diffie-Hellman notion

`forgeGood_le_dh_aux` bounds the forgery probability of the Diffie-Hellman notion by the
`GenODH` advantage of `odhRed₅` plus the INT-CTXT advantage of `aeRed₅`.

The real side is `forgeGood_le_real`. For the ideal side, the challenge keys of the ideal game are
drawn before the run (`godh_defer`), with the post-quantum ratchet key `k` fixed at the challenge
(`godhWith`, `kf`). The joint world runs `aeRed₅` under the INT-CTXT game for the key `k`, with the
game state of `odhRed₅` as a ghost (`jaImpl`); mapped by `πA`, every step from a state with `JAInv`
has the distribution of the step of `odhRed₅` under the eager game (`ja_step`). On every run of
the joint world, the score of `odhRed₅` without the game's mark implies the INT-CTXT flag
(`forge_won`): a fallback acceptance is masked by `sigBad` (`fallback_sigBad`), and an acceptance
without a partner decrypted a pair that no session of Bob encrypted (`FInv`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace DH.Forge

open EnvMap OpSteps Flatten Coupling

noncomputable section

section Game

variable {t : Types} [DecidableEq t.Bytes] [SampleableType t.Key] (o : Ops t)
  (good : t.Bytes → Prop)

open Classical in
/-- The inputs of the challenge of `GenODH` for the drawn base key `a` and secret `ss`. -/
def chalInp (b : EC t) (c : GChallenge t) (a : EC t) (ss : t.Bytes) : Option (KM t) := do
  let d₁ ← if good c.d₁ then some c.d₁ else none
  let d₂ ← (o.agree a.2 c.y₂).toOption
  let d₃ ← (o.agree a.2 b.1).toOption
  let d₄ ← c.y₄.mapM fun Y => (o.agree a.2 Y).toOption
  some (d₁, d₂, d₃, d₄, ss)

/-- The challenge oracle of `GenODH` whose keys are drawn from `KD`. -/
def chalWith (b : EC t) (KD : ProbComp (Keys t)) (c : GChallenge t) :
    StateT (GODHState t) ProbComp (Option (GChalOut t)) := do
  let st ← get
  if st.chal.isSome then pure none
  else do
    let (g, e) ← (o.aliceDraw c.pk : ProbComp _)
    match g, e with
    | .ok a, .ok (ss, ct) =>
        match chalInp o good b c a ss with
        | none => pure none
        | some inp =>
            match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
            | .error _ => pure none
            | .ok _ => do
                let keys ← (KD : ProbComp (Keys t))
                set { st with chal := some inp, hit := decide (inp ∈ st.log) }
                pure (some ⟨a.1, ct, ss, keys⟩)
    | _, _ => pure none

/-- The oracles of `GenODH` whose challenge keys are drawn from `KD`. -/
def godhWith (b : EC t) (KD : ProbComp (Keys t)) : GameImpl t := fun q =>
  match q with
  | .inl T => godhImpl o good b true (.inl T)
  | .inr c => chalWith o good b KD c

theorem godhImpl_false (b : EC t) : godhImpl o good b false = godhWith o good b (keysDist t) := by
  funext q
  rcases q with T | c
  · rfl
  · rfl

variable {α β : Type}

/-- A derivation query keeps the challenge of the game state. -/
theorem derive_chal (b : EC t) (T : GTemplate t) (g : GODHState t) :
    ∀ z ∈ support ((godhImpl o good b true (.inl T)).run g), z.2.chal = g.chal := by
  intro z hz
  simp only [godhImpl, QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp at hz; rw [hz]
  · split at hz
    · simp at hz; rw [hz]
    · split at hz
      · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hz
        split at hz <;> simp at hz <;> rw [hz] <;> rfl
      · split at hz <;> simp at hz <;> rw [hz]

theorem withUnif_inl_run (Jg : GameImpl t) (u : ℕ) (g : GODHState t) :
    (AEAD.withUnif Jg (Sum.inl u)).run g =
      (fun a => (a, g)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := by
  simp [AEAD.withUnif, QueryImpl.liftTarget, StateT.run_lift]

/-- Once the challenge is set, the oracles do not depend on the key distribution. -/
theorem godh_after (b : EC t) (KD₁ KD₂ : ProbComp (Keys t))
    (oa : OracleComp (GODHSpec t) α) (g : GODHState t) (hg : g.chal.isSome) :
    (simulateQ (AEAD.withUnif (godhWith o good b KD₁)) oa).run g =ᵈ
      (simulateQ (AEAD.withUnif (godhWith o good b KD₂)) oa).run g := by
  induction oa using OracleComp.inductionOn generalizing g with
  | pure a => exact EvalDistEq.rfl
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    rcases q with u | T | c
    · rw [withUnif_inl_run, withUnif_inl_run, bind_map_left, bind_map_left]
      exact EvalDistEq.bind_right _ fun a => ih a g hg
    · have h1 : (AEAD.withUnif (godhWith o good b KD₁) (Sum.inr (Sum.inl T))).run g =
          (godhImpl o good b true (.inl T)).run g := rfl
      have h2 : (AEAD.withUnif (godhWith o good b KD₂) (Sum.inr (Sum.inl T))).run g =
          (godhImpl o good b true (.inl T)).run g := rfl
      rw [h1, h2]
      refine EvalDistEq.bind_congr_of_support _ fun z hz => ih z.1 z.2 ?_
      rw [derive_chal o good b T g z hz]; exact hg
    · have h : ∀ KD : ProbComp (Keys t),
          (AEAD.withUnif (godhWith o good b KD) (Sum.inr (Sum.inr c))).run g = pure (none, g) := by
        intro KD
        change (chalWith o good b KD c).run g = _
        simp [chalWith, hg, StateT.run_bind]
      rw [h, h, pure_bind, pure_bind]
      exact ih none g hg

theorem chalWith_run (b : EC t) (KD : ProbComp (Keys t)) (c : GChallenge t) (g : GODHState t)
    (hg : g.chal = none) :
    (chalWith o good b KD c).run g = (o.aliceDraw c.pk >>= fun z =>
      match z.1, z.2 with
      | .ok a, .ok (ss, ct) =>
          match chalInp o good b c a ss with
          | none => pure (none, g)
          | some inp =>
              match o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with
              | .error _ => pure (none, g)
              | .ok _ => (fun keys => (some ⟨a.1, ct, ss, keys⟩,
                  { g with chal := some inp, hit := decide (inp ∈ g.log) })) <$> KD
      | _, _ => pure (none, g)) := by
  simp only [chalWith, hg, StateT.run_bind, StateT.run_get, pure_bind, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun z => ?_
  rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩ <;> try rfl
  simp only
  rcases chalInp o good b c a ss with _ | inp
  · rfl
  · simp only
    rcases o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with _ | kr
    · rfl
    · simp [StateT.run_bind, StateT.run_set, StateT.run_lift]

/-- **Deferred keys.** Drawing the challenge keys as `v ← D` followed by `Kf v` at the challenge
is the same as drawing `v` before the game and `Kf v` at the challenge. -/
theorem godh_defer (b : EC t) (D : ProbComp β) (Kf : β → ProbComp (Keys t))
    (oa : OracleComp (GODHSpec t) α) (g : GODHState t) :
    (simulateQ (AEAD.withUnif (godhWith o good b (D >>= Kf))) oa).run g =ᵈ
      D >>= fun v => (simulateQ (AEAD.withUnif (godhWith o good b (Kf v))) oa).run g := by
  by_cases hs : g.chal.isSome = true
  · have hA : ∀ v, (simulateQ (AEAD.withUnif (godhWith o good b (D >>= Kf))) oa).run g =ᵈ
        (simulateQ (AEAD.withUnif (godhWith o good b (Kf v))) oa).run g :=
      fun v => godh_after o good b (D >>= Kf) (Kf v) oa g hs
    exact EvalDistEq.trans (EvalDistEq.bind_const D _).symm (EvalDistEq.bind_right D hA)
  induction oa using OracleComp.inductionOn generalizing g with
  | pure a => exact (EvalDistEq.bind_const D _).symm
  | query_bind q k ih =>
    have hn : g.chal = none := by simpa using hs
    rw [run_simulateQ_query_bind]
    simp only [run_simulateQ_query_bind]
    rcases q with u | T | c
    · rw [withUnif_inl_run, bind_map_left]
      simp only [withUnif_inl_run, bind_map_left]
      refine EvalDistEq.trans (EvalDistEq.bind_right _ fun a => ih a g hs) ?_
      exact EvalDistEq.bind_bind_swap _ D _
    · have h1 : ∀ KD : ProbComp (Keys t),
          (AEAD.withUnif (godhWith o good b KD) (Sum.inr (Sum.inl T))).run g =
            (godhImpl o good b true (.inl T)).run g := fun _ => rfl
      simp only [h1]
      refine EvalDistEq.trans (EvalDistEq.bind_congr_of_support _ fun z hz => ih z.1 z.2 (by
        rw [derive_chal o good b T g z hz]; exact hs)) ?_
      exact EvalDistEq.bind_bind_swap _ D _
    · have h1 : ∀ KD : ProbComp (Keys t),
          (AEAD.withUnif (godhWith o good b KD) (Sum.inr (Sum.inr c))).run g =
            (chalWith o good b KD c).run g := fun _ => rfl
      simp only [h1, chalWith_run o good b _ c g hn, bind_assoc]
      refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap D _ _).symm
      refine EvalDistEq.bind_right _ fun z => ?_
      rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩
      all_goals try (simp only [pure_bind]; exact ih _ g hs)
      simp only
      rcases chalInp o good b c a ss with _ | inp
      · simp only [pure_bind]; exact ih _ g hs
      · simp only
        rcases o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with _ | kr
        · simp only [pure_bind]; exact ih _ g hs
        · simp only [bind_map_left, bind_assoc]
          refine EvalDistEq.bind_right D fun v => EvalDistEq.bind_right _ fun keys => ?_
          exact godh_after o good b _ _ _ _ (by simp)

/-- Key distributions with equal distributions give games with equal distributions. -/
theorem godh_congr (b : EC t) (KD₁ KD₂ : ProbComp (Keys t)) (hK : KD₁ =ᵈ KD₂)
    (oa : OracleComp (GODHSpec t) α) (g : GODHState t) :
    (simulateQ (AEAD.withUnif (godhWith o good b KD₁)) oa).run g =ᵈ
      (simulateQ (AEAD.withUnif (godhWith o good b KD₂)) oa).run g := by
  have := map_run_simulateQ_evalDistEq (AEAD.withUnif (godhWith o good b KD₁))
    (AEAD.withUnif (godhWith o good b KD₂)) (fun _ => True) id (fun _ _ _ _ _ => trivial)
    (fun q s' _ => ?_) oa g trivial
  · simpa using this
  rcases q with u | T | c
  · simp only [Prod.map_id, id_map]; exact EvalDistEq.rfl
  · simp only [Prod.map_id, id_map]; exact EvalDistEq.rfl
  · simp only [Prod.map_id, id_map]
    change (chalWith o good b KD₁ c).run s' =ᵈ (chalWith o good b KD₂ c).run s'
    rcases hs : s'.chal with _ | km
    · rw [chalWith_run o good b KD₁ c s' hs, chalWith_run o good b KD₂ c s' hs]
      refine EvalDistEq.bind_right _ fun z => ?_
      rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩ <;> try exact EvalDistEq.rfl
      simp only
      rcases chalInp o good b c a ss with _ | inp
      · exact EvalDistEq.rfl
      · simp only
        rcases o.derive inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 with _ | kr
        · exact EvalDistEq.rfl
        · exact EvalDistEq.map hK _
    · simp [chalWith, hs, StateT.run_bind]


end Game

section Ghost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ G : Type}

/-- A handler with a ghost component that each step updates from the query and the states before
and after the step. -/
def ghostImpl (impl : QueryImpl spec (StateT σ ProbComp)) (upd : (q : ι) → σ → σ → G → G) :
    QueryImpl spec (StateT (σ × G) ProbComp) := fun q =>
  StateT.mk fun x => (fun z => (z.1, (z.2, upd q x.1 z.2 x.2))) <$> (impl q).run x.1

/-- Forgetting the ghost gives the run of the handler. -/
theorem ghost_forget {α : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (upd : (q : ι) → σ → σ → G → G) (oa : OracleComp spec α) (x : σ × G) :
    Prod.map id Prod.fst <$> (simulateQ (ghostImpl impl upd) oa).run x =
      (simulateQ impl oa).run x.1 :=
  Proj.proj_sim _ _ (fun _ => True) Prod.fst (fun _ _ _ _ _ => trivial)
    (fun q y _ => by
      simp only [ghostImpl, StateT.run_mk, Functor.map_map]
      conv_rhs => rw [← id_map ((impl q).run y.1)]
      rfl) oa x trivial

end Ghost

section Joint2

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
  {M₁ M₂ : Type}

/-- **One step of two composed handlers.** A step of a reduction over `StateT S₁ (OracleComp
spec₁)` that is `x₁` followed by a pure update `g₁`, run under `J₁` and mapped by `π`, has the
distribution of the step `x₂` followed by `g₂` of another reduction run under `J₂`, when the party
steps correspond through `F` and the updates agree on the outcomes. -/
theorem joint_step2 {α₁ α₂ R E₁ E₂ S₁ S₂ : Type} (J₁ : QueryImpl spec₁ (StateT M₁ ProbComp))
    (J₂ : QueryImpl spec₂ (StateT M₂ ProbComp))
    (x₁ : StateT S₁ (OracleComp spec₁) α₁) (x₂ : StateT S₂ (OracleComp spec₂) α₂)
    (g₁ : α₁ → R × E₁) (g₂ : α₂ → R × E₂) (π : (E₁ × S₁) × M₁ → (E₂ × S₂) × M₂)
    (F : (α₁ × S₁) × M₁ → (α₂ × S₂) × M₂) (s₁ : S₁) (s₂ : S₂) (L₁ : M₁) (L₂ : M₂)
    (hx : (simulateQ J₂ (x₂.run s₂)).run L₂ =ᵈ F <$> (simulateQ J₁ (x₁.run s₁)).run L₁)
    (hg : ∀ z ∈ support ((simulateQ J₁ (x₁.run s₁)).run L₁),
      (g₁ z.1.1).1 = (g₂ (F z).1.1).1 ∧
        π (((g₁ z.1.1).2, z.1.2), z.2) = (((g₂ (F z).1.1).2, (F z).1.2), (F z).2)) :
    Prod.map id π <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ J₁ ((fun z => (z.1.1, (z.1.2, z.2))) <$>
          (x₁ >>= fun a => pure (g₁ a)).run s₁)).run L₁) =ᵈ
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ J₂ ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (x₂ >>= fun a => pure (g₂ a)).run s₂)).run L₂ := by
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_map, simulateQ_bind, simulateQ_pure,
    StateT.run_map, StateT.run_bind, StateT.run_pure, map_bind, Functor.map_map, bind_pure_comp]
  refine EvalDistEq.trans ?_ (EvalDistEq.symm (EvalDistEq.map hx _))
  rw [Functor.map_map]
  refine _root_.EvalDistEq.of_forall_prEvent_eq fun P => ?_
  rw [prEvent_map, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hg z hz
  simp [h1, h2]

end Joint2

section CompRel

variable {t : Types} {Msg C : Type} [DecidableEq t.Bytes] [DecidableEq Msg] [SampleableType t.Key]
  {prm : UParams t} {ιS : Type} {S : OracleSpec.{0, 0} ιS} {R G η τ : Type}

theorem mem_comp_bind_pure {α Rr E : Type} (J : QueryImpl (unifSpec + S) (StateT G ProbComp))
    (x : StateT R (OracleComp (unifSpec + S)) α) (g₁ : α → Rr × E) (r : R) (L : G) (z)
    (hz : z ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ J
      ((fun z => (z.1.1, (z.1.2, z.2))) <$> (x >>= fun a => pure (g₁ a)).run r)).run L)) :
    ∃ a ∈ support ((simulateQ J (x.run r)).run L),
      z = ((g₁ a.1.1).1, (((g₁ a.1.1).2, a.1.2), a.2)) := by
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_map, simulateQ_bind, simulateQ_pure,
    StateT.run_map, StateT.run_bind, StateT.run_pure, map_bind, Functor.map_map, bind_pure_comp,
    support_map, Set.mem_image] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨a, ha, rfl⟩

theorem mem_comp_pure {Rr E : Type} (J : QueryImpl (unifSpec + S) (StateT G ProbComp))
    (v : Rr × E) (r : R) (L : G) (z)
    (hz : z ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ J
      ((fun z => (z.1.1, (z.1.2, z.2))) <$> (pure v : StateT R (OracleComp (unifSpec + S))
        (Rr × E)).run r)).run L)) : z = (v.1, ((v.2, r), L)) := by
  simpa using hz

/-- **One step of a composed handler.** A relation holds between the states before and after a
step when it holds for the party steps under the game, the updates, and the steps that change
nothing. -/
theorem comp_rel (Jg : QueryImpl S (StateT G ProbComp))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (unifSpec + S)))) (tk : BobLT t)
    (P : (AKE.UAKE.Env (uakeSim prm H) × R) × G → Prop)
    (Rel : (ℕ ⊕ AKE.UAKE.Op (UMsg t C)) → (AKE.UAKE.Env (uakeSim prm H) × R) × G →
      (AKE.UAKE.Env (uakeSim prm H) × R) × G → Prop)
    (hL : ∀ u x, P x → Rel (.inl u) x x)
    (hU : ∀ e r g w, P ((e, r), g) →
      ∀ z ∈ support ((simulateQ (AEAD.withUnif Jg)
        (((initiator prm H).step e.challenge.state w).run r)).run g),
        e.challengeDone = false →
        Rel (.inr (.stepChallenge w)) ((e, r), g) (((chalNext prm H e w z.1.1).2, z.1.2), z.2))
    (hUd : ∀ e r g w, P ((e, r), g) → e.challengeDone = true →
      Rel (.inr (.stepChallenge w)) ((e, r), g) ((e, r), g))
    (hT : ∀ e r g sid ts w, P ((e, r), g) → e.tSessions[sid]? = some ts → ts.key = none →
      ∀ z ∈ support ((simulateQ (AEAD.withUnif Jg) (((recipient prm H).step ts.state w).run r)).run
        g), Rel (.inr (.stepT sid w)) ((e, r), g) (((tNext prm H e sid ts w z.1.1).2, z.1.2), z.2))
    (hTn : ∀ e r g sid w, P ((e, r), g) →
      (∀ ts, e.tSessions[sid]? = some ts → ts.key ≠ none) →
      Rel (.inr (.stepT sid w)) ((e, r), g) ((e, r), g))
    (hI : ∀ e r g, P ((e, r), g) →
      ∀ z ∈ support ((simulateQ (AEAD.withUnif Jg) (((recipient prm H).init tk).run r)).run g),
        Rel (.inr .openT) ((e, r), g) (((openNext prm H e z.1.1).2, z.1.2), z.2))
    (hR : ∀ e r g sid, P ((e, r), g) →
      Rel (.inr (.revealT sid)) ((e, r), g) (((revealNext prm H e sid).2, r), g))
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : (AKE.UAKE.Env (uakeSim prm H) × R) × G) (hx : P x)
    (z) (hz : z ∈ support ((compI (prm := prm) Jg H tk q).run x)) : Rel q x z.2 := by
  obtain ⟨⟨e, r⟩, g⟩ := x
  rcases q with u | op
  · rw [compI_inl_run] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hL u _ hx
  rw [compI_inr_run] at hz
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run] at hz
    obtain ⟨a, ha, rfl⟩ := mem_comp_bind_pure _ _ _ r g z hz
    exact hI e r g hx a ha
  · rw [opImpl_stepT_run] at hz
    rcases h : e.tSessions[sid]? with _ | ts <;> simp only [h] at hz
    · rw [mem_comp_pure _ _ _ _ _ hz]
      exact hTn e r g sid w hx (fun ts h' => by rw [h] at h'; cases h')
    · rcases hk : ts.key with _ | kk <;> simp only [hk] at hz
      · obtain ⟨a, ha, rfl⟩ := mem_comp_bind_pure _ _ _ r g z hz
        exact hT e r g sid ts w hx h hk a ha
      · rw [mem_comp_pure _ _ _ _ _ hz]
        exact hTn e r g sid w hx (fun ts' h' => by rw [h] at h'; cases h'; rw [hk]; simp)
  · rw [opImpl_revealT_run] at hz
    rw [mem_comp_pure _ _ _ _ _ hz]; exact hR e r g sid hx
  · rw [opImpl_stepChallenge_run] at hz
    rcases hd : e.challengeDone <;> simp only [hd] at hz
    · obtain ⟨a, ha, rfl⟩ := mem_comp_bind_pure _ _ _ r g z hz
      exact hU e r g w hx a ha hd
    · rw [mem_comp_pure _ _ _ _ _ hz]; exact hUd e r g w hx hd

end CompRel

section AE

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The handler of the INT-CTXT game with a decryption oracle for the key `k`, with the uniform
oracle. -/
abbrev ctxJ (k : t.Key) := AEAD.withUnif (AEAD.ctxtDecImpl ae k)

theorem aeEncQ_run (k : t.Key) (ad : t.Pub × t.Pub × t.PK) (m : Msg) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k) ((aeEncQ ad m : StateT (RedState t) (OracleComp (AESpec t Msg C)) C).run
      r)).run L = (fun c => ((c, r), (L.1 ++ [(ad, c)], L.2))) <$> ae.encrypt k ad m := by
  simp only [aeEncQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, AEAD.ctxtDecImpl, StateT.run_bind, StateT.run_modify]

theorem aeDecQ_run (k : t.Key) (ad : t.Pub × t.Pub × t.PK) (c : C) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k) ((aeDecQ ad c : StateT (RedState t) (OracleComp (AESpec t Msg C))
      (Option Msg)).run r)).run L =
      pure ((ae.decrypt k ad c, r), (L.1, L.2 || ((ae.decrypt k ad c).isSome &&
        decide ((ad, c) ∉ L.1)))) := by
  simp only [aeDecQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, AEAD.ctxtDecImpl, StateT.run_bind, StateT.run_modify]

theorem liftM_ae_run {α : Type} (k : t.Key) (x : ProbComp α) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k)
      ((liftM x : StateT (RedState t) (OracleComp (AESpec t Msg C)) α).run r)).run L =
      (fun a => ((a, r), L)) <$> x := by
  rw [Lift.liftM_run_eq_liftComp, ctxJ, Lift.run_withUnif_liftComp, Functor.map_map]

variable (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- The view and tag of Bob's key step in `odhRed`: on a refused derivation, the stored challenge
keys and the tag `true`; otherwise his view with the signed prekey's private half `d`. -/
def odhBobOut (d : t.Priv) (g : GODHState t) (r : RedState t) (bv : BView t) (km : KM t) :
    Option (BView t × Bool) :=
  if g.chal = some km then r.chalKeys.map fun ks => (⟨scrubPS d bv.params, ks⟩, true)
  else some (scrubVS d bv, false)

open Classical in
theorem odh_bobKeys_run₂ (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (s : BobSession t) (hpq : s.pq ∈ support o.pqKeys)
    (hopk : ∀ k, s.opk = some k → valid k) (w : Wire t) (log : UAKELog t) (Jg : GameImpl t)
    (hJ : ∀ T, Jg (Sum.inl T) = godhImpl o good tk.spk true (Sum.inl T))
    (r : RedState t) (g : GODHState t)
    (hcons : ∀ km, g.chal = some km → ∃ ks, r.chalKeys = some ks) :
    (simulateQ (AEAD.withUnif Jg)
      (((odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)).bobKeys (scrubSpk d tk) s ()
        w).run r)).run g =
      pure (match loggedBob o prm false log tk s w with
        | some (bv, km) => ((odhBobOut d g r bv km, r),
            if g.chal.isNone then { g with log := g.log ++ [km] } else g)
        | none => ((none, r), g)) := by
  have hL : ∀ p, bobPrefix o prm tk s w = .ok (some p) →
      loggedBob o prm false log tk s w = (match bobCore o p with
        | .ok (k, km) => some (⟨p, k⟩, km)
        | .error _ => none) := by
    intro p hp
    unfold loggedBob
    simp only [Invariants.loggedOps_false]
    rw [bobTry_eq_prefix, hp]
    rcases hb : bobCore o p with e | ⟨k, km⟩ <;> simp [Except.bind, Except.map, hb]
  simp only [odhHooks]
  rw [Coupling.bobPrefix_scrubSpk]
  rcases hp : bobPrefix o prm tk s w with e | _ | p
  · unfold loggedBob
    simp only [Invariants.loggedOps_false]
    rw [bobTry_eq_prefix, hp]
    simp; rfl
  · unfold loggedBob
    simp only [Invariants.loggedOps_false]
    rw [bobTry_eq_prefix, hp]
    simp; rfl
  obtain ⟨hid, hsg, hky, hone⟩ := Coupling.bobPrefix_facts o prm tk s w p hp
  rw [hL p hp]
  have hm : (Option.map (scrubPS d) <$> (Except.ok (some p) : Ans t (Option (BParams t)))) =
      Except.ok (some (scrubPS d p)) := rfl
  rw [hm]
  simp only [scrubPS]
  by_cases hc : o.canonical p.base = true
  swap
  · simp [hc, bobCore]; rfl
  simp only [hc, ↓reduceIte]
  rcases h2 : o.agree p.identity.2 p.base with e | d₂
  · simp [bobCore, hc, h2]
    rcases o.agree p.signed.2 p.remote <;> rfl
  rcases h4 : Option.mapM (fun k => o.agree k.2 p.base) p.one with e | d₄
  · simp [bobCore, hc, h2, h4]
    rcases o.agree p.signed.2 p.remote <;> try rfl
    rcases o.agree p.signed.2 p.base <;> rfl
  rcases h5 : o.decaps p.kyber.2 p.ct with e | ss
  · simp [bobCore, hc, h2, h4, h5]
    rcases o.agree p.signed.2 p.remote <;> try rfl
    rcases o.agree p.signed.2 p.base <;> rfl
  simp only [h4]
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, odhDeriveQ_run', hJ]
  simp only [godhImpl, QueryImpl.add_apply_inl]
  have hg2 : good d₂ := hAG tk.ik p.base d₂ hik (by rw [← hid]; exact h2)
  have hgs : good ss := hDG s.pq hpq p.ct ss (by rw [← hky]; exact h5)
  have hg4 : ∀ v ∈ d₄, good v := by
    rcases hpo : p.one with _ | k
    · simp only [hpo, Option.mapM_none] at h4
      cases h4
      simp
    · have hk := hopk k (hone k hpo)
      simp only [hpo, Option.mapM_some] at h4
      rcases ha : o.agree k.2 p.base with e | v <;> simp [ha] at h4
      subst h4
      have := hAG k p.base v hk ha
      simpa using this
  rcases h1 : o.agree tk.spk.2 p.remote with e | d₁
  · have hB : ∃ e', bobCore o p = .error e' := by
      refine ⟨e, ?_⟩
      simp [bobCore, hc, hsg, h1]
    obtain ⟨e', hB⟩ := hB
    simp [h1, hB, StateT.run_bind, Except.toOption]
  rcases h3 : o.agree tk.spk.2 p.base with e | d₃
  · have hB : ∃ e', bobCore o p = .error e' := by
      refine ⟨e, ?_⟩
      simp [bobCore, hc, hsg, h1, h2, h3]
    obtain ⟨e', hB⟩ := hB
    simp [h1, h3, hg2, hB, StateT.run_bind, Except.toOption]
  obtain ⟨k, hk, -⟩ := hDR d₁ d₂ d₃ d₄ ss (hAG _ _ _ hspk h1) hg2 (hAG _ _ _ hspk h3) hg4 hgs
  have hB : bobCore o p = .ok (k, (d₁, d₂, d₃, d₄, ss)) := by
    simp [bobCore, hc, hsg, h1, h2, h3, h4, h5, hk]
  rw [hB]
  rw [mapM_lit _ d₄ (fun v hv => by simp [hg4 v hv])]
  simp only [Except.toOption, hg2, hgs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  by_cases hch : g.chal = some (d₁, d₂, d₃, d₄, ss)
  · obtain ⟨ks, hks⟩ := hcons _ hch
    simp [hch, hks, StateT.run_bind, scrubVS, scrubPS, odhBobOut]
  · rcases hn : g.chal with _ | c
    · simp [hn, hk, StateT.run_bind, scrubVS, scrubPS, StateT.run_set, odhBobOut]
    · rw [hn] at hch
      simp [hn, hch, hk, StateT.run_bind, scrubVS, scrubPS, odhBobOut]

/-- Keys with the post-quantum ratchet key replaced by `k`. -/
def keysK (k : t.Key) (ks : Keys t) : Keys t := { ks with pqr := k }

/-- The map of Alice's states of `aeRed₅` to `odhRed₅`: the tag is `true`; on the challenge path
her view carries her identity private half in the base key and the game key `k` as the
post-quantum ratchet key. -/
def aA (k : t.Key) : AliceState t Msg Bool → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g =>
      .sent uk (if g then ⟨(scrubBase uk.ik.2 av).params, keysK k av.keys, av.ct⟩ else av) enc true
  | .done uk av enc g =>
      .done uk (if g then ⟨(scrubBase uk.ik.2 av).params, keysK k av.keys, av.ct⟩ else av) enc true

/-- The map of Bob's states of `aeRed₅` to `odhRed₅`: the signed prekey's private half is `d`, and
a session with tag `true` holds the game key `k` as the post-quantum ratchet key. -/
def bA (k : t.Key) (d : t.Priv) : BobState t Unit Bool → BobState t Unit Bool
  | .dead => .dead
  | .awaiting tk s h => .awaiting (scrubSpk d tk) s h
  | .done tk s h bv g =>
      .done (scrubSpk d tk) s h (scrubVS d (if g then ⟨bv.params, keysK k bv.keys⟩ else bv)) g

/-- The reduction state of `odhRed₅` for a reduction state of `aeRed₅`. -/
def redA (k : t.Key) (r : RedState t) : RedState t :=
  { RedState.init with chalKeys := r.chalKeys.map (keysK k) }

theorem bobOut_bA (k : t.Key) (d : t.Priv) (st : BobState t Unit Bool) :
    bobOut (bA k d st) = bobOut st := by
  rcases st with _ | _ | ⟨tk, s, h, bv, g⟩
  · rfl
  · rfl
  · cases g <;> rfl

theorem ae_bobKeys_run (k dk : t.Key) (uk : AliceLT t Msg) (tk tk' : BobLT t) (s : BobSession t)
    (w : Wire t) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k)
      (((aeHooks o ae prm msg hasOPK kind .dh false dk uk tk).bobKeys tk' s () w).run r)).run L =
      pure (match loggedBob o prm false ⟨none, []⟩ tk' s w with
        | some (bv, km) => ((some (match r.chalKeys with
            | some ks => if r.chalKm = some km then ({ bv with keys := ks }, true) else (bv, false)
            | none => (bv, false)), r), L)
        | none => ((none, r), L)) := by
  unfold loggedBob
  simp only [Invariants.loggedOps_false, aeHooks]
  rcases hb : bobTry o prm tk' s w with e | _ | bv
  · simp
  · simp
  · rcases hc : bobCore o bv.params with e | ⟨ks, km⟩
    · simp [hc]
    · rcases hk : r.chalKeys with _ | ks'
      · simp [StateT.run_bind, hk, hc]
      · by_cases hm : r.chalKm = some km <;> simp [StateT.run_bind, hk, hm, hc]

/-- The keys of the challenge with the post-quantum ratchet key `k` fixed. -/
def kf (k : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let c ← $ᵗ t.Key
  pure ⟨r, c, 0, k⟩

/-- The game of `odhRed₅` with the challenge's post-quantum ratchet key fixed to `k`. -/
abbrev Wo (b : EC t) (k : t.Key) := AEAD.withUnif (godhWith o good b (kf k))

/-- The game state after a step of Bob in `odhRed`. -/
def ghostOf (st : BobState t Unit Bool) (w : UMsg t C) (g : GODHState t) : GODHState t :=
  match st, w with
  | .awaiting tk s _, .initial wi _ =>
      match loggedBob o prm false ⟨none, []⟩ tk s wi with
      | some (_, km) => if g.chal.isNone then { g with log := g.log ++ [km] } else g
      | none => g
  | _, _ => g

theorem init_ae (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (g : GODHState t) :
    (simulateQ (Wo o good tk.spk k)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).init
        (scrubSpk d tk)).run (redA k r))).run g =
      (fun z => ((mapI (bA k d) z.1.1, redA k z.1.2), g)) <$>
        (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .dh false dk uk
          tk)).init tk).run r)).run L := by
  have hσ : (scrubSpk d tk).spkSig = tk.spkSig := rfl
  simp only [recipient, hσ]
  rcases tk.spkSig with e | σ
  · simp [mapI, bA]
  · simp only [odhHooks, aeHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run',
      liftM_ae_run, bind_map_left, map_bind, bind_assoc]
    refine bind_congr (m := ProbComp) fun s? => ?_
    rcases s? with _ | sess
    · simp [mapI, bA]
    · simp [mapI, bA, bundleOf, scrubSpk, StateT.run_modify, redA]

/-- Bob's step of `odhRed₅` with the eager game is his step in `aeRed₅`, mapped, when his session
holds his long-term input, a drawn Kyber pair and a valid one-time key, the game's challenge is
the challenge key material of `aeRed₅`, and the challenge keys are stored with it. -/
theorem bob_ae (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (st : BobState t Unit Bool)
    (hst : ∀ tk' s h, st = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k)
    (w : UMsg t C) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool)
    (g : GODHState t) (hc1 : g.chal = r.chalKm)
    (hc2 : ∀ km, r.chalKm = some km → ∃ ks, r.chalKeys = some ks) :
    (simulateQ (Wo o good tk.spk k)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (bA k d st)
        w).run (redA k r))).run g =
      (fun z => ((mapR (bA k d) z.1.1, redA k z.1.2), ghostOf o prm st w g)) <$>
        (simulateQ (ctxJ ae k) (((recipient prm (aeHooks o ae prm msg hasOPK kind .dh false dk uk
          tk)).step st w).run r)).run L := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bA, mapR, ghostOf]; done)
  obtain ⟨rfl, hpq, hopk⟩ := hst _ _ _ rfl
  cases h
  simp only [recipient, bA, StateT.run_bind, simulateQ_bind]
  rw [odh_bobKeys_run₂ o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk' d hik hspk sess hpq
    hopk wi ⟨none, []⟩ (godhWith o good tk'.spk (kf k)) (fun _ => rfl) (redA k r) g (fun km h => by
      obtain ⟨ks, hks⟩ := hc2 km (hc1 ▸ h); exact ⟨keysK k ks, by simp [redA, hks]⟩),
    ae_bobKeys_run o ae prm msg hasOPK kind k dk uk tk' tk' sess wi r L]
  simp only [pure_bind, ghostOf]
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk' sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  · by_cases hm : r.chalKm = some km
    · obtain ⟨ks, hks⟩ := hc2 km hm
      have hg : g.chal = some km := hc1.trans hm
      simp only [odhBobOut, hg, ↓reduceIte, redA, hks, Option.map_some, hm, pure_bind]
      have had1 : bobAD (⟨scrubPS d bv.params, keysK k ks⟩ : BView t) = bobAD bv := rfl
      have had2 : bobAD (⟨bv.params, ks⟩ : BView t) = bobAD bv := rfl
      have hch : (keysK k ks).chain = ks.chain := rfl
      have hpq' : (keysK k ks).pqr = k := rfl
      simp only [odhHooks, aeHooks, had1, had2, hch, hpq', Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rcases hd : ae.decrypt ks.chain (bobAD bv) c with _ | m
      · simp [hd, mapR, hks]
      · simp [hd, aeEncQ_run, liftM_odh_run', StateT.run_bind, mapR, bA, scrubVS, hks, keysK]
    · have hg : ¬ g.chal = some km := by rw [hc1]; exact hm
      simp only [odhBobOut, hg, ↓reduceIte, pure_bind]
      have hae : (match r.chalKeys with
          | some ks => if r.chalKm = some km then (({ bv with keys := ks } : BView t), true)
            else (bv, false)
          | none => (bv, false)) = (bv, false) := by
        rcases r.chalKeys with _ | ks <;> simp [hm]
      rw [hae]
      have had1 : bobAD (scrubVS d bv) = bobAD bv := rfl
      simp only [odhHooks, aeHooks, had1, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      have hk : (scrubVS d bv).keys = bv.keys := rfl
      rw [hk]
      rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
      · simp [hd, mapR, redA]
      · simp [hd, liftM_ae_run, liftM_odh_run', StateT.run_bind, mapR, bA, redA]

theorem odhChalQ_run' (Jg : GameImpl t) (c : GChallenge t) (r : RedState t) (g : GODHState t) :
    (simulateQ (AEAD.withUnif Jg) ((odhChalQ c).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> (Jg (Sum.inr c)).run g := by
  simp only [odhChalQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

open Classical in
theorem odh_alice_eager (hAG : AgreeGood o valid good) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (KD : ProbComp (Keys t)) (uk' : AliceLT t Msg) (hik : valid uk'.ik) (B : Bundle t)
    (r : RedState t) (g : GODHState t) (hg : g.chal = none) :
    (simulateQ (AEAD.withUnif (godhWith o good tk.spk KD))
      (((odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)).alice uk' B).run r)).run g =
      o.aliceDraw B.kyber >>= fun z => (match aliceAccept o prm uk' B z.1 z.2 with
        | some (av, rec) => if chalGuard o prm uk' B tk.spk.1 = true then
            (fun ks => ((some ({ scrubBase uk'.ik.2 av with keys := ks }, z.2, true),
              { r with chalKeys := some ks }),
              (⟨g.log, some rec.km, decide (rec.km ∈ g.log)⟩ : GODHState t))) <$> KD
          else pure ((some (av, z.2, true), r), g)
        | none => pure ((none, r), g)) := by
  simp only [odhHooks]
  by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
  swap
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = (scrubSpk d tk).spk.1)) = false :=
      by
      exact Bool.eq_false_iff.mpr hG
    simp only [hG', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      liftM_odh_run', bind_map_left]
    refine bind_congr fun z => ?_
    have hm := Invariants.aliceAccept_map_fst o prm uk' B z.1 z.2
    rcases ha : aliceTry o prm uk' B z.1 z.2 with e | av <;>
      rcases hb : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av', rec⟩ <;>
      rw [ha, hb] at hm <;> simp [Except.toOption] at hm
    · simp [hG]
    · subst hm
      simp [hG]
  have hG' : (aliceEligible o prm uk' B && decide (B.signed = (scrubSpk d tk).spk.1)) = true := hG
  have hel : aliceEligible o prm uk' B = true := by
    simp only [chalGuard, Bool.and_eq_true] at hG; exact hG.1
  have hsg : B.signed = tk.spk.1 := by
    simp only [chalGuard, Bool.and_eq_true, decide_eq_true_eq] at hG; exact hG.2
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, o.agree uk'.ik.2 B.signed = .ok d₁ := by
    simp only [aliceEligible, Bool.and_eq_true] at hel
    rcases h : o.agree uk'.ik.2 B.signed with e | d₁
    · rw [h] at hel; simp [Except.isOk, Except.toBool] at hel
    · exact ⟨d₁, rfl⟩
  have hgd : good d₁ := hAG uk'.ik B.signed d₁ hik hd₁
  simp only [hG', ↓reduceIte, hd₁, StateT.run_bind, simulateQ_bind, odhChalQ_run',
    bind_map_left]
  have hW : (godhWith o good tk.spk KD (Sum.inr ⟨B.kyber, d₁, B.identity, B.one⟩)).run g =
      (chalWith o good tk.spk KD ⟨B.kyber, d₁, B.identity, B.one⟩).run g := rfl
  rw [hW, chalWith_run o good tk.spk KD _ g hg, bind_assoc]
  refine bind_congr fun z => ?_
  have hel' := hel
  simp only [aliceEligible, Bool.and_eq_true, decide_eq_true_eq] at hel'
  obtain ⟨⟨⟨⟨⟨⟨hpin, hv₁⟩, hv₂⟩, hacc⟩, -⟩, hid⟩, hone⟩ := hel'
  obtain ⟨self, hself⟩ : ∃ self, o.account uk'.ik.1 prm.a B.identity prm.b = .ok self := by
    rcases h : o.account uk'.ik.1 prm.a B.identity prm.b with e | self
    · rw [h] at hacc; simp [Except.isOk, Except.toBool] at hacc
    · exact ⟨self, rfl⟩
  rcases z with ⟨key, enc⟩
  rcases key with e | a
  · have : aliceAccept o prm uk' B (.error e) enc = none := by
      unfold aliceAccept
      rcases h : aliceTry o prm uk' B (.error e) enc with e' | av
      · rfl
      · exact absurd (SigBad.aliceTry_ok_facts o prm uk' B _ _ av h).2.2.2.2.2.1 (by simp)
    simp [this, StateT.run_bind]
  rcases enc with e | ⟨ss, ct⟩
  · have : aliceAccept o prm uk' B (.ok a) (.error e) = none := by
      unfold aliceAccept
      rcases aliceTry o prm uk' B (.ok a) (.error e) <;> rfl
    simp [this, StateT.run_bind]
  rw [Coupling.aliceAccept_eq_core o prm uk' B a ss ct self hpin hv₁ hv₂ hself]
  rw [← hsg, Coupling.aliceCore_ok]
  have hG2 : chalGuard o prm uk' B B.signed = true := hsg ▸ hG
  have hpO : ∀ k, (pOf uk' B k self).identity.2 = uk'.ik.2 ∧ (pOf uk' B k self).signed = B.signed
      ∧ (pOf uk' B k self).base = k ∧ (pOf uk' B k self).remote = B.identity ∧
      (pOf uk' B k self).one = B.one := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [(hpO a).1, (hpO a).2.1, (hpO a).2.2.1, (hpO a).2.2.2.1, (hpO a).2.2.2.2]
  simp only [hG2, ↓reduceIte, pure_bind, hd₁, Except.toOption, Option.bind_some]
  have hci : chalInp o good tk.spk ⟨B.kyber, d₁, B.identity, B.one⟩ a ss =
      ((o.agree a.2 B.identity).toOption.bind fun d₂ => (o.agree a.2 B.signed).toOption.bind
        fun d₃ => (B.one.mapM fun Y => (o.agree a.2 Y).toOption).bind fun d₄ =>
          some (d₁, d₂, d₃, d₄, ss)) := by
    simp [chalInp, hgd, hsg]
  rw [hci]
  rcases h2 : o.agree a.2 B.identity with e | d₂
  · simp [h2, StateT.run_bind, Except.toOption]
  rcases h3 : o.agree a.2 B.signed with e | d₃
  · simp [h2, h3, StateT.run_bind, Except.toOption]
  have hdum : ∀ ks, aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B
      (.ok (a.1, uk'.ik.2)) (.ok (ss, ct)) = .ok ⟨pOf uk' B (a.1, uk'.ik.2) self, ks, ct⟩ :=
    fun ks => Coupling.aliceTry_dummy_eq o prm uk' B a.1 ss ct ks self hel hself

  rcases hone' : B.one with _ | y
  · rcases h5 : o.derive d₁ d₂ d₃ none ss with e | kr
    · simp [h2, h3, hone', h5, StateT.run_bind, Except.toOption]
    · simp [h2, h3, hone', h5, StateT.run_bind, Except.toOption, hdum, StateT.run_modify,
        scrubBase, pOf,
        map_bind]
  · rcases h4 : o.agree a.2 y with e | v
    · simp [h2, h3, hone', h4, StateT.run_bind, Except.toOption]
    rcases h5 : o.derive d₁ d₂ d₃ (some v) ss with e | kr
    · simp [h2, h3, hone', h4, h5, StateT.run_bind, Except.toOption]
    · simp [h2, h3, hone', h4, h5, StateT.run_bind, Except.toOption, hdum, StateT.run_modify,
        scrubBase, pOf,
        map_bind]



/-- The challenge keys of `aeRed₅`: fresh root and chain keys and the placeholder `dk` as the
post-quantum ratchet key. -/
def hk (dk : t.Key) : ProbComp (Keys t) := do
  let r ← $ᵗ t.Key
  let x ← $ᵗ t.Key
  pure ⟨r, x, 0, dk⟩

theorem kf_eq (k dk : t.Key) : kf k = keysK k <$> hk dk := by
  simp [kf, hk, keysK, map_bind]

theorem keysDist_eq : keysDist t =ᵈ (($ᵗ t.Key : ProbComp t.Key) >>= fun p => kf p) := by
  simp only [keysDist, kf]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  refine EvalDistEq.bind_right _ fun r => ?_
  exact (EvalDistEq.bind_bind_swap _ _ _).symm

theorem ae_alice_run (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (uk' : AliceLT t Msg)
    (B : Bundle t) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) :
    (simulateQ (ctxJ ae k)
      (((aeHooks o ae prm msg hasOPK kind .dh false dk uk tk).alice uk' B).run r)).run L =
      o.aliceDraw B.kyber >>= fun z => (match aliceAccept o prm uk' B z.1 z.2 with
        | some (av, rec) => if chalGuard o prm uk' B tk.spk.1 = true then
            (fun ks => ((some ({ av with keys := ks }, z.2, true),
              { r with chalKm := some rec.km, chalKeys := some ks }), L)) <$> hk dk
          else pure ((some (av, z.2, false), r), L)
        | none => pure ((none, r), L)) := by
  simp only [aeHooks]
  by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = tk.spk.1)) = true := hG
    simp only [hG', ↓reduceIte, StateT.run_bind, simulateQ_bind, liftM_ae_run, bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨key, enc⟩ := z
    simp only
    rcases ha : aliceTry o prm uk' B key enc with e | av
    · have : aliceAccept o prm uk' B key enc = none := by unfold aliceAccept; rw [ha]
      simp [this]
    rcases hc : (aliceCore o av.params enc).1 with e | ⟨kk, cc, km⟩
    · have : aliceAccept o prm uk' B key enc = none := by
        unfold aliceAccept; rw [ha]
        rcases enc with e' | ⟨ss, ct⟩
        · rfl
        · simp [hc]
      simp [this, hc]
    · rcases enc with e' | ⟨ss, ct⟩
      · exact absurd hc (Invariants.aliceCore_error_enc o _ _ _)
      have : aliceAccept o prm uk' B key (.ok (ss, ct)) =
          some (av, ⟨av.params.kyber, ct, ss, aliceAD av, km⟩) := by
        unfold aliceAccept; rw [ha]; simp [hc]
      simp [this, hG, hk, hc, StateT.run_bind, StateT.run_modify, liftM_ae_run, map_bind]
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = tk.spk.1)) = false :=
      Bool.eq_false_iff.mpr hG
    simp only [hG', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      liftM_ae_run, bind_map_left]
    refine bind_congr fun z => ?_
    have hm := Invariants.aliceAccept_map_fst o prm uk' B z.1 z.2
    rcases ha : aliceTry o prm uk' B z.1 z.2 with e | av <;>
      rcases hb : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av', rec⟩ <;>
      rw [ha, hb] at hm <;> simp [Except.toOption] at hm
    · simp [hG]
    · subst hm
      simp [hG]

/-- The game state of `odhRed₅` after a step of Alice in `aeRed₅` from `r` to `r'`. -/
def ghostA (r r' : RedState t) (g : GODHState t) : GODHState t :=
  match r.chalKm, r'.chalKm with
  | none, some km => ⟨g.log, some km, decide (km ∈ g.log)⟩
  | _, _ => g

theorem ghostA_same (r : RedState t) (g : GODHState t) : ghostA r r g = g := by
  unfold ghostA; rcases r.chalKm <;> rfl

/-- Alice's step of `odhRed₅` with the eager game is her step in `aeRed₅`, mapped. -/
theorem alice_ae (hAG : AgreeGood o valid good) (k dk : t.Key) (uk : AliceLT t Msg)
    (tk : BobLT t) (d : t.Priv) (st : AliceState t Msg Bool) (w : UMsg t C) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (g : GODHState t)
    (hst : ∀ uk', st = .start uk' →
      valid uk'.ik ∧ r.chalKm = none ∧ r.chalKeys = none ∧ g.chal = none) :
    (simulateQ (Wo o good tk.spk k)
      (((initiator prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (aA k st)
        w).run (redA k r))).run g =ᵈ
      (fun z => ((mapR (aA k) z.1.1, redA k z.1.2), ghostA r z.1.2 g)) <$>
        (simulateQ (ctxJ ae k) (((initiator prm (aeHooks o ae prm msg hasOPK kind .dh false dk uk
          tk)).step st w).run r)).run L := by
  rcases st with uk' | ⟨uk', av, enc, g'⟩ | ⟨uk', av, enc, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (first
    | (simp [initiator, aA, mapR, ghostA_same]; done)
    | (simp [initiator, aA, mapR, ghostA_same]; exact EvalDistEq.rfl))
  · obtain ⟨hik, hkm, hks, hgc⟩ := hst uk' rfl
    simp only [initiator, aA, StateT.run_bind, simulateQ_bind]
    rw [odh_alice_eager o ae prm msg hasOPK kind valid good hAG uk tk d (kf k) uk' hik B (redA k r)
        g
      hgc,
      ae_alice_run o ae prm msg hasOPK kind k dk uk tk uk' B r L]
    simp only [map_bind, bind_assoc]
    refine EvalDistEq.bind_right _ fun z => ?_
    rcases hacc : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp [mapR, ghostA_same]
    by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
    · simp only [hG, ↓reduceIte, kf_eq k dk, bind_map_left, map_bind]
      refine EvalDistEq.bind_right _ fun ks => ?_
      have hk1 : ({ scrubBase uk'.ik.2 av with keys := keysK k ks } : AView t).keys.chain =
          ks.chain := rfl
      have had : aliceAD ({ scrubBase uk'.ik.2 av with keys := keysK k ks } : AView t) =
          aliceAD av := rfl
      have hw : wireOf prm B ({ scrubBase uk'.ik.2 av with keys := keysK k ks } : AView t) =
          wireOf prm B av := rfl
      simp only [odhHooks, aeHooks, hk1, had, hw, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind, liftM_odh_run', liftM_ae_run, bind_map_left, map_bind,
        pure_bind, simulateQ_pure, StateT.run_pure]
      have hw' : wireOf prm B ({ av with keys := ks } : AView t) = wireOf prm B av := rfl
      have had' : aliceAD ({ av with keys := ks } : AView t) = aliceAD av := rfl
      simp only [hw', had']
      refine EvalDistEq.bind_right _ fun cc => ?_
      simp [mapR, aA, redA, ghostA, hkm, hks, keysK, scrubBase]
    · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind]
      simp only [odhHooks, aeHooks, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind, liftM_odh_run', liftM_ae_run, bind_map_left, map_bind,
        pure_bind, simulateQ_pure, StateT.run_pure]
      refine EvalDistEq.bind_right _ fun cc => ?_
      simp [mapR, aA, redA, ghostA_same]
  · simp only [initiator, aA]
    cases g'
    · simp only [Bool.false_eq_true, ↓reduceIte, odhHooks, aeHooks, Bool.not_false,
        Bool.true_and, Bool.false_and]
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd, mapR, ghostA_same]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aA, ghostA_same]
    · have hk1 : (⟨(scrubBase uk'.ik.2 av).params, keysK k av.keys, av.ct⟩ : AView t).keys.pqr =
          k := rfl
      have had : aliceAD (⟨(scrubBase uk'.ik.2 av).params, keysK k av.keys, av.ct⟩ : AView t) =
          aliceAD av := rfl
      have hk2 : (keysK k av.keys).pqr = k := rfl
      simp only [↓reduceIte, odhHooks, aeHooks, Bool.not_false, Bool.true_and, hk1, hk2, had,
        StateT.run_bind, simulateQ_bind, aeDecQ_run, pure_bind, simulateQ_pure, StateT.run_pure]
      rcases hd : ae.decrypt k (aliceAD av) c with _ | m
      · simp [hd, mapR, ghostA_same]
      · by_cases hm : m = uk'.msg <;> simp [hd, hm, mapR, aA, ghostA_same]

section JA

/-- The state of `aeRed₅` under the INT-CTXT game. -/
abbrev AState (H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))) :=
  (AKE.UAKE.Env (uakeSim prm H) × RedState t) × (List ((t.Pub × t.Pub × t.PK) × C) × Bool)

/-- The hooks of `aeRed₅`. -/
abbrev aeH (dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  aeHooks o ae prm msg hasOPK kind .dh false dk uk tk

/-- The handler of `aeRed₅` under the INT-CTXT game for the key `k`. -/
noncomputable abbrev compA (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  compI (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH o ae prm msg hasOPK kind dk uk tk) tk

/-- The handler of `odhRed₅` under the game whose challenge has the post-quantum ratchet key
`k`. -/
noncomputable abbrev compOE (k : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  compI (prm := prm) (godhWith o good tk.spk (kf k))
    (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)) (scrubSpk d tk)

/-- The game state of `odhRed₅` after a step of `aeRed₅`, from the query and the states before
and after the step. -/
def upd {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (pre post : AState prm H) (g : GODHState t) :
    GODHState t :=
  match q with
  | .inr (.stepT sid w) =>
      match pre.1.1.tSessions[sid]? with
      | some ts => if ts.key = none then ghostOf o prm ts.state w g else g
      | none => g
  | .inr (.stepChallenge _) => if pre.1.1.challengeDone then g else ghostA pre.1.2 post.1.2 g
  | _ => g

/-- The joint world: `aeRed₅` with the game state of `odhRed₅` as a ghost. -/
noncomputable abbrev jaImpl (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) :=
  ghostImpl (compA o ae prm msg hasOPK kind k dk uk tk)
    (upd o prm (H := aeH o ae prm msg hasOPK kind dk uk tk))

/-- The map of a state of the joint world to the state of `odhRed₅`. -/
def πA (k : t.Key) (d : t.Priv) {dk : t.Key} {uk : AliceLT t Msg} {tk : BobLT t}
    (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t) :
    (AKE.UAKE.Env (uakeSim prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))) ×
      RedState t) × GODHState t :=
  ((envMap (aA k) (bA k d) x.1.1.1, redA k x.1.1.2), x.2)

/-- The invariant of the joint world for the projection to `odhRed₅`. -/
def JAInv (tk : BobLT t) {dk : t.Key} {uk : AliceLT t Msg}
    (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t) : Prop :=
  (∀ uk', (x.1.1.1.challenge.state : AliceState t Msg Bool) = .start uk' →
      valid uk'.ik ∧ x.1.1.2.chalKm = none ∧ x.1.1.2.chalKeys = none) ∧
  (∀ ts ∈ x.1.1.1.tSessions, ∀ tk' s h,
      (ts.state : BobState t Unit Bool) = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k) ∧
  x.2.chal = x.1.1.2.chalKm ∧
  (∀ km, x.1.1.2.chalKm = some km → ∃ ks, x.1.1.2.chalKeys = some ks)

theorem jaImpl_run (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t) :
    Prod.map id (πA o ae prm msg hasOPK kind k d) <$>
        ((jaImpl o ae prm msg hasOPK kind k dk uk tk) q).run x =
      Prod.map id (fun post => πA o ae prm msg hasOPK kind k d
        (post, upd o prm (H := aeH o ae prm msg hasOPK kind dk uk tk) q x.1 post x.2)) <$>
        ((compA o ae prm msg hasOPK kind k dk uk tk) q).run x.1 := by
  simp only [jaImpl, ghostImpl, StateT.run_mk, Functor.map_map]
  rfl

/-- **Every step** of the joint world, mapped to `odhRed₅`, has the distribution of the step of
`odhRed₅` under the eager game, from a state with `JAInv`. -/
theorem ja_step (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t)
    (hx : JAInv o ae prm msg hasOPK kind valid tk x) :
    Prod.map id (πA o ae prm msg hasOPK kind k d) <$>
        ((jaImpl o ae prm msg hasOPK kind k dk uk tk) q).run x =ᵈ
      ((compOE o ae prm msg hasOPK kind good k uk tk d) q).run
        (πA o ae prm msg hasOPK kind k d x) := by
  rw [jaImpl_run]
  rcases x with ⟨⟨⟨e, r⟩, L⟩, g⟩
  obtain ⟨hA, hB, hc1, hc2⟩ := hx
  rcases q with u | op
  · rw [compI_inl_run, compI_inl_run, Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [compI_inr_run, πA, compI_inr_run, opImpl_openT_run, opImpl_openT_run]
    refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
      rw [init_ae o ae prm msg hasOPK kind good k dk uk tk d r L g]; exact EvalDistEq.rfl)
      fun z _ => ?_
    have h := openNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
      (aA k) (bA k d) e z.1.1
    refine ⟨congrArg Prod.fst h, ?_⟩
    have h2 := congrArg Prod.snd h
    simp only [Prod.map, id] at h2
    simp only [πA, upd, h2]
  · rw [compI_inr_run, πA, compI_inr_run, opImpl_stepT_run, opImpl_stepT_run,
      envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp [upd, h]
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | kk
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bA k d) ts).key = none := hk
      simp only [Option.map_some, hk', hk]
      refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _ (by
        erw [bob_ae o ae prm msg hasOPK kind valid good hAG hDG hDR k dk uk tk d hik hspk ts.state
          (fun tk' s' h' hst => hB ts (List.mem_of_getElem? h) tk' s' h' hst) w r L g hc1 hc2]
        exact EvalDistEq.rfl) fun z _ => ?_
      have h1 := tNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        (aA k) (bA k d) (bobOut_bA k d) e sid ts w z.1.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [πA, upd, h2, h, hk, ↓reduceIte]
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bA k d) ts).key = some kk := hk
      simp only [Option.map_some, hk', hk]
      simp [upd, h, hk]
      exact EvalDistEq.rfl
  · rw [compI_inr_run, πA, compI_inr_run, opImpl_revealT_run, opImpl_revealT_run,
      ← revealNext_envMap (aA k) (bA k d)]
    simp [upd]
    exact EvalDistEq.rfl
  · rw [compI_inr_run, πA, compI_inr_run, opImpl_stepChallenge_run,
      opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine joint_step2 _ _ _ _ _ _ _ _ _ _ _ _
        (alice_ae o ae prm msg hasOPK kind valid good hAG k dk uk tk d e.challenge.state w r L g
          (fun uk' h => ⟨(hA uk' h).1, (hA uk' h).2.1, (hA uk' h).2.2, hc1.trans (hA uk' h).2.1⟩))
        fun z _ => ?_
      have h1 := chalNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        (aA k) (bA k d) e w z.1.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [πA, upd, h2, hd, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [↓reduceIte, upd, hd]
      exact EvalDistEq.rfl

section AEMem

theorem ae_init_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((recipient prm (aeH o ae prm msg hasOPK kind dk uk
      tk)).init tk).run r)).run L)) :
    z.1.2.chalKm = r.chalKm ∧ z.1.2.chalKeys = r.chalKeys ∧ z.2 = L ∧
      ((z.1.1.state : BobState t Unit Bool) = .dead ∨ ∃ sess,
        (z.1.1.state : BobState t Unit Bool) = .awaiting tk sess () ∧
          some sess ∈ support (openDraw o hasOPK kind tk)) := by
  simp only [recipient, aeH, aeHooks] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · simp only [StateT.run_bind, simulateQ_bind, liftM_ae_run, bind_map_left] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    obtain ⟨s?, hs?, hy⟩ := support_bind_exists hy
    rcases s? with _ | sess
    · simp at hy; subst hy; simp at hz; subst hz; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · simp [StateT.run_modify, StateT.run_bind] at hy; subst hy
      simp at hz; subst hz
      exact ⟨rfl, rfl, rfl, Or.inr ⟨sess, rfl, hs?⟩⟩

theorem ae_bob_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (st : BobState t Unit Bool)
    (w : UMsg t C) (r : RedState t) (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((recipient prm (aeH o ae prm msg hasOPK kind dk uk
      tk)).step st w).run r)).run L)) :
    z.1.2 = r ∧ ((z.1.1 = .reject ∧ z.2 = L) ∨ ∃ tk' sess h bv g c,
      st = .awaiting tk' sess h ∧ z.1.1 = .acceptAndSend (.done tk' sess h bv g) (.confirmation c)
          true ∧
      (g = false → z.2 = L) ∧ (g = true → z.2 = (L.1 ++ [(bobAD bv, c)], L.2))) := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g'⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  cases h
  simp only [recipient, StateT.run_bind, simulateQ_bind, aeH,
    ae_bobKeys_run o ae prm msg hasOPK kind k dk uk tk tk' sess wi r L, pure_bind] at hz
  rcases hlb : loggedBob o prm false ⟨none, []⟩ tk' sess wi with _ | ⟨bv, km⟩ <;>
    simp only [hlb] at hz
  · simp at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · generalize hres : (match r.chalKeys with
        | some ks => if r.chalKm = some km then (({ bv with keys := ks } : BView t), true)
          else (bv, false)
        | none => (bv, false)) = res at hz
    obtain ⟨bv', g⟩ := res
    simp only [aeHooks, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at hz
    rcases hd : ae.decrypt bv'.keys.chain (bobAD bv') c with _ | m
    · simp [hd] at hz; subst hz; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · cases g
      · simp [hd, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, Or.inr ⟨_, _, _, _, _, _, rfl, rfl, fun _ => rfl, fun h => by simp at h⟩⟩
      · simp [hd, StateT.run_bind, aeEncQ_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, Or.inr ⟨_, _, _, _, _, _, rfl, rfl, fun h => by simp at h, fun _ => rfl⟩⟩

theorem ae_alice_mem (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (st : AliceState t Msg Bool) (w : UMsg t C) (r : RedState t)
    (L : List ((t.Pub × t.Pub × t.PK) × C) × Bool) (z)
    (hz : z ∈ support ((simulateQ (ctxJ ae k) (((initiator prm (aeH o ae prm msg hasOPK kind dk uk
      tk)).step st w).run r)).run L)) :
    z.2.1 = L.1 ∧ (L.2 = true → z.2.2 = true) ∧
    ((z.1.1 = .reject ∧ z.1.2 = r) ∨
      (∃ uk' av enc g c, st = .start uk' ∧ z.1.1 = .acceptAndSend (.sent uk' av enc g) c false ∧
        (z.1.2 = r ∨ ∃ km ks, z.1.2 = { r with chalKm := some km, chalKeys := some ks }) ∧
        (g = false → ∃ B y, w = .bundle B ∧ y ∈ support (o.aliceDraw B.kyber) ∧
          aliceTry o prm uk' B y.1 y.2 = .ok av ∧ chalGuard o prm uk' B tk.spk.1 = false)) ∨
      (∃ uk' av enc g, st = .sent uk' av enc g ∧ z.1.1 = .complete (.done uk' av enc g) ∧
        z.1.2 = r ∧ (g = true → ∃ c, w = .confirmation c ∧
          (z.2.2 = true ∨ (aliceAD av, c) ∈ L.1)))) := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator] at hz; subst hz; exact ⟨rfl, id, Or.inl ⟨rfl, rfl⟩⟩)
  · simp only [initiator, StateT.run_bind, simulateQ_bind, aeH,
      ae_alice_run o ae prm msg hasOPK kind k dk uk tk uk' B r L, bind_assoc] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases hacc : aliceAccept o prm uk' B y.1 y.2 with _ | ⟨av, rec⟩ <;> simp only [hacc] at hz
    · simp at hz; subst hz; exact ⟨rfl, id, Or.inl ⟨rfl, rfl⟩⟩
    · by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
      · simp only [hG, ↓reduceIte, bind_map_left] at hz
        obtain ⟨ks, -, hz⟩ := support_bind_exists hz
        simp [aeHooks, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        exact ⟨rfl, id, Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inr ⟨_, _, rfl⟩,
          fun h => by simp at h⟩)⟩
      · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure_bind] at hz
        simp [aeHooks, StateT.run_bind, liftM_ae_run] at hz
        obtain ⟨c', -, rfl⟩ := hz
        have hm := Invariants.aliceAccept_map_fst o prm uk' B y.1 y.2
        rw [hacc] at hm
        have hok : aliceTry o prm uk' B y.1 y.2 = .ok av := by
          rcases ha : aliceTry o prm uk' B y.1 y.2 with e | av'
          · rw [ha] at hm; simp [Except.toOption] at hm
          · rw [ha] at hm; simp [Except.toOption] at hm; rw [hm]
        exact ⟨rfl, id, Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, Or.inl rfl,
          fun _ => ⟨B, y, rfl, hy, hok, by simpa using hG⟩⟩)⟩
  · simp only [initiator, aeH, aeHooks, Bool.not_false, Bool.true_and] at hz
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
      · simp [hd] at hz; subst hz; exact ⟨rfl, id, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hm : m = uk'.msg <;> simp [hd, hm] at hz <;> subst hz
        · exact ⟨rfl, id, Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, rfl, fun h => by cases h⟩)⟩
        · exact ⟨rfl, id, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [↓reduceIte, StateT.run_bind, simulateQ_bind, aeDecQ_run, pure_bind] at hz
      rcases hd : ae.decrypt k (aliceAD av) c with _ | m
      · simp [hd] at hz; subst hz
        exact ⟨rfl, fun h => by simp [h], Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hm : m = uk'.msg <;> simp [hd, hm] at hz <;> subst hz
        · refine ⟨rfl, fun h => by simp [h], Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, rfl,
            fun _ => ⟨c, rfl, ?_⟩⟩)⟩
          by_cases hin : (aliceAD av, c) ∈ L.1
          · exact Or.inr hin
          · exact Or.inl (by simp [hin])
        · exact ⟨rfl, fun h => by simp [h], Or.inl ⟨rfl, rfl⟩⟩

end AEMem

theorem ghostOf_chal (st : BobState t Unit Bool) (w : UMsg t C) (g : GODHState t) :
    (ghostOf o prm st w g).chal = g.chal := by
  unfold ghostOf
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- **The invariant of the joint world** is kept by every step. -/
theorem jainv_step (hEC : EcKeysValid o valid) (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t)
    (hx : JAInv o ae prm msg hasOPK kind valid tk x) (z)
    (hz : z ∈ support (((jaImpl o ae prm msg hasOPK kind k dk uk tk) q).run x)) :
    JAInv o ae prm msg hasOPK kind valid tk z.2 := by
  obtain ⟨pre, g⟩ := x
  simp only [jaImpl, ghostImpl, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  refine comp_rel (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH o ae prm msg hasOPK kind dk uk tk) tk
    (fun y => JAInv o ae prm msg hasOPK kind valid tk (y, g))
    (fun q y y' => JAInv o ae prm msg hasOPK kind valid tk
      (y', upd o prm (H := aeH o ae prm msg hasOPK kind dk uk tk) q y y' g))
    (fun u y hy => hy) ?_ ?_ ?_ ?_ ?_ ?_ q pre hx w hw
  · intro e r L w' hy z hz hd
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨-, -, hcase⟩ := ae_alice_mem o ae prm msg hasOPK kind k dk uk tk _ w' r L z hz
    have hch : ∀ res, (chalNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e w' res).2.tSessions =
        e.tSessions := by intro res; cases res <;> rfl
    simp only [upd, hd, Bool.false_eq_true, ↓reduceIte]
    rcases hcase with ⟨h1, h2⟩ | ⟨uk', av, enc, g', c, hst, h1, h2, -⟩ |
      ⟨uk', av, enc, g', hst, h1, h2, -⟩
    · rw [h1, h2, ghostA_same]
      exact ⟨hA, hB, hc1, hc2⟩
    · rw [h1]
      refine ⟨fun uk'' h => by simp [chalNext] at h, fun ts hts => hB ts (by rw [← hch]; exact hts),
        ?_, ?_⟩
      · rcases h2 with h2 | ⟨km, ks, h2⟩
        · rw [h2, ghostA_same]; exact hc1
        · have hr : r.chalKm = none := (hA uk' hst).2.1
          rw [h2]; simp [ghostA, hr]
      · rcases h2 with h2 | ⟨km, ks, h2⟩
        · rw [h2]; exact hc2
        · rw [h2]; simp
    · rw [h1, h2, ghostA_same]
      exact ⟨fun uk'' h => by simp [chalNext] at h, fun ts hts => hB ts (by rw [← hch]; exact hts),
        hc1, hc2⟩
  · intro e r L w' hy hd
    simp only [upd, hd, ↓reduceIte]
    exact hy
  · intro e r L sid ts w' hy hts hk z hz
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨h1, hres⟩ := ae_bob_mem o ae prm msg hasOPK kind k dk uk tk _ w' r L z hz
    simp only [upd, hts, hk, ↓reduceIte]
    have hc : (tNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid ts w' z.1.1).2.challenge =
        e.challenge := by cases z.1.1 <;> rfl
    refine ⟨fun uk' h => by rw [hc] at h; rw [h1]; exact hA uk' h, ?_, by
      show (ghostOf o prm ts.state w' g).chal = z.1.2.chalKm
      rw [h1]; exact (ghostOf_chal o prm _ _ g).trans hc1,
      by rw [h1]; exact hc2⟩
    intro ts' hts' tk' s' h' hst
    rcases hres with ⟨h2, -⟩ | ⟨tk'', sess, hh, bv, gg, c, -, h2, -, -⟩
    · rw [h2] at hts'; exact hB ts' hts' tk' s' h' hst
    · rw [h2] at hts'
      simp only [tNext] at hts'
      rcases List.mem_or_eq_of_mem_set hts' with h3 | h3
      · exact hB ts' h3 tk' s' h' hst
      · subst h3; cases hst
  · intro e r L sid w' hy hnone
    simp only [upd]
    rcases h : e.tSessions[sid]? with _ | ts
    · simpa [h] using hy
    · have := hnone ts h
      simpa [h, this] using hy
  · intro e r L hy z hz
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    obtain ⟨h1, h2, -, hst⟩ := ae_init_mem o ae prm msg hasOPK kind k dk uk tk r L z hz
    simp only [upd]
    refine ⟨fun uk' h => by rw [h1, h2]; exact hA uk' h, ?_, by rw [h1]; exact hc1,
      fun km h => by rw [h1] at h; rw [h2]; exact hc2 km h⟩
    intro ts hts tk' s' h hst'
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hB ts hts tk' s' h hst'
    · rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> erw [hst] at hst'
      · cases hst'
      · cases hst'
        refine ⟨rfl, ?_, fun k hk => hEC k (Coupling.openDraw_opk o hasOPK kind tk _ hsupp k hk)⟩
        rcases SigBad.openDraw_pair o hasOPK kind tk _ hsupp _ rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro e r L sid hy
    obtain ⟨hA, hB, hc1, hc2⟩ := hy
    simp only [upd]
    have hc : (revealNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨fun uk' h => hA uk' (by simpa only [hc] using h), ?_, hc1, hc2⟩
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hB
    · rcases hk : ts.key with _ | kk <;> simp only [hk]
      · exact hB
      · intro ts' hts' tk' s' h hst
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hB ts' h1 tk' s' h hst
        · subst h1
          exact hB ts (List.mem_of_getElem? hts) tk' s' h hst

section FInv

/-- A session with tag `true` that is done with the associated data `ad`, a key, and an acceptance
time below `bound`. -/
def TagDone {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (ts : AKE.UAKE.TSession (uakeSim prm H)) (ad : t.Pub × t.Pub × t.PK) (bound : ℕ) : Prop :=
  (∃ tk' s h bv, (ts.state : BobState t Unit Bool) = .done tk' s h bv true ∧ bobAD bv = ad) ∧
    (∃ kk, ts.key = some (some kk)) ∧ ∃ ti, AKE.UAKE.acceptTime ts.transcript = some ti ∧ ti < bound

/-- The pathwise invariant of `aeRed₅` for the forgery: every pair of the encryption log comes from
a session with tag `true` that accepted before the clock; and once Alice is done with tag `true`,
either the game's flag is set or such a session with her associated data accepted no later than
her. -/
def FInv {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (x : AState prm H) : Prop :=
  (∀ p ∈ x.2.1, ∃ ts ∈ x.1.1.tSessions, TagDone prm ts p.1 x.1.1.clock) ∧
  ∀ uk av enc, (x.1.1.challenge.state : AliceState t Msg Bool) = .done uk av enc true →
    x.2.2 = true ∨ ∃ tc, AKE.UAKE.acceptTime x.1.1.challenge.transcript = some tc ∧
      ∃ ts ∈ x.1.1.tSessions, TagDone prm ts (aliceAD av) (tc + 1)

theorem tagDone_mono {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg
    C)))}
    {ts : AKE.UAKE.TSession (uakeSim prm H)} {ad : t.Pub × t.Pub × t.PK} {b b' : ℕ}
    (h : TagDone prm ts ad b) (hb : b ≤ b') : TagDone prm ts ad b' :=
  ⟨h.1, h.2.1, by obtain ⟨ti, h1, h2⟩ := h.2.2; exact ⟨ti, h1, by omega⟩⟩

theorem mem_set_of_key {α : Type} {l : List α} {sid : ℕ} {ts a : α} (key : α → Prop)
    (h : ts ∈ l) (hk : key ts) (hsid : ∀ t', l[sid]? = some t' → ¬ key t') : ts ∈ l.set sid a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  by_cases hs : i = sid
  · subst hs; exact absurd hk (hsid _ (List.getElem?_eq_getElem hi))
  · rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by rw [List.getElem_set_ne (Ne.symm hs)]⟩

/-- **The pathwise invariant** of `aeRed₅` is kept by every step. -/
theorem finv_step (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk))
    (hx : FInv prm x) (z)
    (hz : z ∈ support (((compA o ae prm msg hasOPK kind k dk uk tk) q).run x)) :
    FInv prm z.2 := by
  refine comp_rel (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH o ae prm msg hasOPK kind dk uk tk) tk
    (FInv prm) (fun _ _ y => FInv prm y) (fun _ _ h => h) ?_ (fun _ _ _ _ h _ => h) ?_
    (fun _ _ _ _ _ h _ => h) ?_ ?_ q x hx z hz
  · intro e r L w hy z hz hd
    obtain ⟨f1, f2⟩ := hy
    obtain ⟨hl, hw, hcase⟩ := ae_alice_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    rcases hcase with ⟨h1, -⟩ | ⟨uk', av, enc, g', c, hst, h1, -, -⟩ |
      ⟨uk', av, enc, g', hst, h1, -, h3⟩
    · rw [h1]
      refine ⟨fun p hp => f1 p (by rw [← hl]; exact hp), fun uk av enc hd' => ?_⟩
      rcases f2 uk av enc hd' with h | h
      · exact Or.inl (hw h)
      · exact Or.inr h
    · rw [h1]
      refine ⟨fun p hp => ?_, fun uk av enc hd' => by simp [chalNext] at hd'⟩
      obtain ⟨ts, hts, htd⟩ := f1 p (by rw [← hl]; exact hp)
      exact ⟨ts, hts, tagDone_mono prm htd (by simp [chalNext, AKE.UAKE.recordOne]; omega)⟩
    · rw [h1]
      refine ⟨fun p hp => ?_, fun uk'' av' enc' hd' => ?_⟩
      · obtain ⟨ts, hts, htd⟩ := f1 p (by rw [← hl]; exact hp)
        exact ⟨ts, hts, tagDone_mono prm htd (by simp [chalNext, AKE.UAKE.recordOne])⟩
      · simp only [chalNext, AliceState.done.injEq] at hd'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
        obtain ⟨c, -, hc⟩ := h3 rfl
        rcases hc with hc | hc
        · exact Or.inl hc
        · obtain ⟨ts, hts, htd⟩ := f1 _ hc
          refine Or.inr ⟨e.clock, by simp [chalNext, AKE.UAKE.recordOne, AKE.UAKE.acceptTime],
            ts, hts, tagDone_mono prm htd (Nat.le_succ _)⟩
  · intro e r L sid ts w hy hts hk z hz
    obtain ⟨f1, f2⟩ := hy
    obtain ⟨h1, hres⟩ := ae_bob_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    have hkey : ∀ t', e.tSessions[sid]? = some t' → ¬ ∃ kk, t'.key = some kk := by
      intro t' h' ⟨kk, hkk⟩; rw [hts] at h'; cases h'; rw [hk] at hkk; cases hkk
    rcases hres with ⟨h2, h3⟩ | ⟨tk'', sess, hh, bv, gg, c, -, h2, h4, h5⟩
    · rw [h2, h3]; exact ⟨f1, f2⟩
    · rw [h2]
      have hlt : sid < e.tSessions.length := by
        rcases List.getElem?_eq_some_iff.1 hts with ⟨hl, -⟩; exact hl
      have hmem : ∀ ts' ∈ e.tSessions, (∃ kk, ts'.key = some kk) →
          ts' ∈ (tNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid ts w
            (.acceptAndSend (.done tk'' sess hh bv gg) (.confirmation c) true)).2.tSessions :=
        fun ts' h' hk' => mem_set_of_key (fun t' => ∃ kk, t'.key = some kk) h' hk' hkey
      have hclock : e.clock ≤ (tNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid ts w
          (.acceptAndSend (.done tk'' sess hh bv gg) (.confirmation c) true)).2.clock := by
        simp [tNext, AKE.UAKE.recordOne]; omega
      refine ⟨fun p hp => ?_, fun uk' av enc hd' => ?_⟩
      · cases gg
        · rw [h4 rfl] at hp
          obtain ⟨ts', hts', htd⟩ := f1 p hp
          exact ⟨ts', hmem ts' hts' (let ⟨kk, hkk⟩ := htd.2.1; ⟨some kk, hkk⟩), tagDone_mono prm
              htd hclock⟩
        · rw [h5 rfl] at hp
          rcases List.mem_append.1 hp with hp | hp
          · obtain ⟨ts', hts', htd⟩ := f1 p hp
            exact ⟨ts', hmem ts' hts' (let ⟨kk, hkk⟩ := htd.2.1; ⟨some kk, hkk⟩), tagDone_mono prm
                htd hclock⟩
          · simp only [List.mem_singleton] at hp
            subst hp
            refine ⟨_, List.mem_set hlt _, ⟨⟨tk'', sess, hh, bv, rfl, rfl⟩, ⟨bv.keys.root, rfl⟩,
              e.clock + 1, ?_, ?_⟩⟩
            · simp [AKE.UAKE.acceptTime, AKE.UAKE.recordOne]
            · simp [tNext, AKE.UAKE.recordOne]
      · have hw : z.2.2 = L.2 := by
          cases gg
          · rw [h4 rfl]
          · rw [h5 rfl]
        rw [hw]
        rcases f2 uk' av enc (by simpa [tNext] using hd') with h | ⟨tc, htc, ts', hts', htd⟩
        · exact Or.inl h
        · exact Or.inr ⟨tc, by simpa [tNext] using htc, ts',
            hmem ts' hts' (let ⟨kk, hkk⟩ := htd.2.1; ⟨some kk, hkk⟩), htd⟩
  · intro e r L hy z hz
    obtain ⟨f1, f2⟩ := hy
    obtain ⟨-, -, h3, -⟩ := ae_init_mem o ae prm msg hasOPK kind k dk uk tk r L z hz
    rw [h3]
    have hclock : e.clock ≤ (openNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e z.1.1).2.clock
        := by
      generalize z.1.1 = res
      cases res <;> simp [openNext, AKE.UAKE.recordOpt, AKE.UAKE.recordOne]
    refine ⟨fun p hp => ?_, fun uk' av enc hd' => ?_⟩
    · obtain ⟨ts', hts', htd⟩ := f1 p hp
      exact ⟨ts', by simp [openNext, hts'], tagDone_mono prm htd hclock⟩
    · rcases f2 uk' av enc hd' with h | ⟨tc, htc, ts', hts', htd⟩
      · exact Or.inl h
      · exact Or.inr ⟨tc, htc, ts', by simp [openNext, hts'], htd⟩
  · intro e r L sid hy
    obtain ⟨f1, f2⟩ := hy
    have hc : (revealNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid).2.challenge =
        e.challenge ∧ (revealNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid).2.clock =
        e.clock := by
      unfold revealNext; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    have hmem : ∀ ts' ∈ e.tSessions, ∃ ts'' ∈ (revealNext prm (aeH o ae prm msg hasOPK kind dk
        uk tk) e sid).2.tSessions, ts''.state = ts'.state ∧ ts''.key = ts'.key ∧
        ts''.transcript = ts'.transcript := by
      intro ts' hts'
      simp only [revealNext]
      rcases h : e.tSessions[sid]? with _ | ts
      · exact ⟨ts', hts', rfl, rfl, rfl⟩
      · rcases hk : ts.key with _ | kk
        · simp only [hk]; exact ⟨ts', hts', rfl, rfl, rfl⟩
        · simp only [hk]
          by_cases heq : ts' = ts
          · subst heq
            exact ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, rfl, hk.symm, rfl⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hts'
            refine ⟨_, ?_, rfl, rfl, rfl⟩
            by_cases hs : i = sid
            · subst hs; rw [List.getElem?_eq_getElem hi] at h; cases h; exact absurd rfl heq
            · rw [List.mem_iff_getElem]
              exact ⟨i, by simpa using hi, by rw [List.getElem_set_ne (Ne.symm hs)]⟩
    have htd : ∀ ts' ∈ e.tSessions, ∀ ad b, TagDone prm ts' ad b →
        ∃ ts'' ∈ (revealNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid).2.tSessions,
          TagDone prm ts'' ad b := by
      intro ts' hts' ad b h
      obtain ⟨ts'', h1, h2, h3, h4⟩ := hmem ts' hts'
      refine ⟨ts'', h1, ?_⟩
      unfold TagDone at h ⊢
      rw [h2, h3, h4]; exact h
    refine ⟨fun p hp => ?_, fun uk' av enc hd' => ?_⟩
    · obtain ⟨ts', hts', h⟩ := f1 p hp
      rw [hc.2]; exact htd ts' hts' _ _ h
    · rw [hc.1] at hd'
      rcases f2 uk' av enc hd' with h | ⟨tc, htc, ts', hts', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨tc, by rw [hc.1]; exact htc, htd ts' hts' _ _ h⟩

/-- The invariant of `aeRed₅` for its fallback path: every live session holds a drawn Kyber pair;
Alice with tag `false` accepted on a draw of a bundle off the challenge guard; and Alice's
long-term input is `uk₀`. -/
def AInv (uk₀ : AliceLT t Msg) (tk : BobLT t)
    {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (x : AState prm H) : Prop :=
  (∀ ts ∈ x.1.1.tSessions, ∀ pq, bobPair (ts.state : BobState t Unit Bool) = some pq →
    pq ∈ support o.pqKeys) ∧
  (∀ uk av enc, ((x.1.1.challenge.state : AliceState t Msg Bool) = .sent uk av enc false ∨
      (x.1.1.challenge.state : AliceState t Msg Bool) = .done uk av enc false) →
    ∃ B y, y ∈ support (o.aliceDraw B.kyber) ∧ aliceTry o prm uk B y.1 y.2 = .ok av ∧
      chalGuard o prm uk B tk.spk.1 = false ∧ uk = uk₀) ∧
  (∀ uk, (x.1.1.challenge.state : AliceState t Msg Bool) = .start uk → uk = uk₀)

theorem ainv_step (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) (x : AState prm (aeH o ae prm msg hasOPK kind dk uk tk))
    (hx : AInv o prm uk tk x) (z)
    (hz : z ∈ support (((compA o ae prm msg hasOPK kind k dk uk tk) q).run x)) :
    AInv o prm uk tk z.2 := by
  refine comp_rel (prm := prm) (AEAD.ctxtDecImpl ae k) (aeH o ae prm msg hasOPK kind dk uk tk) tk
    (AInv o prm uk tk) (fun _ _ y => AInv o prm uk tk y) (fun _ _ h => h) ?_
    (fun _ _ _ _ h _ => h) ?_ (fun _ _ _ _ _ h _ => h) ?_ ?_ q x hx z hz
  · intro e r L w hy z hz _
    obtain ⟨a1, a2, a3⟩ := hy
    obtain ⟨-, -, hcase⟩ := ae_alice_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    rcases hcase with ⟨h1, -⟩ | ⟨uk', av, enc, g', c, hst, h1, -, hfb⟩ |
      ⟨uk', av, enc, g', hst, h1, -, -⟩
    · rw [h1]; exact ⟨a1, a2, a3⟩
    · rw [h1]
      refine ⟨a1, fun uk'' av' enc' h => ?_, fun uk'' h => by simp [chalNext] at h⟩
      simp only [chalNext, reduceCtorEq, or_false, AliceState.sent.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨B, y, -, hy, hok, hG⟩ := hfb rfl
      exact ⟨B, y, hy, hok, hG, a3 _ hst⟩
    · rw [h1]
      refine ⟨a1, fun uk'' av' enc' h => ?_, fun uk'' h => by simp [chalNext] at h⟩
      simp only [chalNext, reduceCtorEq, false_or, AliceState.done.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact a2 _ _ _ (Or.inl hst)
  · intro e r L sid ts w hy hts hk z hz
    obtain ⟨a1, a2, a3⟩ := hy
    obtain ⟨-, hres⟩ := ae_bob_mem o ae prm msg hasOPK kind k dk uk tk _ w r L z hz
    have hc : ∀ res, (tNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid ts w
        res).2.challenge = e.challenge := by intro res; cases res <;> rfl
    refine ⟨?_, fun uk' av enc h => a2 uk' av enc (by
        dsimp only at h; generalize z.1.1 = res at h; cases res <;> exact h),
      fun uk' h => a3 uk' (by dsimp only at h; generalize z.1.1 = res at h; cases res <;> exact h)⟩
    rcases hres with ⟨h2, -⟩ | ⟨tk'', sess, hh, bv, gg, c, hst, h2, -, -⟩
    · rw [h2]; exact a1
    · rw [h2]
      intro ts' hts' pq hpq
      simp only [tNext] at hts'
      rcases List.mem_or_eq_of_mem_set hts' with h3 | h3
      · exact a1 ts' h3 pq hpq
      · subst h3
        exact a1 ts (List.mem_of_getElem? hts) pq (by
          simp only [bobPair] at hpq; rw [hst]; exact hpq)
  · intro e r L hy z hz
    obtain ⟨a1, a2, a3⟩ := hy
    obtain ⟨-, -, -, hst⟩ := ae_init_mem o ae prm msg hasOPK kind k dk uk tk r L z hz
    refine ⟨?_, a2, a3⟩
    intro ts hts pq hpq
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact a1 ts hts pq hpq
    · rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> erw [hst] at hpq
      · cases hpq
      · cases hpq
        rcases SigBad.openDraw_pair o hasOPK kind tk _ hsupp sess rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro e r L sid hy
    obtain ⟨a1, a2, a3⟩ := hy
    have hc : (revealNext prm (aeH o ae prm msg hasOPK kind dk uk tk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨?_, fun uk' av enc h => a2 uk' av enc (by simpa only [hc] using h),
      fun uk' h => a3 uk' (by simpa only [hc] using h)⟩
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact a1
    · rcases hk : ts.key with _ | kk <;> simp only [hk]
      · exact a1
      · intro ts' hts' pq hpq
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact a1 ts' h1 pq hpq
        · subst h1
          exact a1 ts (List.mem_of_getElem? hts) pq hpq

/-- **The fallback path is masked.** When Alice accepted off the challenge guard, `sigBad` holds
for `odhRed₅`'s view of the state. -/
theorem fallback_sigBad (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key) (d : t.Priv)
    (uk₀ : AliceLT t Msg) (huk : valid uk₀.ik) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    {H₂ : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t)))}
    (x : AState prm H) (hA : AInv o prm uk₀ tk x) (uk : AliceLT t Msg) (av : AView t)
    (enc : Ans t (t.Bytes × t.CT))
    (hst : (x.1.1.challenge.state : AliceState t Msg Bool) = .sent uk av enc false ∨
      (x.1.1.challenge.state : AliceState t Msg Bool) = .done uk av enc false) :
    sigBad kind (scrubSpk d tk) (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1) = true := by
  obtain ⟨B, y, hy, hok, hG, rfl⟩ := hA.2.1 uk av enc hst
  obtain ⟨-, -, -, hsg, hky, -, -⟩ := SigBad.aliceTry_ok_facts o prm uk B y.1 y.2 av hok
  have hview : aliceView ((envMap (H₂ := H₂) (aA k) (bA k d) x.1.1).challenge.state :
      AliceState t Msg Bool) = some av := by
    erw [envMap_challenge_state]
    rcases hst with hst | hst <;> rw [hst] <;> rfl
  have hk : sessionKybers (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1) = sessionKybers x.1.1 := by
    simp only [sessionKybers, envMap, List.filterMap_map]
    congr 1
    funext ts
    simp only [Function.comp_apply, tsMap]
    rcases (ts.state : BobState t Unit Bool) with _ | _ | ⟨_, _, _, _, g⟩ <;> try rfl
  simp only [sigBad, hview, hk, Bool.not_eq_true', Bool.and_eq_false_iff]
  by_cases hs : av.params.signed = tk.spk.1
  swap
  · left; simp only [scrubSpk]; exact decide_eq_false hs
  right
  have hel : aliceEligible o prm uk B = false := by
    simp only [chalGuard, Bool.and_eq_false_iff] at hG
    rcases hG with hG | hG
    · exact hG
    · rw [hsg] at hs; simp [hs] at hG
  have hpub : ∀ pq, pq ∈ support o.pqKeys → B.kyber = pq.1 → False := by
    intro pq hpq hB
    have := Eligible.aliceStep_ok_iff_eligible_aux o prm valid shape good cipher
      h.aliceDrawValid h.agreeGood h.agreeErrorPublic h.deriveReturns uk huk B pq
      (h.pqShape pq hpq) hB y hy
    rw [hok, hel] at this
    simp [Except.isOk, Except.toBool] at this
  rw [hky]
  cases kind
  · simp only [kyberPublished, decide_eq_false_iff_not]
    intro hmem
    obtain ⟨ts, hts, hts'⟩ := List.mem_filterMap.1 hmem
    rcases hb : bobPair (ts.state : BobState t Unit Bool) with _ | pq <;> rw [hb] at hts'
    · cases hts'
    · simp only [Option.map_some, Option.some.injEq] at hts'
      exact hpub pq (hA.1 ts hts pq hb) hts'.symm
  · simp only [kyberPublished, scrubSpk]
    rcases hlr' : tk.lr with _ | ⟨pq, σ⟩
    · rfl
    · simp only [Option.any_some, decide_eq_false_iff_not]
      exact fun hB => hpub pq (hlr pq σ hlr') hB.symm

open Classical in
/-- **Pathwise flag.** On a state of `aeRed₅` with the invariants, the score of `odhRed₅` without
the game's mark (a win without a partner and no `sigBad`) implies the INT-CTXT flag. -/
theorem forge_won (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (k : t.Key) (d : t.Priv)
    (uk₀ : AliceLT t Msg) (huk : valid uk₀.ik) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    {H : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (AESpec t Msg C)))}
    (H₂ : Hooks t Msg C Unit Bool (StateT (RedState t) (OracleComp (GODHSpec t))))
    (x : AState prm H) (hF : FInv prm x) (hA : AInv o prm uk₀ tk x)
    (hM : (simForge (tagPartnering prm H₂) (crOf (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1))
        (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1) &&
      !sigBad kind (scrubSpk d tk) (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1)) = true) :
    x.2.2 = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', simForge, crOf, decide_eq_false_iff_not]
    at hM
  obtain ⟨⟨hK, hnp⟩, hsb⟩ := hM
  have hK' : (keyOf x.1.1).isSome = true := by
    have : keyOf (envMap (H₂ := H₂) (aA k) (bA k d) x.1.1) = keyOf x.1.1 := by
      simp only [keyOf]
      erw [envMap_challenge_state]
      rcases (x.1.1.challenge.state : AliceState t Msg Bool) with _ | ⟨_, _, _, g⟩ |
        ⟨_, _, _, g⟩ <;> try rfl
      cases g <;> rfl
    rw [← this]; exact hK
  rcases hst : (x.1.1.challenge.state : AliceState t Msg Bool) with uk | ⟨uk, av, enc, g⟩ |
    ⟨uk, av, enc, g⟩
  · simp [keyOf, hst, aliceOut] at hK'
  · simp [keyOf, hst, aliceOut] at hK'
  cases g
  · rw [fallback_sigBad o prm kind valid shape good cipher h k d uk₀ huk tk hlr x hA
      uk av enc (Or.inr hst)] at hsb
    cases hsb
  rcases hF.2 uk av enc hst with hw | ⟨tc, htc, ts, hts, ⟨tk', s', h', bv, hsd, had⟩, ⟨kk, hkk⟩,
    ti, hti, hlt⟩
  · exact hw
  · exfalso
    apply of_decide_eq_false hnp
    refine ⟨tsMap (bA k d) ts, by simp only [envMap, List.mem_map]; exact ⟨ts, hts, rfl⟩,
      ⟨kk, hkk⟩, ?_, tc, ti, htc, hti, by omega⟩
    refine ⟨uk, ⟨(scrubBase uk.ik.2 av).params, keysK k av.keys, av.ct⟩, enc, scrubSpk d tk', s',
      h', scrubVS d ⟨bv.params, keysK k bv.keys⟩, true, ?_, ?_, ?_⟩
    · erw [envMap_challenge_state, hst]; rfl
    · simp only [tsMap]; rw [hsd]; rfl
    · exact had.symm

end FInv

end JA

section IdealStage

/-- The challenge stage of `odhRed₅` in the game whose challenge has the post-quantum ratchet key
`k`. -/
noncomputable abbrev stageOE (k : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  (simulateQ (compOE o ae prm msg hasOPK kind good k uk tk d) (A.challenge uk none)).run
    ((initE uk, RedState.init), (⟨[], none, false⟩ : GODHState t))

/-- The challenge stage of `aeRed₅` in the INT-CTXT game for the key `k`. -/
noncomputable abbrev stageA (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :=
  (simulateQ (compA o ae prm msg hasOPK kind k dk uk tk) (A.challenge uk none)).run
    ((initE uk, RedState.init), (([], false) : List ((t.Pub × t.Pub × t.PK) × C) × Bool))

/-- **The ideal forgery stage**, for fixed long-term inputs and keys: the score of `odhRed₅` without
the game's mark, in the game whose challenge has the post-quantum ratchet key `k`, has at most the
probability of the INT-CTXT flag of `aeRed₅` for the game key `k`. -/
theorem forge_ideal_stage (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (k dk : t.Key) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (huk : valid uk.ik)
    (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let w ← stageOE o ae prm msg hasOPK kind good k uk tk d A}[
        (simForge (tagPartnering prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)))
          (crOf w.2.1.1) w.2.1.1 && !sigBad kind (scrubSpk d tk) w.2.1.1) = true] ≤
      Pr{let w ← stageA o ae prm msg hasOPK kind k dk uk tk A}[w.2.2.2 = true] := by
  let x₀ : AState prm (aeH o ae prm msg hasOPK kind dk uk tk) × GODHState t :=
    (((initE uk, RedState.init), ([], false)), ⟨[], none, false⟩)
  have hJ : JAInv o ae prm msg hasOPK kind valid tk x₀ :=
    ⟨fun uk' h' => by simp only [x₀, initE] at h'; cases h'; exact ⟨huk, rfl, rfl⟩,
      fun ts hts => by simp [x₀, initE] at hts, rfl, fun km h' => by simp [x₀, RedState.init] at h'⟩
  have hO := Proj.proj_sim_dist _ _ (JAInv o ae prm msg hasOPK kind valid tk)
    (πA o ae prm msg hasOPK kind k d)
    (fun q y hy z hz => jainv_step o ae prm msg hasOPK kind valid h.ecValid k dk uk tk hlr q y hy z
      hz)
    (fun q y hy => ja_step o ae prm msg hasOPK kind valid good h.agreeGood hDG h.deriveReturns k dk
      uk tk d hik hspk q y hy) (A.challenge uk none) x₀ hJ
  have hF := ghost_forget (compA o ae prm msg hasOPK kind k dk uk tk)
    (upd o prm (H := aeH o ae prm msg hasOPK kind dk uk tk)) (A.challenge uk none) x₀
  have hπ : πA o ae prm msg hasOPK kind k d x₀ = ((initE uk, RedState.init), ⟨[], none, false⟩) :=
    rfl
  rw [hπ] at hO
  rw [← EvalDistEq.prEvent_eq hO, prEvent_map]
  have hF' : Prod.map id Prod.fst <$> (simulateQ (jaImpl o ae prm msg hasOPK kind k dk uk tk)
      (A.challenge uk none)).run x₀ = stageA o ae prm msg hasOPK kind k dk uk tk A := hF
  rw [← hF', prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hM => ?_
  have hz' : (z.1, z.2.1) ∈ support ((simulateQ (compA o ae prm msg hasOPK kind k dk uk tk)
      (A.challenge uk none)).run x₀.1) := by
    rw [← hF, support_map]; exact ⟨z, hz, rfl⟩
  have hFI := simulateQ_run_preserves_inv_of_query _ (FInv prm)
    (fun q y hy w hw => finv_step o ae prm msg hasOPK kind k dk uk tk q y hy w hw) _ x₀.1
    ⟨fun p hp => by simp [x₀] at hp, fun uk' av enc h' => by simp [x₀, initE] at h'⟩ _ hz'
  have hAI := simulateQ_run_preserves_inv_of_query _ (AInv o prm uk tk)
    (fun q y hy w hw => ainv_step o ae prm msg hasOPK kind k dk uk tk hlr q y hy w hw) _ x₀.1
    ⟨fun ts hts => by simp [x₀, initE] at hts, fun uk' av enc h' => by simp [x₀, initE] at h',
      fun uk' h' => by simp only [x₀, initE] at h'; cases h'; rfl⟩ _ hz'
  exact forge_won o prm kind valid shape good cipher h k d uk huk tk hlr
    (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)) _ hFI hAI hM

end IdealStage

section Unfold

/-- `odhRed₅` under a game: the setup draws, the challenge stage of the composed handler, and the
output with the final game state. -/
theorem odhRed₅_run (Jg : GameImpl t) (bpub : t.Pub) (g₀ : GODHState t)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (AEAD.withUnif Jg) ((odhRed₅ o ae prm msg hasOPK kind A).run bpub)).run g₀ = (do
      let dummy ← o.ecKeys
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC bpub)
      let lr ← lastResortDraw o kind ikB
      let w ← (simulateQ (compI (prm := prm) Jg (odhHooks o ae prm msg hasOPK kind
          (ukOf msg ikA ikB) ⟨ikB, (bpub, dummy.2), σ, lr⟩) ⟨ikB, (bpub, dummy.2), σ, lr⟩)
          (A.challenge (ukOf msg ikA ikB) none)).run ((initE (ukOf msg ikA ikB), RedState.init), g₀)
      pure (simForge (tagPartnering prm (odhHooks o ae prm msg hasOPK kind (ukOf msg ikA ikB)
          ⟨ikB, (bpub, dummy.2), σ, lr⟩)) (crOf w.2.1.1) w.2.1.1 &&
        !sigBad kind ⟨ikB, (bpub, dummy.2), σ, lr⟩ w.2.1.1, w.2.2)) := by
  unfold odhRed₅
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : GODHState t),
      (simulateQ (AEAD.withUnif Jg) (liftM x : OracleComp (GODHSpec t) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dummy => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun σ => bind_congr fun lr => ?_
  rw [SigBad.simChallenge_joint (H := odhHooks o ae prm msg hasOPK kind ⟨ikA, ikB.1, msg⟩
    ⟨ikB, (bpub, dummy.2), σ, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, (bpub, dummy.2), σ, lr⟩)
    (hsetup := rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]
  rfl

/-- `aeRed₅` under the INT-CTXT game for the key `k`. -/
theorem aeRed₅_run (k : t.Key) (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    (simulateQ (ctxJ ae k) (aeRed₅ o ae prm msg hasOPK kind .dh A).run).run ([], false) = (do
      let dk ← ($ᵗ t.Key : ProbComp t.Key)
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let w ← stageA o ae prm msg hasOPK kind k dk (ukOf msg ikA ikB) ⟨ikB, spk, σ, lr⟩ A
      pure ((), w.2.2)) := by
  unfold aeRed₅
  simp only [simulateQ_bind, StateT.run_bind]
  have hl : ∀ {α : Type} (x : ProbComp α) (g : List ((t.Pub × t.Pub × t.PK) × C) × Bool),
      (simulateQ (ctxJ ae k) (liftM x : OracleComp (AESpec t Msg C) α)).run g =
        (fun a => (a, g)) <$> x := fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left]
  refine bind_congr fun dk => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun spk => bind_congr fun σ => bind_congr fun lr => ?_
  rw [SigBad.simChallenge_joint (H := aeHooks o ae prm msg hasOPK kind .dh false dk ⟨ikA, ikB.1,
      msg⟩
    ⟨ikB, spk, σ, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, spk, σ, lr⟩) (hsetup := rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure]
  rfl

end Unfold

section IdealBound

theorem prEvent_congr_dist {mx my : ProbComp Prop} (h : mx =ᵈ my) : prEvent mx = prEvent my := by
  simpa using EvalDistEq.prEvent_eq h id

/-- **Forgery, ideal world.** The probability that `odhRed₅` wins the ideal `GenODH` game is at
most the probability that `aeRed₅` wins the INT-CTXT game. -/
theorem forgeGood_ideal_le (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← GenODHExp o good (odhRed₅ o ae prm msg hasOPK kind A) false}[b = true] ≤
      Pr{let b ← AEAD.INT_CTXT_D_Game ae (aeRed₅ o ae prm msg hasOPK kind .dh A)}[b = true] := by
  unfold GenODHExp AEAD.INT_CTXT_D_Game
  simp only [map_bind, map_pure]
  -- drop the game's mark
  refine (prEvent_bind_mono_of_support _ _ (fun b => (simulateQ (AEAD.withUnif
    (godhImpl o good b false)) ((odhRed₅ o ae prm msg hasOPK kind A).run b.1)).run
      ⟨[], none, false⟩ >>= fun x => pure (x.1 = true)) fun b _ =>
    prEvent_bind_mono_of_support _ _ _ fun x _ => prEvent_pure_mono fun hx => by
      simp only [Bool.and_eq_true] at hx; exact hx.1) |>.trans ?_
  -- defer the post-quantum ratchet key of the challenge
  have hdef : ∀ b : EC t, prEvent ((simulateQ (AEAD.withUnif (godhImpl o good b false))
      ((odhRed₅ o ae prm msg hasOPK kind A).run b.1)).run ⟨[], none, false⟩ >>= fun x =>
        pure (x.1 = true)) = prEvent (($ᵗ t.Key : ProbComp t.Key) >>= fun p =>
      (simulateQ (AEAD.withUnif (godhWith o good b (kf p)))
        ((odhRed₅ o ae prm msg hasOPK kind A).run b.1)).run ⟨[], none, false⟩ >>= fun x =>
          pure (x.1 = true)) := by
    intro b
    rw [godhImpl_false]
    refine prEvent_congr_dist ?_
    refine EvalDistEq.trans (EvalDistEq.bind (godh_congr o good b _ _ keysDist_eq _ _)
      fun _ => EvalDistEq.rfl) ?_
    refine EvalDistEq.trans (EvalDistEq.bind (godh_defer o good b _ kf _ _)
      fun _ => EvalDistEq.rfl) ?_
    rw [bind_assoc]
  rw [Experiments.pe_congr _ _ _ hdef]
  simp only [odhRed₅_run, aeRed₅_run, bind_assoc, pure_bind]
  -- compare each setup, with the placeholder key of `aeRed₅` drawn last
  refine (prEvent_bind_mono_of_support _ _ (fun b => ($ᵗ t.Key : ProbComp t.Key) >>= fun p =>
      o.ecKeys >>= fun _ => o.ecKeys >>= fun ikA => o.ecKeys >>= fun ikB =>
      o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
      ($ᵗ t.Key : ProbComp t.Key) >>= fun dk =>
      stageA o ae prm msg hasOPK kind p dk (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ A >>= fun w =>
      pure (w.2.2.2 = true)) fun b hb =>
    prEvent_bind_mono_of_support _ _ _ fun p _ =>
    prEvent_bind_mono_of_support _ _ _ fun dummy _ =>
    prEvent_bind_mono_of_support _ _ _ fun ikA hA =>
    prEvent_bind_mono_of_support _ _ _ fun ikB hB =>
    prEvent_bind_mono_of_support _ _ _ fun σ _ =>
    prEvent_bind_mono_of_support _ _ _ fun lr hlr => ?_) |>.trans ?_
  · have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
    rw [← Experiments.pe_const ($ᵗ t.Key : ProbComp t.Key)]
    refine prEvent_bind_mono_of_support _ _ _ fun dk _ => ?_
    have := forge_ideal_stage o ae prm msg hasOPK kind valid shape good cipher h hDG p dk
      (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 (h.ecValid _ hA) (h.ecValid _ hB)
      (h.ecValid _ hb) (fun pq σ' hl => hlr' pq σ' hl) A
    simp only [bind_pure_comp]
    exact this
  apply le_of_eq
  let T : EC t → EC t → EC t → Ans t t.Sig → Option (PQ t × Ans t t.Sig) → t.Key → t.Key →
      ProbComp Prop := fun ikA ikB b σ lr p dk =>
    stageA o ae prm msg hasOPK kind p dk (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ A >>= fun w =>
      pure (w.2.2.2 = true)
  let U : ProbComp (EC t) := o.ecKeys
  let K : ProbComp t.Key := $ᵗ t.Key
  change prEvent (U >>= fun b => K >>= fun p => U >>= fun _ => U >>= fun ikA => U >>= fun ikB =>
      o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
      K >>= fun dk => T ikA ikB b σ lr p dk) =
    prEvent (K >>= fun p => K >>= fun dk => U >>= fun ikA => U >>= fun ikB => U >>= fun b =>
      o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
      T ikA ikB b σ lr p dk)
  open Experiments in
  calc prEvent (U >>= fun b => K >>= fun p => U >>= fun _ => U >>= fun ikA => U >>= fun ikB =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        K >>= fun dk => T ikA ikB b σ lr p dk)
      = prEvent (U >>= fun b => K >>= fun p => U >>= fun ikA => U >>= fun ikB =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        K >>= fun dk => T ikA ikB b σ lr p dk) :=
        pe_congr _ _ _ fun b => pe_congr _ _ _ fun p => pe_const _ _
    _ = prEvent (U >>= fun b => K >>= fun p => K >>= fun dk => U >>= fun ikA => U >>= fun ikB =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        T ikA ikB b σ lr p dk) := by
        refine pe_congr _ _ _ fun b => pe_congr _ _ _ fun p => ?_
        rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => pe_congr _ _ _ fun σ =>
          prEvent_bind_bind_swap _ _ _]
        rw [pe_congr _ _ _ fun ikA => pe_congr _ _ _ fun ikB => prEvent_bind_bind_swap _ _ _]
        rw [pe_congr _ _ _ fun ikA => prEvent_bind_bind_swap _ _ _]
        rw [prEvent_bind_bind_swap]
    _ = prEvent (K >>= fun p => K >>= fun dk => U >>= fun b => U >>= fun ikA => U >>= fun ikB =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        T ikA ikB b σ lr p dk) := by
        rw [prEvent_bind_bind_swap]
        refine pe_congr _ _ _ fun p => ?_
        rw [prEvent_bind_bind_swap]
    _ = prEvent (K >>= fun p => K >>= fun dk => U >>= fun ikA => U >>= fun ikB => U >>= fun b =>
        o.sign ikB.2 (o.encodeEC b.1) >>= fun σ => lastResortDraw o kind ikB >>= fun lr =>
        T ikA ikB b σ lr p dk) := by
        refine pe_congr _ _ _ fun p => pe_congr _ _ _ fun dk => ?_
        rw [prEvent_bind_bind_swap]
        refine pe_congr _ _ _ fun ikA => ?_
        rw [prEvent_bind_bind_swap]

/-- **The forgery bound of the Diffie-Hellman notion** (the statement of `forgeGood_le_dh`). -/
theorem forgeGood_le_dh_aux (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop)
    (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDecGood : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    forgeGoodProb o ae prm msg hasOPK kind .dh A ≤
      genODHAdvantage o good (odhRed₅ o ae prm msg hasOPK kind A) +
        AEAD.INT_CTXT_D_Advantage ae (aeRed₅ o ae prm msg hasOPK kind .dh A) := by
  have h1 := Coupling.forgeGood_le_real o ae prm msg hasOPK kind good valid shape cipher h
    hDecGood A
  have h2 := forgeGood_ideal_le o ae prm msg hasOPK kind valid shape good cipher h hDecGood A
  unfold forgeGoodProb genODHAdvantage AEAD.INT_CTXT_D_Advantage
  have f1 := ENNReal.toReal_mono (prEvent_ne_top _) h1
  have f2 := ENNReal.toReal_mono (prEvent_ne_top _) h2
  have key : ∀ a r i w : ℝ, a ≤ r → i ≤ w → a ≤ |r - i| + w := fun a r i w h₁ h₂ => by
    have := le_abs_self (r - i); linarith
  exact key _ _ _ _ f1 f2

end IdealBound

end AE

end

end DH.Forge

end Protocols.Models.PQXDHGen.UAKE

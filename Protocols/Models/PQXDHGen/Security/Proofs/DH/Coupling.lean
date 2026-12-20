/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.DecapsErr

/-!
# The joint real world of the Diffie-Hellman reductions

`forgeGood_le_real` bounds the forgery probability of the Diffie-Hellman notion by the probability
that `odhRed₅` wins the real `GenODH` game.

Both stages of a run are `run2`: the challenge bit, the challenge stage, the replacement key drawn
exactly when Alice has a key, and the key-distinguishing stage. `run2_dist` carries a step-wise
distributional projection to both stages, and `simRun_comp` writes `simRun` of a reduction under a
game as `run2` of the composed handler `compI`.

The joint world runs the logged scheme with `jrHooks`: its tags also record whether a step of Bob
would be refused by the game and whether Alice took the challenge path, and its state carries the
game state of `GenODH` as a ghost. Mapped by `toLogged`, every step is the logged step
(`jr_logged_step`); mapped by `toOdh`, every step from a state with `JInv` has the distribution of
the step of `odhRed` in the real game (`jr_odh_step`). On a state with the pathwise invariant
`PInv`, the logged forgery event implies the score of `odhRed₅` (`forge_event`).
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace DH.Coupling

noncomputable section

open EnvMap OpSteps Flatten

section Stages

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {S S₁ S₂ St K : Type} [SampleableType K]

/-- A run of the two stages from a state: the challenge bit, the adversary's state and the state
after the challenge stage, the guess and the state after the key-distinguishing stage. -/
structure Run2 (S St : Type) where
  /-- The challenge bit. -/
  b : Bool
  /-- The adversary's state after the challenge stage. -/
  st : St
  /-- The state after the challenge stage. -/
  sCh : S
  /-- The guess. -/
  guess : Bool
  /-- The state after the key-distinguishing stage. -/
  sPo : S

/-- Map both states of a run. -/
def Run2.map {S₁ S₂ St : Type} (π : S₁ → S₂) (r : Run2 S₁ St) : Run2 S₂ St :=
  ⟨r.b, r.st, π r.sCh, r.guess, π r.sPo⟩

/-- The two stages from the state `s₀`: the bit, the challenge stage, the replacement key drawn
exactly when Alice has a key, and the key-distinguishing stage from `done` of the state after the
challenge stage. -/
noncomputable def run2 (impl : QueryImpl spec (StateT S ProbComp)) (s₀ : S) (done : S → S)
    (key : S → Option K) (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) :
    ProbComp (Run2 S St) := do
  let b ← $ᵗ Bool
  let z ← (simulateQ impl ch).run s₀
  let K1 ← drawK1 (key z.2)
  let w ← (simulateQ impl (po z.1 (if b then K1 else key z.2))).run (done z.2)
  pure ⟨b, z.1, z.2, w.1, w.2⟩

/-- **Two stages under a projection.** If every step of `impl₁` from a state with `inv`, mapped
by `π`, has the distribution of the step of `impl₂` from the image, `inv` is kept, and `π`
commutes with `done` and with Alice's key, then the run of `impl₁`, mapped by `π`, has the
distribution of the run of `impl₂` from the image. -/
theorem run2_dist (impl₁ : QueryImpl spec (StateT S₁ ProbComp))
    (impl₂ : QueryImpl spec (StateT S₂ ProbComp)) (inv : S₁ → Prop) (π : S₁ → S₂)
    (hinv : ∀ q s, inv s → ∀ z ∈ support ((impl₁ q).run s), inv z.2)
    (hstep : ∀ q s, inv s → Prod.map id π <$> (impl₁ q).run s =ᵈ (impl₂ q).run (π s))
    (done₁ : S₁ → S₁) (done₂ : S₂ → S₂) (key₁ : S₁ → Option K) (key₂ : S₂ → Option K)
    (hdone : ∀ s, inv s → inv (done₁ s) ∧ π (done₁ s) = done₂ (π s))
    (hkey : ∀ s, key₂ (π s) = key₁ s)
    (ch : OracleComp spec St) (po : St → Option K → OracleComp spec Bool) (s₀ : S₁)
    (h₀ : inv s₀) :
    Run2.map π <$> run2 impl₁ s₀ done₁ key₁ ch po =ᵈ run2 impl₂ (π s₀) done₂ key₂ ch po := by
  have hsim := fun {α : Type} (oa : OracleComp spec α) (s : S₁) (hs : inv s) =>
    Proj.proj_sim_dist impl₁ impl₂ inv π hinv hstep oa s hs
  unfold run2
  simp only [map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun b => ?_
  have hc := hsim ch s₀ h₀
  refine EvalDistEq.trans ?_ (EvalDistEq.bind hc (g := fun z => drawK1 (key₂ z.2) >>= fun K1 =>
    (simulateQ impl₂ (po z.1 (if b then K1 else key₂ z.2))).run (done₂ z.2) >>= fun w =>
      pure (⟨b, z.1, z.2, w.1, w.2⟩ : Run2 S₂ St)) fun _ => EvalDistEq.rfl)
  rw [bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hz' : inv z.2 := simulateQ_run_preserves_inv_of_query impl₁ inv hinv ch s₀ h₀ z hz
  simp only [Prod.map_fst, Prod.map_snd, id_eq, hkey]
  refine EvalDistEq.bind_right _ fun K1 => ?_
  obtain ⟨hd₁, hd₂⟩ := hdone z.2 hz'
  have hp := hsim (po z.1 (if b then K1 else key₁ z.2)) (done₁ z.2) hd₁
  rw [hd₂] at hp
  refine EvalDistEq.trans ?_ (EvalDistEq.bind hp (g := fun w =>
    pure (⟨b, z.1, π z.2, w.1, w.2⟩ : Run2 S₂ St)) fun _ => EvalDistEq.rfl)
  rw [bind_map_left]
  exact EvalDistEq.rfl

/-- `runNF` from fixed long-term inputs is `run2` on the pair of the environment and the state. -/
theorem runNF_eq_run2 {E σ UK TK : Type} (setupR : ProbComp ((UK × TK) × σ))
    (impl : TK → QueryImpl spec (StateT (E × σ) ProbComp)) (initE : UK → E) (doneE : E → E)
    (keyOf : E → Option K) (ch : UK → OracleComp spec St)
    (po : St → Option K → OracleComp spec Bool) :
    runNF setupR impl initE doneE keyOf ch po = setupR >>= fun p =>
      (fun r : Run2 (E × σ) St => (⟨r.sCh.1, p.1.2, r.sPo.1, r.b, r.guess, r.sCh.2, r.sPo.2⟩ :
        NFRun E TK σ)) <$>
        run2 (impl p.1.2) (initE p.1.1, p.2) (fun x => (doneE x.1, x.2)) (fun x => keyOf x.1)
          (ch p.1.1) po := by
  simp only [runNF, run2, map_bind, map_pure]

end Stages

section Reduction

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {ιS : Type}
  {S : OracleSpec.{0, 0} ιS} {R G η τ : Type}

/-- The lift of the reduction bodies into `StateT R (OracleComp (unifSpec + S))`. -/
noncomputable abbrev liftS : ProbCompLift (StateT R (OracleComp (unifSpec + S))) :=
  letI : MonadLiftT ProbComp (StateT R (OracleComp (unifSpec + S))) :=
    instMonadLiftTOfMonadLift ProbComp (OracleComp (unifSpec + S)) _
  ProbCompLift.ofMonadLift (StateT R (OracleComp (unifSpec + S)))

/-- The handler of a reduction with hooks `H`, with the game's oracles interpreted by `Jg` and its
uniform oracle forwarded: the state is the environment, the reduction state and the game
state. -/
noncomputable abbrev compI (Jg : QueryImpl S (StateT G ProbComp))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (unifSpec + S)))) (tk : BobLT t) :=
  ((AEAD.withUnif Jg).mapStateTBase
    (AKE.UAKE.oracleImpl liftS (uakeSim prm H) tk).flattenStateT).flattenStateT

theorem liftS_run (Jg : QueryImpl S (StateT G ProbComp)) {α : Type} (x : ProbComp α) (r : R)
    (g : G) :
    (simulateQ (AEAD.withUnif Jg) (((liftS (R := R) (S := S)).liftProbComp.toFun α x).run r)).run
      g = (fun a => ((a, r), g)) <$> x := by
  have h : (liftS (R := R) (S := S)).liftProbComp.toFun α x =
      (liftM x : StateT R (OracleComp (unifSpec + S)) α) := (Lift.liftM_eq_letI_route x).symm
  rw [h, Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp, Functor.map_map]

/-- **`simRun` of a reduction under a game.** For hooks over `StateT R (OracleComp (unifSpec + S))`
whose setup returns fixed long-term inputs, the run of `simRun` under the game's handler is the
image of `run2` for the composed handler `compI`. -/
theorem simRun_comp [SampleableType t.Key] (Jg : QueryImpl S (StateT G ProbComp))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (unifSpec + S)))) (uk : AliceLT t Msg)
    (tk : BobLT t) (hsetup : H.setup = pure (uk, tk)) (A : AKE.UAKE.Adversary (uakeSim prm H))
    (r₀ : R) (g₀ : G) :
    (simulateQ (AEAD.withUnif Jg) ((simRun liftS A).run r₀)).run g₀ =
      (fun w : Run2 ((AKE.UAKE.Env (uakeSim prm H) × R) × G) A.State =>
        (((⟨crOf w.sCh.1.1, w.sCh.1.1, tk, w.sPo.1.1, w.b, w.guess⟩ : SimRun (uakeSim prm H)),
          w.sPo.1.2), w.sPo.2)) <$>
        run2 (compI Jg H tk) ((initE uk, r₀), g₀) (fun x => ((doneE x.1.1, x.1.2), x.2))
          (fun x => keyOf x.1.1) (A.challenge uk none) A.post := by
  have hs : (uakeSim prm H).setup = pure (uk, tk) := hsetup
  simp only [simRun, AKE.UAKE.challengeSession, hs, uakeSim_U_init, uakeSim_U_output,
    StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, liftS_run,
    bind_map_left, run2, map_bind]
  refine bind_congr fun b => ?_
  rw [SigBad.run_run_flat_gen]
  simp only [simulateQ_map, StateT.run_map, simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    bind_map_left, Functor.map_map]
  refine bind_congr fun z => ?_
  by_cases hk : (aliceOut (z.2.1.1.challenge.state : AliceState t Msg τ)).join.isNone = true
  · simp only [drawK1, hk, ↓reduceIte, keyOf, StateT.run_bind, simulateQ_bind, pure_bind,
      SigBad.run_run_flat_gen, simulateQ_map, StateT.run_map,
      simulateQ_mapStateTBase_run_eq_map_flattenStateT, bind_map_left, map_bind, map_pure,
      simulateQ_pure, StateT.run_pure]
    rfl
  · simp only [drawK1, hk, Bool.false_eq_true, ↓reduceIte, keyOf, StateT.run_bind,
      simulateQ_bind, liftS_run, bind_map_left, SigBad.run_run_flat_gen, simulateQ_map,
      StateT.run_map, simulateQ_mapStateTBase_run_eq_map_flattenStateT, map_bind, map_pure,
      simulateQ_pure, StateT.run_pure]
    rfl

end Reduction

section FlatMap

variable {t : Types} {Msg C : Type} [DecidableEq Msg] {prm : UParams t}
  {σ₁ σ₂ η₁ τ₁ η₂ τ₂ : Type}
  {H₁ : Hooks t Msg C η₁ τ₁ (StateT σ₁ ProbComp)} {H₂ : Hooks t Msg C η₂ τ₂ (StateT σ₂ ProbComp)}
  (fA : AliceState t Msg τ₁ → AliceState t Msg τ₂) (fB : BobState t η₁ τ₁ → BobState t η₂ τ₂)
  (ρ : σ₁ → σ₂)

theorem map_flat_bind_pure_st {α α' R E₁ E₂ : Type} (x : StateT σ₁ ProbComp α)
    (g : α → R × E₁) (h : E₁ → E₂) (g₂ : α' → R × E₂) (m : α → α')
    (hg : ∀ a, Prod.map id h (g a) = g₂ (m a)) (y : StateT σ₂ ProbComp α') (s : σ₁)
    (hy : (fun z => (m z.1, ρ z.2)) <$> x.run s = y.run (ρ s)) :
    Prod.map id (fun z => (h z.1, ρ z.2)) <$> ((fun z => (z.1.1, (z.1.2, z.2))) <$>
      (x >>= fun a => pure (g a)).run s) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (y >>= fun a => pure (g₂ a)).run (ρ s) := by
  simp only [StateT.run_bind, ← hy, Functor.map_map, map_bind, bind_map_left]
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  congr 1
  funext z
  change (Pure.pure (g z.1, z.2) >>= fun x =>
      Pure.pure (Prod.map id (fun z => (h z.1, ρ z.2)) (x.1.1, x.1.2, x.2))) =
    (Pure.pure (g₂ (m z.1), ρ z.2) >>= fun x => Pure.pure (x.1.1, x.1.2, x.2) : ProbComp _)
  rw [pure_bind, pure_bind, ← hg z.1]
  rfl

/-- **Projection step with a map of the inner state.** As `Proj.flat_flat_step`, with the inner
states related by `ρ`. -/
theorem flat_map_step (tk : BobLT t) (e : AKE.UAKE.Env (uakeSim prm H₁)) (s : σ₁)
    (hU : ∀ w, e.challengeDone = false →
      (fun z => (mapR fA z.1, ρ z.2)) <$> ((initiator prm H₁).step e.challenge.state w).run s =
        ((initiator prm H₂).step (fA e.challenge.state) w).run (ρ s))
    (hT : ∀ (sid : ℕ) (ts : AKE.UAKE.TSession (uakeSim prm H₁)) (w : UMsg t C),
      e.tSessions[sid]? = some ts → ts.key = none →
      (fun z => (mapR fB z.1, ρ z.2)) <$> ((recipient prm H₁).step ts.state w).run s =
        ((recipient prm H₂).step (fB ts.state) w).run (ρ s))
    (hI : (fun z => (mapI fB z.1, ρ z.2)) <$> ((recipient prm H₁).init tk).run s =
      ((recipient prm H₂).init tk).run (ρ s))
    (hout : ∀ st, bobOut (fB st) = bobOut st) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C)) :
    Prod.map id (fun z => (envMap fA fB z.1, ρ z.2)) <$>
        ((flatImpl (prm := prm) H₁ tk) q).run (e, s) =
      ((flatImpl (prm := prm) H₂ tk) q).run (envMap fA fB e, ρ s) := by
  rcases q with u | op
  · rw [flatImpl_inl_run, flatImpl_inl_run]
    simp
  rw [flatImpl_inr_run, flatImpl_inr_run]
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [opImpl_openT_run, opImpl_openT_run]
    exact map_flat_bind_pure_st ρ _ _ _ _ _ (openNext_envMap fA fB e) _ s hI
  · rw [opImpl_stepT_run, opImpl_stepT_run, envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp; rfl
    · rcases hk : ts.key with _ | k
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = none := hk
        simp only [Option.map_some, hk', hk]
        exact map_flat_bind_pure_st ρ _ _ _ _ _ (tNext_envMap fA fB hout e sid ts w) _ s
          (hT sid ts w h hk)
      · have hk' : (tsMap (H₂ := H₂) fB ts).key = some k := hk
        simp only [Option.map_some, hk', hk]
        simp; rfl
  · rw [opImpl_revealT_run, opImpl_revealT_run, ← revealNext_envMap fA fB]
    simp; rfl
  · rw [opImpl_stepChallenge_run, opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact map_flat_bind_pure_st ρ _ _ _ _ _ (chalNext_envMap fA fB e w) _ s (hU w hd)
    · simp; rfl

end FlatMap

section OdhBob

variable {t : Types}

/-- Bob's parameters with the private half of his signed prekey replaced by `d`. -/
def scrubPS (d : t.Priv) (p : BParams t) : BParams t := { p with signed := (p.signed.1, d) }

/-- Bob's view with the private half of his signed prekey replaced by `d`. -/
def scrubVS (d : t.Priv) (bv : BView t) : BView t := ⟨scrubPS d bv.params, bv.keys⟩

theorem bobPrefix_scrubSpk (o : Ops t) (prm : UParams t) (tk : BobLT t) (d : t.Priv)
    (s : BobSession t) (w : Wire t) :
    bobPrefix o prm (scrubSpk d tk) s w = Option.map (scrubPS d) <$> bobPrefix o prm tk s w := by
  unfold bobPrefix
  simp only [storesOf, scrubSpk]
  rcases (o.reuse w o.fresh).1 with e | _ | _
  · rfl
  · cases o.preKyber w.version
    · change _ = Option.map (scrubPS d) <$> (pure false >>= _)
      change (pure false >>= _) = _
      simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_some]
      by_cases hi : w.signedId = prm.idEC tk.spk.1
      · simp only [hi, ↓reduceIte]
        rfl
      · simp only [hi, ↓reduceIte]
        rfl
    · rfl
  · rfl

theorem bobPrefix_facts (o : Ops t) (prm : UParams t) (tk : BobLT t) (s : BobSession t)
    (w : Wire t) (p : BParams t) (h : bobPrefix o prm tk s w = .ok (some p)) :
    p.identity = tk.ik ∧ p.signed = tk.spk ∧ p.kyber = s.pq ∧
      ∀ k, p.one = some k → s.opk = some k := by
  unfold bobPrefix at h
  rcases hr : (o.reuse w o.fresh).1 with e | _ | _ <;> simp only [hr] at h
  · cases h
  · rcases hv : o.preKyber w.version
    · rcases hs : (storesOf o prm tk s).signed w.signedId with e | sp
      · simp [hv, hs] at h
      have hsp : sp = tk.spk := by
        simp only [storesOf] at hs
        split at hs
        · cases hs; rfl
        · cases hs
      rcases hk : orError o.missingKyberId (w.payload.map Prod.fst) with e | kid
      · simp [hv, hs, hk] at h
      rcases hkp : (storesOf o prm tk s).kyber kid with e | kp
      · simp [hv, hs, hk, hkp] at h
      have hkp' : kp = s.pq := by
        simp only [storesOf] at hkp
        split at hkp
        · cases hkp; rfl
        · cases hkp
      simp only [hv, hs, hk, hkp, Bool.false_eq_true, ↓reduceIte, Except.bind_ok] at h
      rcases hc : orError o.missingCiphertext (w.payload.map Prod.snd) with e | ct <;>
        simp [hc] at h
      rcases ho : Option.mapM (storesOf o prm tk s).one w.oneId with e | op <;> simp [ho] at h
      rcases hi : (storesOf o prm tk s).identity with e | ik <;> simp [hi] at h
      rcases ha : o.account ik.1 prm.b w.identity prm.a with e | self <;> simp [ha] at h
      subst h
      have hik : ik = tk.ik := by simp only [storesOf] at hi; cases hi; rfl
      refine ⟨hik, hsp, hkp', fun k hk' => ?_⟩
      simp only at hk'
      subst hk'
      rcases hw : w.oneId with _ | i
      · simp [hw] at ho
      · simp only [hw, Option.mapM_some] at ho
        rcases h1 : (storesOf o prm tk s).one i with e | k' <;> simp [h1] at ho
        · subst ho
          simp only [storesOf] at h1
          rcases hso : s.opk with _ | k'' <;> simp only [hso] at h1
          · cases h1
          · split at h1
            · cases h1; rfl
            · cases h1
    · simp [hv] at h; cases h
  · cases h

end OdhBob

section AliceTry

variable {t : Types} {Msg : Type} [DecidableEq t.Pub]

/-- Alice's parameters on the bundle `B` with the base key pair `k` and the account answer
`self`. -/
def pOf (uk : AliceLT t Msg) (B : Bundle t) (k : EC t) (self : Bool) : AParams t :=
  ⟨uk.ik, k, B.identity, B.signed, B.one, B.signed, B.kyber, self⟩

/-- Alice's step on a base key pair `k`, as an option: the public checks, the account answer and
her core. -/
theorem aliceTry_toOption (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (k : EC t) (enc : Ans t (t.Bytes × t.CT)) :
    (aliceTry o prm uk B (.ok k) enc).toOption =
      if (decide (B.identity = uk.pin) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
          o.verify B.identity (o.encodePQ B.kyber) B.kyberSig) = true then
        (o.account uk.ik.1 prm.a B.identity prm.b).toOption.bind fun self =>
          (aliceCore o (pOf uk B k self) enc).1.toOption.map fun r => ⟨pOf uk B k self, r.1, r.2.1⟩
      else none := by
  unfold aliceTry trustOf
  rcases B with ⟨ident, signed, signedId, signedSig, kyber, kyberId, kyberSig, one, oneId⟩
  by_cases hpin : ident = uk.pin
  swap
  · simp [aliceStep, liftExcept, hpin, Except.toOption]; rfl
  subst hpin
  by_cases h₁ : o.verify uk.pin (o.encodeEC signed) signedSig = true
  swap
  · simp [aliceStep, liftExcept, h₁, Except.toOption]; rfl
  by_cases h₂ : o.verify uk.pin (o.encodePQ kyber) kyberSig = true
  swap
  · simp [aliceStep, liftExcept, h₁, h₂, Except.toOption]; rfl
  cases hacc : o.account uk.ik.1 prm.a uk.pin prm.b with
  | error e => simp [aliceStep, liftExcept, h₁, h₂, hacc, Except.toOption]; rfl
  | ok self =>
    obtain ⟨⟨_ | ⟨kk, c, km⟩, ex⟩, hc⟩ :
        ∃ r, aliceCore o ⟨uk.ik, k, uk.pin, signed, one, signed, kyber, self⟩ enc = r := ⟨_, rfl⟩
    · simp [aliceStep, liftExcept, h₁, h₂, hacc, pOf, hc, Except.toOption]; rfl
    · simp [aliceStep, liftExcept, h₁, h₂, hacc, pOf, hc, Except.toOption]; rfl

/-- Alice's core on an encapsulation `(ss, ct)`: the agreements and the derivation. -/
theorem aliceCore_ok (o : Ops t) (p : AParams t) (ss : t.Bytes) (ct : t.CT) :
    (aliceCore o p (.ok (ss, ct))).1.toOption =
      ((o.agree p.identity.2 p.signed).toOption.bind fun d₁ =>
        (o.agree p.base.2 p.remote).toOption.bind fun d₂ =>
        (o.agree p.base.2 p.signed).toOption.bind fun d₃ =>
        (p.one.mapM fun k => o.agree p.base.2 k).toOption.bind fun d₄ =>
        (o.derive d₁ d₂ d₃ d₄ ss).toOption.map fun keys => (keys, ct, (d₁, d₂, d₃, d₄, ss))) := by
  unfold aliceCore
  rcases h1 : o.agree p.identity.2 p.signed with e | d₁
  · simp [h1, liftExcept, Except.toOption]; rfl
  rcases h2 : o.agree p.base.2 p.remote with e | d₂
  · simp [h1, h2, liftExcept, Except.toOption]; rfl
  rcases h3 : o.agree p.base.2 p.signed with e | d₃
  · simp [h1, h2, h3, liftExcept, Except.toOption]; rfl
  rcases h4 : p.one.mapM (fun k => o.agree p.base.2 k) with e | d₄
  · rcases hone : p.one with _ | y
    · simp [hone] at h4
    · simp only [hone, Option.mapM_some] at h4
      rcases h5 : o.agree p.base.2 y with e' | v <;> simp [h5] at h4
      simp [h1, h2, h3, hone, h5, liftExcept, Except.toOption]; rfl
  rcases h6 : o.derive d₁ d₂ d₃ d₄ ss with e | keys
  · rcases hone : p.one with _ | y
    · simp [hone] at h4; subst h4
      simp [h1, h2, h3, hone, h6, liftExcept, Except.toOption]; rfl
    · simp only [hone, Option.mapM_some] at h4
      rcases h5 : o.agree p.base.2 y with e' | v <;> simp [h5] at h4
      subst h4
      simp [h1, h2, h3, hone, h5, h6, liftExcept, Except.toOption]; rfl
  · rcases hone : p.one with _ | y
    · simp [hone] at h4; subst h4
      simp [h1, h2, h3, hone, h6, liftExcept, Except.toOption]; rfl
    · simp only [hone, Option.mapM_some] at h4
      rcases h5 : o.agree p.base.2 y with e' | v <;> simp [h5] at h4
      subst h4
      simp [h1, h2, h3, hone, h5, h6, liftExcept, Except.toOption]; rfl

/-- Alice's core on `(ss, ct)` returns the ciphertext `ct`. -/
theorem aliceCore_ct (o : Ops t) (p : AParams t) (ss : t.Bytes) (ct : t.CT) (r)
    (h : (aliceCore o p (.ok (ss, ct))).1 = .ok r) : r.2.1 = ct := by
  have := aliceCore_ok o p ss ct
  rw [h] at this
  simp only [Except.toOption] at this
  rcases h1 : o.agree p.identity.2 p.signed with e | d₁ <;> rw [h1] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h2 : o.agree p.base.2 p.remote with e | d₂ <;> rw [h2] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h3 : o.agree p.base.2 p.signed with e | d₃ <;> rw [h3] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h4 : p.one.mapM (fun k => o.agree p.base.2 k) with e | d₄ <;> rw [h4] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h5 : o.derive d₁ d₂ d₃ d₄ ss with e | k <;> rw [h5] at this <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
  subst this
  rfl

variable [DecidableEq t.PK] [DecidableEq t.CT] in
/-- Alice's accepted record on a drawn base key `a` and encapsulation `(ss, ct)`, when the public
checks pass and the account answer is `self`. -/
theorem aliceAccept_eq_core (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (a : EC t) (ss : t.Bytes) (ct : t.CT) (self : Bool) (hpin : B.identity = uk.pin)
    (hv₁ : o.verify B.identity (o.encodeEC B.signed) B.signedSig = true)
    (hv₂ : o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true)
    (hacc : o.account uk.ik.1 prm.a B.identity prm.b = .ok self) :
    aliceAccept o prm uk B (.ok a) (.ok (ss, ct)) =
      (aliceCore o (pOf uk B a self) (.ok (ss, ct))).1.toOption.map fun r =>
        ((⟨pOf uk B a self, r.1, ct⟩ : AView t),
          (⟨B.kyber, ct, ss, aliceAD ⟨pOf uk B a self, r.1, ct⟩, r.2.2⟩ : AliceRec t)) := by
  have hT := aliceTry_toOption o prm uk B a (.ok (ss, ct))
  rw [hpin] at hv₁ hv₂ hacc
  simp only [hpin, decide_true, hv₁, hv₂, Bool.and_self, ↓reduceIte, hacc,
    Except.toOption, Option.bind_some] at hT
  unfold aliceAccept
  rcases hc : (aliceCore o (pOf uk B a self) (.ok (ss, ct))).1 with e | ⟨k, c, km⟩
  · rw [hc] at hT
    rcases h : aliceTry o prm uk B (.ok a) (.ok (ss, ct)) with e' | av
    · rfl
    · rw [h] at hT; simp at hT
  · have hcc := aliceCore_ct o _ ss ct _ hc
    simp only at hcc
    subst hcc
    rw [hc] at hT
    rcases h : aliceTry o prm uk B (.ok a) (.ok (ss, c)) with e' | av
    · rw [h] at hT; simp at hT
    · rw [h] at hT
      simp only [Option.map_some, Option.some.injEq] at hT
      subst hT
      simp only [hc, Except.toOption, Option.map_some]
      rfl

/-- The attempt with Alice's identity private half in the base key and the constant derivation
`ks`, on an eligible bundle, returns the view with that base key and the keys `ks`. -/
theorem aliceTry_dummy_eq (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (apub : t.Pub) (ss : t.Bytes) (ct : t.CT) (ks : Keys t) (self : Bool)
    (hel : aliceEligible o prm uk B = true)
    (hacc : o.account uk.ik.1 prm.a B.identity prm.b = .ok self) :
    aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B (.ok (apub, uk.ik.2))
      (.ok (ss, ct)) = .ok ⟨pOf uk B (apub, uk.ik.2) self, ks, ct⟩ := by
  have hok := Eligible.aliceTry_dummyHalf_ok_of_eligible o prm uk B apub ss ct ks hel
  have hT := aliceTry_toOption { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B
    (apub, uk.ik.2) (.ok (ss, ct))
  rcases h : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B (.ok (apub, uk.ik.2))
    (.ok (ss, ct)) with e | av
  · rw [h] at hok; simp [Except.isOk, Except.toBool] at hok
  rw [h] at hT
  have hel' := hel
  simp only [aliceEligible, Bool.and_eq_true, decide_eq_true_eq] at hel'
  obtain ⟨⟨⟨⟨⟨⟨hpin, hv₁⟩, hv₂⟩, -⟩, -⟩, -⟩, -⟩ := hel'
  rw [hpin] at hv₁ hv₂ hacc
  simp only [hpin, decide_true, hv₁, hv₂, Bool.and_self, ↓reduceIte, hacc,
    Except.toOption, Option.bind_some] at hT
  rcases hc : (aliceCore { o with derive := fun _ _ _ _ _ => .ok ks }
      (pOf uk B (apub, uk.ik.2) self) (.ok (ss, ct))).1 with e | ⟨k, c, km⟩
  · rw [hc] at hT; simp at hT
  · have hcc := aliceCore_ct _ _ ss ct _ hc
    simp only at hcc
    subst hcc
    have hk : k = ks := by
      have := aliceCore_ok { o with derive := fun _ _ _ _ _ => .ok ks }
        (pOf uk B (apub, uk.ik.2) self) ss c
      rw [hc] at this
      simp only [Except.toOption, pOf] at this
      revert this
      generalize o.agree uk.ik.2 B.signed = x₁
      generalize o.agree uk.ik.2 B.identity = x₂
      generalize (B.one.mapM fun k => o.agree uk.ik.2 k) = x₄
      rcases x₁ with _ | _ <;> rcases x₂ with _ | _ <;> rcases x₄ with _ | _ <;> simp <;>
        exact fun h _ => h
    subst hk
    rw [hc] at hT
    simp only [Option.map_some, Option.some.injEq] at hT
    rw [hT]

/-- Alice's core derives her keys from her key material. -/
theorem aliceCore_derive (o : Ops t) (p : AParams t) (ss : t.Bytes) (ct : t.CT) (k : Keys t)
    (c : t.CT) (km : KM t) (h : (aliceCore o p (.ok (ss, ct))).1 = .ok (k, c, km)) :
    o.derive km.1 km.2.1 km.2.2.1 km.2.2.2.1 km.2.2.2.2 = .ok k := by
  have := aliceCore_ok o p ss ct
  rw [h] at this
  simp only [Except.toOption] at this
  rcases h1 : o.agree p.identity.2 p.signed with e | d₁ <;> rw [h1] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h2 : o.agree p.base.2 p.remote with e | d₂ <;> rw [h2] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h3 : o.agree p.base.2 p.signed with e | d₃ <;> rw [h3] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h4 : p.one.mapM (fun k => o.agree p.base.2 k) with e | d₄ <;> rw [h4] at this <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at this
  rcases h5 : o.derive d₁ d₂ d₃ d₄ ss with e | k' <;> rw [h5] at this <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at this
  obtain ⟨rfl, -, rfl⟩ := this
  exact h5

variable [DecidableEq t.PK] [DecidableEq t.CT] in
/-- Alice's accepted keys are the derivation of her recorded key material. -/
theorem aliceAccept_derive (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (key : Ans t (EC t)) (enc : Ans t (t.Bytes × t.CT)) (av : AView t) (rec : AliceRec t)
    (h : aliceAccept o prm uk B key enc = some (av, rec)) :
    o.derive rec.km.1 rec.km.2.1 rec.km.2.2.1 rec.km.2.2.2.1 rec.km.2.2.2.2 = .ok av.keys := by
  unfold aliceAccept at h
  rcases ht : aliceTry o prm uk B key enc with e | av' <;> rw [ht] at h
  · cases h
  rcases enc with e | ⟨ss, ct⟩
  · cases h
  simp only at h
  rcases hc : (aliceCore o av'.params (.ok (ss, ct))).1 with e | ⟨k, c, km⟩ <;> rw [hc] at h
  · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨km', hkm'⟩ := aliceStep_km o prm.a prm.b _ _ _ B key _ _ ht
  rw [hc] at hkm'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hkm'
  obtain ⟨rfl, -, -⟩ := hkm'
  exact aliceCore_derive o _ ss ct _ c km hc

end AliceTry

section OdhSteps

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
  (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- The guard of the challenge path of the `GenODH` reductions, for Bob's signed prekey `spk`. -/
def chalGuard (uk : AliceLT t Msg) (B : Bundle t) (spk : t.Pub) : Bool :=
  aliceEligible o prm uk B && decide (B.signed = spk)

/-- The game's handler for the key pair `b` in the world `real`, with the uniform oracle. -/
abbrev godhJ (b : EC t) (real : Bool) :=
  AEAD.withUnif (godhImpl o good b real)

/-- The oracles of `GenODH` other than the uniform oracle, as a handler over the game state. -/
abbrev GameImpl (t : Types) :=
  QueryImpl ((GTemplate t →ₒ GODHOut t) + (GChallenge t →ₒ Option (GChalOut t)))
    (StateT (GODHState t) ProbComp)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem odhDeriveQ_run' (Jg : GameImpl t) (T : GTemplate t) (r : RedState t) (g : GODHState t) :
    (simulateQ (AEAD.withUnif Jg) ((odhDeriveQ T).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> (Jg (Sum.inl T)).run g := by
  simp only [odhDeriveQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

theorem odhDeriveQ_run (b : EC t) (real : Bool) (T : GTemplate t) (r : RedState t)
    (g : GODHState t) :
    (simulateQ (godhJ o good b real) ((odhDeriveQ T).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> ((godhImpl o good b real) (Sum.inl T)).run g :=
  odhDeriveQ_run' _ T r g

theorem mapM_lit (f : GSlot t → Option t.Bytes) (d₄ : Option t.Bytes)
    (hf : ∀ v ∈ d₄, f (.lit v) = some v) : Option.mapM f (Option.map GSlot.lit d₄) = some d₄ := by
  cases d₄ <;> simp_all

open Classical in
theorem odh_bobKeys_run (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (s : BobSession t) (hpq : s.pq ∈ support o.pqKeys)
    (hopk : ∀ k, s.opk = some k → valid k) (w : Wire t) (log : UAKELog t) (Jg : GameImpl t)
    (hJ : ∀ T, Jg (Sum.inl T) = godhImpl o good tk.spk true (Sum.inl T))
    (r : RedState t) (g : GODHState t)
    (hcons : ∀ km, g.chal = some km → ∃ ks, r.chalKeys = some ks ∧
      o.derive km.1 km.2.1 km.2.2.1 km.2.2.2.1 km.2.2.2.2 = .ok ks) :
    (simulateQ (AEAD.withUnif Jg)
      (((odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)).bobKeys (scrubSpk d tk) s ()
        w).run r)).run g =
      pure (match loggedBob o prm false log tk s w with
        | some (bv, km) => ((some (scrubVS d bv, decide (g.chal = some km)), r),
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
  rw [bobPrefix_scrubSpk]
  rcases hp : bobPrefix o prm tk s w with e | _ | p
  · unfold loggedBob
    simp only [Invariants.loggedOps_false]
    rw [bobTry_eq_prefix, hp]
    simp; rfl
  · unfold loggedBob
    simp only [Invariants.loggedOps_false]
    rw [bobTry_eq_prefix, hp]
    simp; rfl
  obtain ⟨hid, hsg, hky, hone⟩ := bobPrefix_facts o prm tk s w p hp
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
  · obtain ⟨ks, hks, hd⟩ := hcons _ hch
    simp only at hd
    rw [hk] at hd
    cases hd
    simp [hch, hks, StateT.run_bind, scrubVS, scrubPS]
  · rcases hn : g.chal with _ | c
    · simp [hn, hk, StateT.run_bind, scrubVS, scrubPS, StateT.run_set]
    · rw [hn] at hch
      simp [hn, hch, hk, StateT.run_bind, scrubVS, scrubPS]

theorem odhChalQ_run (b : EC t) (real : Bool) (c : GChallenge t) (r : RedState t)
    (g : GODHState t) :
    (simulateQ (godhJ o good b real) ((odhChalQ c).run r)).run g =
      (fun z => ((z.1, r), z.2)) <$> ((godhImpl o good b real) (Sum.inr c)).run g := by
  simp only [odhChalQ, liftM, monadLift, MonadLift.monadLift, StateT.run_lift, godhJ]
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  simp [AEAD.withUnif, StateT.run_bind]

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [SampleableType t.Key] in
theorem liftM_odh_run' {α : Type} (Jg : GameImpl t) (x : ProbComp α) (r : RedState t)
    (g : GODHState t) :
    (simulateQ (AEAD.withUnif Jg)
      ((liftM x : StateT (RedState t) (OracleComp (GODHSpec t)) α).run r)).run g =
      (fun a => ((a, r), g)) <$> x := by
  rw [Lift.liftM_run_eq_liftComp, Lift.run_withUnif_liftComp, Functor.map_map]

theorem liftM_odh_run {α : Type} (b : EC t) (real : Bool) (x : ProbComp α) (r : RedState t)
    (g : GODHState t) :
    (simulateQ (godhJ o good b real)
      ((liftM x : StateT (RedState t) (OracleComp (GODHSpec t)) α).run r)).run g =
      (fun a => ((a, r), g)) <$> x := liftM_odh_run' _ x r g

open Classical in
theorem odh_alice_run (hAG : AgreeGood o valid good) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (uk' : AliceLT t Msg) (hik : valid uk'.ik) (B : Bundle t) (r : RedState t)
    (g : GODHState t) (hg : g.chal = none) :
    (simulateQ (godhJ o good tk.spk true)
      (((odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)).alice uk' B).run r)).run g =
      o.aliceDraw B.kyber >>= fun z => pure (match aliceAccept o prm uk' B z.1 z.2 with
        | some (av, rec) => if chalGuard o prm uk' B tk.spk.1 = true then
            ((some (scrubBase uk'.ik.2 av, z.2, true), { r with chalKeys := some av.keys }),
              (⟨g.log, some rec.km, decide (rec.km ∈ g.log)⟩ : GODHState t))
          else ((some (av, z.2, true), r), g)
        | none => ((none, r), g)) := by
  simp only [odhHooks]
  by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
  swap
  · have hG' : (aliceEligible o prm uk' B && decide (B.signed = (scrubSpk d tk).spk.1)) = false :=
      by
      exact Bool.eq_false_iff.mpr hG
    simp only [hG', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
      liftM_odh_run, bind_map_left]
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
  simp only [hG', ↓reduceIte, hd₁, StateT.run_bind, simulateQ_bind, odhChalQ_run, bind_map_left]
  simp only [godhImpl, QueryImpl.add_apply_inr, hg, StateT.run_bind, StateT.run_get, pure_bind,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hgd]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, bind_map_left, bind_assoc]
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
    simp [this]
  rcases enc with e | ⟨ss, ct⟩
  · have : aliceAccept o prm uk' B (.ok a) (.error e) = none := by
      unfold aliceAccept
      rcases aliceTry o prm uk' B (.ok a) (.error e) <;> rfl
    simp [this]
  rw [aliceAccept_eq_core o prm uk' B a ss ct self hpin hv₁ hv₂ hself]
  rw [← hsg, aliceCore_ok]
  have hG2 : chalGuard o prm uk' B B.signed = true := hsg ▸ hG
  have hpO : ∀ k, (pOf uk' B k self).identity.2 = uk'.ik.2 ∧ (pOf uk' B k self).signed = B.signed
      ∧ (pOf uk' B k self).base = k ∧ (pOf uk' B k self).remote = B.identity ∧
      (pOf uk' B k self).one = B.one := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [(hpO a).1, (hpO a).2.1, (hpO a).2.2.1, (hpO a).2.2.2.1, (hpO a).2.2.2.2]
  simp only [hG2, ↓reduceIte, pure_bind, hd₁, Except.toOption, Option.bind_some]
  rcases h2 : o.agree a.2 B.identity with e | d₂
  · simp [h2]
  rcases h3 : o.agree a.2 B.signed with e | d₃
  · simp [h2, h3]
  have hdum := aliceTry_dummy_eq o prm uk' B a.1 ss ct
  rcases hone' : B.one with _ | y
  · rcases h5 : o.derive d₁ d₂ d₃ none ss with e | kr
    · simp [h2, h3, hone', h5]
    · simp [h2, h3, hone', h5, StateT.run_bind, hdum kr self hel hself, StateT.run_modify,
        scrubBase, pOf]
  · rcases h4 : o.agree a.2 y with e | v
    · simp [h2, h3, hone', h4]
    rcases h5 : o.derive d₁ d₂ d₃ (some v) ss with e | kr
    · simp [h2, h3, hone', h4, h5]
    · simp [h2, h3, hone', h4, h5, StateT.run_bind, hdum kr self hel hself, StateT.run_modify,
        scrubBase, pOf]


end OdhSteps

section Joint

variable {t : Types} {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)

/-- The ghost state of the joint world: the state of the `GenODH` game and the keys of Alice's
challenge. -/
abbrev Ghost (t : Types) := GODHState t × Option (Keys t)

/-- The ghost after a step of Bob with key material `km`: the game logs `km` before the
challenge. -/
def ghostBob (g : Ghost t) (km : KM t) : Ghost t :=
  (if g.1.chal.isNone then { g.1 with log := g.1.log ++ [km] } else g.1, g.2)

/-- The ghost after Alice's answered challenge with key material `km` and keys `ks`. -/
def ghostAlice (g : Ghost t) (km : KM t) (ks : Keys t) : Ghost t :=
  (⟨g.1.log, some km, decide (km ∈ g.1.log)⟩, some ks)


/-- The hooks of the joint real world: the logged scheme with `ideal = false`, whose tags also
record whether a step of Bob would be refused by the game (Bob) and whether Alice took the
challenge path (Alice), and whose state also carries the ghost of the game. -/
def jrHooks (spk : t.Pub) :
    Hooks t Msg C Unit (KM t × Bool) (StateT (UAKELog t × Ghost t) ProbComp) where
  setup := liftM (uakeSetup o msg kind)
  openT tk := liftM ((fun s? => s?.map fun s => (s, ())) <$> openDraw o hasOPK kind tk)
  bobKeys tk s _ w := do
    let x ← get
    match loggedBob o prm false x.1 tk s w with
    | some (bv, km) => do
        set ((if x.1.alice.isNone then { x.1 with pre := x.1.pre ++ [km] } else x.1),
          ghostBob x.2 km)
        pure (some (bv, (km, decide (x.2.1.chal = some km))))
    | none => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk B := do
    let (key, enc) ← liftM (o.aliceDraw B.kyber)
    match aliceAccept o prm uk B key enc with
    | some (av, rec) => do
        modify fun x => ({ x.1 with alice := some rec },
          if chalGuard o prm uk B spk then ghostAlice x.2 rec.km av.keys else x.2)
        pure (some (av, enc, (rec.km, chalGuard o prm uk B spk)))
    | none => pure none
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The map of a state of the joint world to the logged scheme: the tags keep the key material,
and the ghost is forgotten. -/
def toLogged {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) :
    AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t :=
  (envMap (mapA Prod.fst) (mapB id Prod.fst) x.1, x.2.1)

omit [SampleableType t.Key] in
theorem liftM_run_st {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ ProbComp α).run s = (fun a => (a, s)) <$> x := by
  simp [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

/-- Alice's step of the joint world, mapped, is her logged step. -/
theorem jr_alice_logged (spk : t.Pub) (st : AliceState t Msg (KM t × Bool)) (w : UMsg t C)
    (x : UAKELog t × Ghost t) :
    (fun z => (mapR (mapA Prod.fst) z.1, z.2.1)) <$>
        ((initiator prm (jrHooks o ae prm msg hasOPK kind spk)).step st w).run x =
      ((initiator prm (loggedHooks o ae prm msg hasOPK kind false)).step (mapA Prod.fst st)
        w).run x.1 := by
  rcases st with uk | ⟨uk, av, enc, g⟩ | ⟨uk, av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, mapA, mapR]; done)
  · simp only [initiator, jrHooks, loggedHooks, mapA, StateT.run_bind, liftM_run_st,
      bind_map_left, map_bind, bind_assoc]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases aliceAccept o prm uk B z.1 z.2 with _ | ⟨av, rec⟩
    · simp [mapR]
    · simp [StateT.run_bind, StateT.run_modify, liftM_run_st, mapR, mapA]
  · simp only [initiator, jrHooks, loggedHooks, mapA]
    rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [mapR]
    · by_cases hm : m = uk.msg <;> simp [hm, mapR, mapA]

/-- Bob's step of the joint world, mapped, is his logged step. -/
theorem jr_bob_logged (spk : t.Pub) (st : BobState t Unit (KM t × Bool)) (w : UMsg t C)
    (x : UAKELog t × Ghost t) :
    (fun z => (mapR (mapB id Prod.fst) z.1, z.2.1)) <$>
        ((recipient prm (jrHooks o ae prm msg hasOPK kind spk)).step st w).run x =
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).step (mapB id Prod.fst st)
        w).run x.1 := by
  rcases st with _ | ⟨tk, sess, h⟩ | ⟨tk, sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, mapB, mapR]; done)
  simp only [recipient, jrHooks, loggedHooks, mapB, StateT.run_bind, StateT.run_get, pure_bind]
  rcases loggedBob o prm false x.1 tk sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  · rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;>
      by_cases ha : x.1.alice.isNone = true <;>
      simp [hd, ha, mapR, mapB, StateT.run_set, liftM_run_st]

/-- Bob's initialization of the joint world, mapped, is his logged initialization. -/
theorem jr_init_logged (spk : t.Pub) (tk : BobLT t) (x : UAKELog t × Ghost t) :
    (fun z => (mapI (mapB id Prod.fst) z.1, z.2.1)) <$>
        ((recipient prm (jrHooks o ae prm msg hasOPK kind spk)).init tk).run x =
      ((recipient prm (loggedHooks o ae prm msg hasOPK kind false)).init tk).run x.1 := by
  simp only [recipient, jrHooks, loggedHooks]
  rcases tk.spkSig with e | σ
  · simp [mapI, mapB]
  · simp only [StateT.run_bind, liftM_run_st, bind_map_left, map_bind]
    refine bind_congr fun s? => ?_
    rcases s? with _ | sess <;> simp [mapI, mapB]

/-- **The joint world maps to the logged scheme**, step by step. -/
theorem jr_logged_step (spk : t.Pub) (tk : BobLT t) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) :
    Prod.map id (toLogged o ae prm msg hasOPK kind) <$>
        ((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) q).run x =
      ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk) q).run
        (toLogged o ae prm msg hasOPK kind x) :=
  flat_map_step (mapA Prod.fst) (mapB id Prod.fst) Prod.fst tk x.1 x.2
    (fun w _ => jr_alice_logged o ae prm msg hasOPK kind spk _ w x.2)
    (fun _ ts w _ _ => jr_bob_logged o ae prm msg hasOPK kind spk ts.state w x.2)
    (jr_init_logged o ae prm msg hasOPK kind spk tk x.2) (bobOut_mapB id Prod.fst) q

section ToOdh

variable (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- The map of Alice's states of the joint world to the reduction: the tag is `true`, and on the
challenge path her view carries her identity private half in the base key. -/
def aO : AliceState t Msg (KM t × Bool) → AliceState t Msg Bool
  | .start uk => .start uk
  | .sent uk av enc g => .sent uk (if g.2 then scrubBase uk.ik.2 av else av) enc true
  | .done uk av enc g => .done uk (if g.2 then scrubBase uk.ik.2 av else av) enc true

/-- The map of Bob's states of the joint world to the reduction: the signed prekey's private
half is `d`, and the tag is the refusal flag. -/
def bO (d : t.Priv) : BobState t Unit (KM t × Bool) → BobState t Unit Bool
  | .dead => .dead
  | .awaiting tk s h => .awaiting (scrubSpk d tk) s h
  | .done tk s h bv g => .done (scrubSpk d tk) s h (scrubVS d bv) g.2

/-- The reduction state that the ghost determines: the keys of Alice's challenge. -/
def redG (g : Ghost t) : RedState t := { RedState.init with chalKeys := g.2 }

/-- The map of a state of the joint world to the state of `odhRed` under the game. -/
def toOdh (d : t.Priv) {spk : t.Pub} {H : Hooks t Msg C Unit Bool
      (StateT (RedState t) (OracleComp (GODHSpec t)))}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) :
    (AKE.UAKE.Env (uakeSim prm H) × RedState t) × GODHState t :=
  ((envMap aO (bO d) x.1, redG x.2.2), x.2.2.1)

theorem bobOut_bO (d : t.Priv) (st : BobState t Unit (KM t × Bool)) :
    bobOut (bO d st) = bobOut st := by
  cases st <;> rfl

/-- Bob's initialization of the reduction, under the game, is his initialization in the joint
world, mapped. -/
theorem init_odh (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (Jg : GameImpl t)
    (x : UAKELog t × Ghost t) :
    (simulateQ (AEAD.withUnif Jg)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).init
        (scrubSpk d tk)).run (redG x.2))).run x.2.1 =
      (fun z => ((mapI (bO d) z.1, redG z.2.2), z.2.2.1)) <$>
        ((recipient prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)).init tk).run x := by
  have hσ : (scrubSpk d tk).spkSig = tk.spkSig := rfl
  simp only [recipient, hσ]
  rcases tk.spkSig with e | σ
  · simp [mapI, bO]
  · simp only [odhHooks, jrHooks, StateT.run_bind, simulateQ_bind, liftM_odh_run',
      liftM_run_st, bind_map_left, map_bind]
    refine bind_congr fun s? => ?_
    rcases s? with _ | sess
    · simp [mapI, bO]
    · simp [mapI, bO, bundleOf, scrubSpk]

/-- Bob's step of the reduction, under the game, is his step in the joint world, mapped, when
his session holds his long-term input, a drawn Kyber pair and a valid one-time key, and the
ghost's challenge keys are the derivation of the challenge input. -/
theorem bob_odh (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (Jg : GameImpl t)
    (hJ : ∀ T, Jg (Sum.inl T) = godhImpl o good tk.spk true (Sum.inl T))
    (st : BobState t Unit (KM t × Bool))
    (hst : ∀ tk' s h, st = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k)
    (w : UMsg t C) (x : UAKELog t × Ghost t)
    (hcons : ∀ km, x.2.1.chal = some km → ∃ ks, x.2.2 = some ks ∧
      o.derive km.1 km.2.1 km.2.2.1 km.2.2.2.1 km.2.2.2.2 = .ok ks) :
    (simulateQ (AEAD.withUnif Jg)
      (((recipient prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (bO d st)
        w).run (redG x.2))).run x.2.1 =
      (fun z => ((mapR (bO d) z.1, redG z.2.2), z.2.2.1)) <$>
        ((recipient prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)).step st w).run x := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, bO, mapR]; done)
  obtain ⟨rfl, hpq, hopk⟩ := hst _ _ _ rfl
  simp only [recipient, bO, StateT.run_bind, simulateQ_bind]
  rw [odh_bobKeys_run o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk' d hik hspk sess hpq
    hopk wi x.1 Jg hJ (redG x.2) x.2.1 hcons]
  simp only [jrHooks, StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlb : loggedBob o prm false x.1 tk' sess wi with _ | ⟨bv, km⟩
  · simp [mapR]
  · have hk : (scrubVS d bv).keys = bv.keys := rfl
    have had : bobAD (scrubVS d bv) = bobAD bv := rfl
    rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · simp [hk, had, hd, mapR, StateT.run_set, redG, ghostBob, odhHooks]
    · have had' : bobAD ⟨scrubPS d bv.params, bv.keys⟩ = bobAD bv := rfl
      simp only [had, hd, odhHooks, StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_bind,
        hk, liftM_odh_run', bind_map_left]
      simp [mapR, StateT.run_set, redG, ghostBob, liftM_run_st, bO, scrubVS, hd]

/-- Alice's step of the reduction in the real game is her step in the joint world, mapped, when
her identity key pair is valid and the game has no challenge while she is in `start`. -/
theorem alice_odh (hAG : AgreeGood o valid good) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (st : AliceState t Msg (KM t × Bool))
    (hst : ∀ uk', st = .start uk' → valid uk'.ik) (w : UMsg t C) (x : UAKELog t × Ghost t)
    (hg : ∀ uk', st = .start uk' → x.2.1.chal = none ∧ x.2.2 = none) :
    (simulateQ (godhJ o good tk.spk true)
      (((initiator prm (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))).step (aO st)
        w).run (redG x.2))).run x.2.1 =
      (fun z => ((mapR aO z.1, redG z.2.2), z.2.2.1)) <$>
        ((initiator prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)).step st w).run x := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, aO, mapR]; done)
  · obtain ⟨hgc, hgk⟩ := hg uk' rfl
    simp only [initiator, aO, StateT.run_bind, simulateQ_bind]
    rw [odh_alice_run o ae prm msg hasOPK kind valid good hAG uk tk d uk' (hst uk' rfl) B
      (redG x.2) x.2.1 hgc]
    simp only [jrHooks, StateT.run_bind, liftM_run_st, bind_map_left, map_bind, bind_assoc]
    refine bind_congr fun z => ?_
    rcases hacc : aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp [mapR]
    · have hk : (scrubBase uk'.ik.2 av).keys = av.keys := rfl
      have had : aliceAD (scrubBase uk'.ik.2 av) = aliceAD av := rfl
      have hw : wireOf prm B (scrubBase uk'.ik.2 av) = wireOf prm B av := rfl
      by_cases hG : chalGuard o prm uk' B tk.spk.1 = true
      · simp [hG, hk, had, hw, odhHooks, StateT.run_bind, StateT.run_modify, liftM_odh_run,
          liftM_run_st, mapR, aO, redG, ghostBob, ghostAlice, hgk]
      · simp [hG, odhHooks, StateT.run_bind, StateT.run_modify, liftM_odh_run,
          liftM_run_st, mapR, aO, redG]
  · simp only [initiator, aO, odhHooks, jrHooks]
    have hk : (if g.2 = true then scrubBase uk'.ik.2 av else av).keys = av.keys := by
      split <;> rfl
    have had : aliceAD (if g.2 = true then scrubBase uk'.ik.2 av else av) = aliceAD av := by
      split <;> rfl
    rw [hk, had]
    rcases ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · simp [mapR]
    · by_cases hm : m = uk'.msg <;> simp [hm, mapR, aO]

end ToOdh

section JInv

variable (valid : EC t → Prop)

/-- The invariant of the joint world for the projection to the reduction: Alice in `start` has a
valid identity key pair and the game has no challenge; every waiting session of Bob holds `tk`, a
drawn Kyber pair and a valid one-time key; the ghost's challenge keys are the derivation of the
challenge input. -/
def JInv (tk : BobLT t) {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) : Prop :=
  (∀ uk', (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .start uk' →
      valid uk'.ik ∧ x.2.2.1.chal = none ∧ x.2.2.2 = none) ∧
  (∀ ts ∈ x.1.tSessions, ∀ tk' s h,
      (ts.state : BobState t Unit (KM t × Bool)) = .awaiting tk' s h →
      tk' = tk ∧ s.pq ∈ support o.pqKeys ∧ ∀ k, s.opk = some k → valid k) ∧
  (∀ km, x.2.2.1.chal = some km → ∃ ks, x.2.2.2 = some ks ∧
      o.derive km.1 km.2.1 km.2.2.1 km.2.2.2.1 km.2.2.2.2 = .ok ks)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
/-- The one-time key of a drawn session is a drawn key pair. -/
theorem openDraw_opk (tk : BobLT t) (sess : BobSession t)
    (h : some sess ∈ support (openDraw o hasOPK kind tk)) :
    ∀ k, sess.opk = some k → k ∈ support o.ecKeys := by
  intro k hk
  cases hasOPK <;> cases kind <;> rcases htk : tk.lr with _ | ⟨pq, _ | σ⟩ <;>
    simp [openDraw, htk] at h
  all_goals first
    | (obtain ⟨a, b, hab, a₁, b₁, -, i, -, hi⟩ := h
       rcases i with e | σ' <;> simp at hi
       subst hi; simp at hk; subst hk; exact hab)
    | (obtain ⟨a, b, -, i, -, hi⟩ := h
       rcases i with e | σ' <;> simp at hi
       subst hi; simp at hk)
    | (obtain ⟨a, b, hab, hs⟩ := h; subst hs; simp at hk; subst hk; exact hab)
    | (subst h; simp at hk)

/-- The outcomes of Alice's step in the joint world. -/
theorem jr_alice_mem (spk : t.Pub) (st : AliceState t Msg (KM t × Bool)) (w : UMsg t C)
    (s : UAKELog t × Ghost t) (z)
    (hz : z ∈ support (((initiator prm (jrHooks o ae prm msg hasOPK kind spk)).step st w).run s)) :
    (z.1 = .reject ∧ z.2 = s) ∨
    (∃ (uk' : AliceLT t Msg) (B : Bundle t) (av : AView t)
      (enc : Ans t (EC t) × Ans t (t.Bytes × t.CT)) (rec : AliceRec t) (c : UMsg t C),
      st = .start uk' ∧ aliceAccept o prm uk' B enc.1 enc.2 = some (av, rec) ∧
      enc ∈ support (o.aliceDraw B.kyber) ∧
      z.1 = .acceptAndSend (.sent uk' av enc.2 (rec.km, chalGuard o prm uk' B spk)) c false ∧
      z.2 = ({ s.1 with alice := some rec },
        if chalGuard o prm uk' B spk then ghostAlice s.2 rec.km av.keys else s.2)) ∨
    (∃ uk' av enc g, st = .sent uk' av enc g ∧ z.1 = .complete (.done uk' av enc g) ∧
      z.2 = s) := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (left; simp [initiator] at hz; rw [hz]; exact ⟨rfl, rfl⟩)
  · simp only [initiator, jrHooks, StateT.run_bind, liftM_run_st, bind_map_left,
      bind_assoc] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    rcases ha : aliceAccept o prm uk' B y.1 y.2 with _ | ⟨av, rec⟩ <;> simp only [ha] at hz
    · left; simp at hz; subst hz; exact ⟨rfl, rfl⟩
    · right; left
      simp [StateT.run_bind, StateT.run_modify, liftM_run_st] at hz
      obtain ⟨c, -, rfl⟩ := hz
      exact ⟨uk', B, av, y, rec, _, rfl, ha, hy, rfl, rfl⟩
  · simp only [initiator, jrHooks] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m
    · left; simp [hd] at hz; subst hz; exact ⟨rfl, rfl⟩
    · by_cases hm : m = uk'.msg <;> simp [hd, hm] at hz <;> subst hz
      · right; right; exact ⟨uk', av, enc, g, rfl, rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩

/-- The outcomes of Bob's step in the joint world keep the game's challenge and the challenge
keys, and leave the session done or unchanged. -/
theorem jr_bob_mem (spk : t.Pub) (st : BobState t Unit (KM t × Bool)) (w : UMsg t C)
    (s : UAKELog t × Ghost t) (z)
    (hz : z ∈ support (((recipient prm (jrHooks o ae prm msg hasOPK kind spk)).step st w).run s)) :
    z.2.2.1.chal = s.2.1.chal ∧ z.2.2.2 = s.2.2 ∧
      (z.1 = .reject ∨ ∃ tk' sess h bv g c, z.1 = .acceptAndSend (.done tk' sess h bv g) c true) :=
          by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient] at hz; subst hz; exact ⟨rfl, rfl, Or.inl rfl⟩)
  simp only [recipient, jrHooks, StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hlb : loggedBob o prm false s.1 tk' sess wi with _ | ⟨bv, km⟩ <;> simp only [hlb] at hz
  · simp at hz; subst hz; exact ⟨rfl, rfl, Or.inl rfl⟩
  · have hg : (ghostBob s.2 km).1.chal = s.2.1.chal ∧ (ghostBob s.2 km).2 = s.2.2 := by
      unfold ghostBob; split <;> exact ⟨rfl, rfl⟩
    rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · simp [hd, StateT.run_set] at hz; subst hz; exact ⟨hg.1, hg.2, Or.inl rfl⟩
    · simp [hd, StateT.run_set, liftM_run_st] at hz
      obtain ⟨c', -, rfl⟩ := hz
      exact ⟨hg.1, hg.2, Or.inr ⟨_, _, _, _, _, _, rfl⟩⟩

/-- The outcomes of Bob's initialization in the joint world. -/
theorem jr_init_mem (spk : t.Pub) (tk : BobLT t) (s : UAKELog t × Ghost t) (z)
    (hz : z ∈ support (((recipient prm (jrHooks o ae prm msg hasOPK kind spk)).init tk).run s)) :
    z.2 = s ∧ ((z.1.state : BobState t Unit (KM t × Bool)) = .dead ∨ ∃ sess,
      (z.1.state : BobState t Unit (KM t × Bool)) = .awaiting tk sess () ∧
        some sess ∈ support (openDraw o hasOPK kind tk)) := by
  simp only [recipient, jrHooks] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩
  · simp only [StateT.run_bind, liftM_run_st, bind_map_left] at hz
    obtain ⟨s?, hs?, hz⟩ := support_bind_exists hz
    rcases s? with _ | sess
    · simp at hz; subst hz; exact ⟨rfl, Or.inl rfl⟩
    · simp at hz; subst hz
      exact ⟨rfl, Or.inr ⟨sess, rfl, hs?⟩⟩

/-- The state after a step of Bob with key material `km` in the joint world. -/
def updB (s : UAKELog t × Ghost t) (km : KM t) : UAKELog t × Ghost t :=
  ((if s.1.alice.isNone then { s.1 with pre := s.1.pre ++ [km] } else s.1), ghostBob s.2 km)

/-- The outcomes of Bob's step in the joint world, in detail. -/
theorem jr_bob_mem2 (spk : t.Pub) (st : BobState t Unit (KM t × Bool)) (w : UMsg t C)
    (s : UAKELog t × Ghost t) (z)
    (hz : z ∈ support (((recipient prm (jrHooks o ae prm msg hasOPK kind spk)).step st w).run s)) :
    (z.1 = .reject ∧ (z.2 = s ∨ ∃ km, z.2 = updB s km)) ∨ ∃ tk' sess h bv km c,
      st = .awaiting tk' sess h ∧ z.1 = .acceptAndSend (.done tk' sess h bv (km, decide (s.2.1.chal
          = some km))) c true ∧
      z.2 = updB s km := by
  rcases st with _ | ⟨tk', sess, h⟩ | ⟨tk', sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (left; simp [recipient] at hz; rw [hz]; exact ⟨rfl, Or.inl rfl⟩)
  simp only [recipient, jrHooks, StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hlb : loggedBob o prm false s.1 tk' sess wi with _ | ⟨bv, km⟩ <;> simp only [hlb] at hz
  · left; simp at hz; rw [hz]; exact ⟨rfl, Or.inl rfl⟩
  · rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m
    · left; simp [hd, StateT.run_set] at hz
      rw [hz]
      exact ⟨rfl, Or.inr ⟨km, by simp [updB]⟩⟩
    · right
      simp [hd, StateT.run_set, liftM_run_st] at hz
      obtain ⟨c', -, rfl⟩ := hz
      exact ⟨_, _, _, _, _, _, rfl, rfl, by simp [updB]⟩

/-- **The invariant of the joint world** is kept by every step. -/
theorem jinv_step (hEC : EcKeysValid o valid) (tk : BobLT t)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) (spk : t.Pub)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hx : JInv o ae prm msg hasOPK kind valid tk x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) q).run
      x)) : JInv o ae prm msg hasOPK kind valid tk z.2 := by
  refine Invariants.flat_rel _ tk (JInv o ae prm msg hasOPK kind valid tk)
    (fun _ y => JInv o ae prm msg hasOPK kind valid tk y) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z hz
    rcases jr_alice_mem o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, av, enc, rec, c, hst, ha, -, h1, h2⟩ | ⟨uk', av, enc, g, -, h1, h2⟩
    · rw [h1, h2]; exact hx
    · rw [h1, h2]
      refine ⟨fun uk'' h => by simp [chalNext] at h, hx.2.1, ?_⟩
      by_cases hG : chalGuard o prm uk' B spk = true
      · simp only [hG, ↓reduceIte, ghostAlice, Option.some.injEq, forall_eq']
        exact ⟨av.keys, rfl, aliceAccept_derive o prm uk' B enc.1 enc.2 av rec ha⟩
      · simp only [hG]
        exact hx.2.2
    · rw [h1, h2]
      exact ⟨fun uk'' h => by simp [chalNext] at h, hx.2.1, hx.2.2⟩
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨hc, hk, hr⟩ := jr_bob_mem o ae prm msg hasOPK kind spk _ w s z hz
    rcases hr with hr | ⟨tk', sess, h, bv, g, c, hr⟩
    · rw [hr]
      exact ⟨fun uk' h => by rw [hc, hk]; exact hx.1 uk' h, hx.2.1, fun km h => by
        rw [hc] at h; rw [hk]; exact hx.2.2 km h⟩
    · rw [hr]
      refine ⟨fun uk' h => by rw [hc, hk]; exact hx.1 uk' h, ?_, fun km h => by
        rw [hc] at h; rw [hk]; exact hx.2.2 km h⟩
      intro ts' hts' tk'' s' h' hst
      simp only [tNext] at hts'
      rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
      · exact hx.2.1 ts' h1 tk'' s' h' hst
      · subst h1; cases hst
  · intro e s hx z hz
    obtain ⟨hs, hst⟩ := jr_init_mem o ae prm msg hasOPK kind spk tk s z hz
    rw [hs]
    refine ⟨fun uk' h => hx.1 uk' h, ?_, hx.2.2⟩
    intro ts hts tk' s' h hst'
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact hx.2.1 ts hts tk' s' h hst'
    · rcases hst with hst | ⟨sess, hst, hsupp⟩ <;> erw [hst] at hst'
      · cases hst'
      · cases hst'
        refine ⟨rfl, ?_, fun k hk => hEC k (openDraw_opk o hasOPK kind tk _ hsupp k hk)⟩
        rcases SigBad.openDraw_pair o hasOPK kind tk _ hsupp _ rfl with h1 | ⟨σ, h1⟩
        · exact h1
        · exact hlr _ _ h1
  · intro e s sid hx
    have hc : (revealNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨fun uk' h => hx.1 uk' (by simpa only [hc] using h), ?_, hx.2.2⟩
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · exact hx.2.1
    · rcases hk : ts.key with _ | k <;> simp only [hk]
      · exact hx.2.1
      · intro ts' hts' tk' s' h hst
        rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
        · exact hx.2.1 ts' h1 tk' s' h hst
        · subst h1
          exact hx.2.1 ts (List.mem_of_getElem? hts) tk' s' h hst

/-- The pathwise invariant of the joint world: before Alice's record, the game's log is the
logged list and there is no challenge; without a challenge, `hit` is false; once the challenge
is set, Alice's record holds its key material, `hit` says whether it is in the logged list, and
Alice's tag records the challenge path; a session of Bob with a refusal flag holds the challenge
key material; and Alice in `start` has no record. -/
def PInv {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) : Prop :=
  (x.2.1.alice = none → x.2.2.1.log = x.2.1.pre ∧ x.2.2.1.chal = none) ∧
  (x.2.2.1.chal = none → x.2.2.1.hit = false) ∧
  (∀ km, x.2.2.1.chal = some km →
    (∃ rec, x.2.1.alice = some rec ∧ rec.km = km) ∧ x.2.2.1.hit = decide (km ∈ x.2.1.pre) ∧
    ∀ uk av enc g, ((x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .sent uk av enc g ∨
      (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .done uk av enc g) →
      g = (km, true)) ∧
  (∀ ts ∈ x.1.tSessions, ∀ tk s h bv km,
    (ts.state : BobState t Unit (KM t × Bool)) = .done tk s h bv (km, true) →
      x.2.2.1.chal = some km) ∧
  (∀ uk, (x.1.challenge.state : AliceState t Msg (KM t × Bool)) = .start uk → x.2.1.alice = none)

theorem updB_props (s : UAKELog t × Ghost t) (km : KM t) :
    (updB s km).1.alice = s.1.alice ∧ (updB s km).2.1.chal = s.2.1.chal ∧
      (updB s km).2.1.hit = s.2.1.hit ∧ (updB s km).2.2 = s.2.2 ∧
      (s.1.alice = none → (updB s km).1.pre = s.1.pre ++ [km]) ∧
      (s.1.alice ≠ none → (updB s km).1.pre = s.1.pre) ∧
      (s.2.1.chal = none → (updB s km).2.1.log = s.2.1.log ++ [km]) := by
  unfold updB ghostBob
  rcases ha : s.1.alice with _ | rec <;> rcases hc : s.2.1.chal with _ | c <;> simp [ha, hc]

/-- **The pathwise invariant** is kept by every step. -/
theorem pinv_step (tk : BobLT t) (spk : t.Pub) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hx : PInv o ae prm msg hasOPK kind x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) q).run
      x)) : PInv o ae prm msg hasOPK kind z.2 := by
  refine Invariants.flat_rel _ tk (PInv o ae prm msg hasOPK kind)
    (fun _ y => PInv o ae prm msg hasOPK kind y) (fun _ h => h) ?_ ?_ ?_ ?_ q x hx z hz
  · intro e s w hx _ z hz
    obtain ⟨p1, p2, p3, p4, p5⟩ := hx
    rcases jr_alice_mem o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, av, enc, rec, c, hst, ha, -, h1, h2⟩ | ⟨uk', av, enc, g, hst, h1, h2⟩
    · rw [h1, h2]; exact ⟨p1, p2, p3, p4, p5⟩
    · rw [h1, h2]
      have hal : s.1.alice = none := p5 uk' hst
      obtain ⟨hlog, hch⟩ := p1 hal
      have hlog' : s.2.1.log = s.1.pre := hlog
      have hch' : s.2.1.chal = none := hch
      refine ⟨fun h => by simp at h, ?_, ?_, ?_, fun uk h => by simp [chalNext] at h⟩
      · by_cases hG : chalGuard o prm uk' B spk = true
        · simp [hG, ghostAlice]
        · simp only [hG]; exact p2
      · intro km hkm
        by_cases hG : chalGuard o prm uk' B spk = true
        · simp only [hG, ↓reduceIte, ghostAlice, Option.some.injEq] at hkm
          subst hkm
          refine ⟨⟨rec, rfl, rfl⟩, by simp [hG, ghostAlice, hlog'], ?_⟩
          intro uk av' enc' g' hst'
          simp only [chalNext] at hst'
          rcases hst' with hst' | hst' <;> cases hst'
          simp [hG]
        · simp only [hG, Bool.false_eq_true, ↓reduceIte] at hkm
          rw [hch'] at hkm; cases hkm
      · intro ts hts tk s' h bv km hst'
        have := p4 ts hts tk s' h bv km hst'
        rw [hch'] at this; cases this
    · rw [h1, h2]
      refine ⟨p1, p2, fun km hkm => ?_, p4, fun uk h => by simp [chalNext] at h⟩
      obtain ⟨q1, q2, q3⟩ := p3 km hkm
      refine ⟨q1, q2, fun uk av' enc' g' hst' => ?_⟩
      simp only [chalNext] at hst'
      rcases hst' with hst' | hst' <;> cases hst'
      exact q3 _ _ _ _ (Or.inl hst)
  · intro e s sid ts w hx hts _ z hz
    obtain ⟨p1, p2, p3, p4, p5⟩ := hx
    have hch : ∀ r, (tNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid ts w r).2.challenge =
        e.challenge := by intro r; cases r <;> rfl
    have hrej : (tNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid ts w .reject).2 = e := rfl
    rcases jr_bob_mem2 o ae prm msg hasOPK kind spk _ w s z hz with
      ⟨h1, h2 | ⟨km, h2⟩⟩ | ⟨tk', sess, h, bv, km, c, -, h1, h2⟩
    · rw [h1, h2]; simp only [tNext]; exact ⟨p1, p2, p3, p4, p5⟩
    · rw [h1, h2]
      simp only [tNext]
      obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := updB_props s km
      refine ⟨fun h => ?_, fun h => by rw [u3]; exact p2 (u2 ▸ h), fun km' hkm => ?_,
        fun ts hts tk s' h bv km' hst => by rw [u2]; exact p4 ts hts tk s' h bv km' hst,
        fun uk h => by rw [u1]; exact p5 uk h⟩
      · rw [u1] at h
        obtain ⟨q1, q2⟩ := p1 h
        exact ⟨by rw [u7 q2, u5 h, q1], by rw [u2]; exact q2⟩
      · rw [u2] at hkm
        obtain ⟨⟨rec, hrec, hrk⟩, q2, q3⟩ := p3 km' hkm
        refine ⟨⟨rec, by rw [u1]; exact hrec, hrk⟩, ?_, q3⟩
        rw [u3, u6 (by rw [hrec]; simp), q2]
    · rw [h1, h2]
      obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := updB_props s km
      refine ⟨fun h => ?_, fun h => by rw [u3]; exact p2 (u2 ▸ h), fun km' hkm => ?_, ?_,
        fun uk h => by rw [u1]; simp only [tNext] at h; exact p5 uk h⟩
      · rw [u1] at h
        obtain ⟨q1, q2⟩ := p1 h
        exact ⟨by rw [u7 q2, u5 h, q1], by rw [u2]; exact q2⟩
      · rw [u2] at hkm
        obtain ⟨⟨rec, hrec, hrk⟩, q2, q3⟩ := p3 km' hkm
        refine ⟨⟨rec, by rw [u1]; exact hrec, hrk⟩, ?_, fun uk av enc g hst => ?_⟩
        · rw [u3, u6 (by rw [hrec]; simp), q2]
        · simp only [tNext] at hst; exact q3 uk av enc g hst
      · intro ts' hts' tk'' s' h' bv' km' hst'
        rw [u2]
        simp only [tNext] at hts'
        rcases List.mem_or_eq_of_mem_set hts' with h3 | h3
        · exact p4 ts' h3 tk'' s' h' bv' km' hst'
        · subst h3
          injection hst' with _ _ _ _ h5
          simp only [Prod.mk.injEq] at h5
          obtain ⟨rfl, hd⟩ := h5
          simpa using hd
  · intro e s hx z hz
    obtain ⟨hs, hst⟩ := jr_init_mem o ae prm msg hasOPK kind spk tk s z hz
    obtain ⟨p1, p2, p3, p4, p5⟩ := hx
    rw [hs]
    refine ⟨p1, p2, p3, ?_, p5⟩
    intro ts hts tk' s' h bv km hst'
    simp only [openNext, List.mem_append, List.mem_singleton] at hts
    rcases hts with hts | rfl
    · exact p4 ts hts tk' s' h bv km hst'
    · rcases hst with hst | ⟨sess, hst, -⟩ <;> erw [hst] at hst' <;> cases hst'
  · intro e s sid hx
    obtain ⟨p1, p2, p3, p4, p5⟩ := hx
    have hc : (revealNext prm (jrHooks o ae prm msg hasOPK kind spk) e sid).2.challenge =
        e.challenge := by
      unfold revealNext; split
      · rfl
      · split <;> rfl
    refine ⟨p1, p2, fun km hkm => ?_, ?_, fun uk h => p5 uk (by simpa only [hc] using h)⟩
    · obtain ⟨q1, q2, q3⟩ := p3 km hkm
      exact ⟨q1, q2, fun uk av enc g h => q3 uk av enc g (by simpa only [hc] using h)⟩
    · simp only [revealNext]
      rcases hts : e.tSessions[sid]? with _ | ts
      · exact p4
      · rcases hk : ts.key with _ | k <;> simp only [hk]
        · exact p4
        · intro ts' hts' tk' s' h bv km hst
          rcases List.mem_or_eq_of_mem_set hts' with h1 | h1
          · exact p4 ts' h1 tk' s' h bv km hst
          · subst h1
            exact p4 ts (List.mem_of_getElem? hts) tk' s' h bv km hst

end JInv

section Events

variable {uk : AliceLT t Msg} {tk : BobLT t} {d : t.Priv}

/-- The reduction's hooks for the long-term inputs `uk` and `tk` with the signed prekey's private
half replaced by `d`. -/
abbrev odhH (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) :=
  odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)

theorem keyOf_odh {spk : t.Pub}
    (e : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))) :
    keyOf (envMap (H₂ := odhH o ae prm msg hasOPK kind uk tk d) aO (bO d) e) = keyOf e := by
  simp only [keyOf]
  erw [envMap_challenge_state]
  rcases (e.challenge.state : AliceState t Msg (KM t × Bool)) with _ | ⟨_, av, _, g⟩ |
    ⟨_, av, _, g⟩ <;> try rfl
  simp only [aO, aliceOut]
  split <;> rfl

theorem sigBad_odh {spk : t.Pub}
    (e : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))) :
    sigBad kind (scrubSpk d tk) (envMap (H₂ := odhH o ae prm msg hasOPK kind uk tk d) aO (bO d) e) =
      sigBad kind tk e := by
  have hk : sessionKybers (envMap (H₂ := odhH o ae prm msg hasOPK kind uk tk d) aO (bO d) e) =
      sessionKybers e := by
    simp only [sessionKybers, envMap, List.filterMap_map]
    congr 1
    funext ts
    simp only [Function.comp_apply, tsMap]
    rcases (ts.state : BobState t Unit (KM t × Bool)) with _ | _ | _ <;> rfl
  simp only [sigBad, hk]
  erw [envMap_challenge_state]
  rcases (e.challenge.state : AliceState t Msg (KM t × Bool)) with _ | ⟨uk', av, _, g⟩ |
    ⟨uk', av, _, g⟩ <;> try rfl
  all_goals
    simp only [aO, aliceView]
    rcases g with ⟨km, _ | _⟩ <;> rfl

/-- On a state with the pathwise invariant, a session that is a tag partner of Alice in the
reduction is a key-material partner of Alice in the logged scheme. -/
theorem partner_odh_logged {spk : t.Pub}
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (ts : AKE.UAKE.TSession (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)))
    (hts : ts ∈ x.1.tSessions)
    (h : (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)).partner
      (aO x.1.challenge.state) (bO d ts.state)) :
    (loggedPartnering o ae prm msg hasOPK kind false).partner
      (mapA Prod.fst x.1.challenge.state) (mapB id Prod.fst ts.state) := by
  obtain ⟨uk', av, enc, tk', s', h', bv, g, hA, hB, had⟩ := h
  rcases hsa : (x.1.challenge.state : AliceState t Msg (KM t × Bool)) with uk₀ | ⟨uk₀, av₀, enc₀,
      gA⟩ |
    ⟨uk₀, av₀, enc₀, gA⟩ <;> rw [hsa] at hA <;> simp only [aO, reduceCtorEq] at hA
  rcases hsb : (ts.state : BobState t Unit (KM t × Bool)) with _ | ⟨tk₀, s₀, h₀⟩ |
    ⟨tk₀, s₀, h₀, bv₀, gB⟩ <;> rw [hsb] at hB <;> simp only [bO, reduceCtorEq] at hB
  injection hA with hA1 hA2 hA3 hA4
  injection hB with hB1 hB2 hB3 hB4 hB5
  subst hA4
  have hf : gB.2 = true := hB5
  obtain ⟨kmB, fB⟩ := gB
  simp only at hf
  subst hf
  have hc := hP.2.2.2.1 ts hts tk₀ s₀ h₀ bv₀ kmB hsb
  have hg := (hP.2.2.1 kmB hc).2.2 uk₀ av₀ enc₀ gA (Or.inr hsa)
  subst hg
  refine ⟨uk₀, av₀, enc₀, tk₀, s₀, h₀, bv₀, kmB, rfl, rfl, ?_⟩
  rw [← hA2, ← hB4] at had
  simpa [scrubBase, scrubVS, aliceAD, bobAD, scrubPS] using had

end Events

section Step

variable (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- The handler of the `GenODH` reductions in the game of the world `real`, for the long-term
inputs `uk` and `tk` with the signed prekey's private half replaced by `d`. -/
noncomputable abbrev compO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv) (real : Bool) :=
  compI (prm := prm) (godhImpl o good tk.spk real)
    (odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk)) (scrubSpk d tk)

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq C] in
theorem compI_inr_run {ιS : Type} {S : OracleSpec.{0, 0} ιS} {R G η τ : Type}
    (Jg : QueryImpl S (StateT G ProbComp))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (unifSpec + S)))) (tk : BobLT t)
    (op : AKE.UAKE.Op (UMsg t C)) (e : AKE.UAKE.Env (uakeSim prm H)) (r : R) (g : G) :
    ((compI (prm := prm) Jg H tk) (Sum.inr op)).run ((e, r), g) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (AEAD.withUnif Jg)
          ((fun z => (z.1.1, (z.1.2, z.2))) <$>
            ((AKE.UAKE.opImpl (uakeSim prm H) tk op).run e).run r)).run g := rfl

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq C] in
theorem compI_inl_run {ιS : Type} {S : OracleSpec.{0, 0} ιS} {R G η τ : Type}
    (Jg : QueryImpl S (StateT G ProbComp))
    (H : Hooks t Msg C η τ (StateT R (OracleComp (unifSpec + S)))) (tk : BobLT t) (u : ℕ)
    (x : (AKE.UAKE.Env (uakeSim prm H) × R) × G) :
    ((compI (prm := prm) Jg H tk) (Sum.inl u)).run x =
      (fun a => (a, x)) <$> (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) := by
  rcases x with ⟨⟨e, r⟩, g⟩
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, AKE.UAKE.oracleImpl, StateT.run_lift,
    liftM, monadLift, MonadLift.monadLift, liftS_run]

/-- **Every step** of the joint world, mapped to the reduction, has the distribution of the step
of `odhRed` in the real game, from a state with `JInv`. -/
theorem jr_odh_step (hAG : AgreeGood o valid good) (hDG : DecapsGood o good)
    (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (hik : valid tk.ik) (hspk : valid tk.spk) (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t)) (hx : JInv o ae prm msg hasOPK kind valid tk x) :
    Prod.map id (toOdh o ae prm msg hasOPK kind d) <$>
        ((flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk) q).run x =ᵈ
      ((compO o ae prm msg hasOPK kind good uk tk d true) q).run
        (toOdh o ae prm msg hasOPK kind d x) := by
  rcases x with ⟨e, s⟩
  rcases q with u | op
  · rw [flatImpl_inl_run, toOdh, compI_inl_run, Functor.map_map]
    rfl
  rcases op with _ | ⟨sid, w⟩ | sid | w
  · rw [flatImpl_inr_run, toOdh, compI_inr_run, opImpl_openT_run, opImpl_openT_run]
    refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ (by
      rw [init_odh o ae prm msg hasOPK kind uk tk d (godhImpl o good tk.spk true) s]; exact
          EvalDistEq.rfl)
      fun z _ => ?_
    have h := openNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
      aO (bO d) e z.1
    refine ⟨congrArg Prod.fst h, ?_⟩
    have h2 := congrArg Prod.snd h
    simp only [Prod.map, id] at h2
    simp only [toOdh, h2]
  · rw [flatImpl_inr_run, toOdh, compI_inr_run, opImpl_stepT_run, opImpl_stepT_run,
      envMap_tSessions_getElem?]
    rcases h : e.tSessions[sid]? with _ | ts
    · simp
      exact EvalDistEq.rfl
    rcases hk : ts.key with _ | k
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bO d) ts).key = none := hk
      simp only [Option.map_some, hk', hk]
      refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ (by
        erw [bob_odh o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk d hik hspk
          (godhImpl o good tk.spk true) (fun _ => rfl) ts.state
          (fun tk' s' h' hst => hx.2.1 ts (List.mem_of_getElem? h) tk' s' h' hst) w s hx.2.2]
        exact EvalDistEq.rfl) fun z _ => ?_
      have h1 := tNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        aO (bO d) (bobOut_bO d) e sid ts w z.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [toOdh, h2]
    · have hk' : (tsMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
          (bO d) ts).key = some k := hk
      simp only [Option.map_some, hk', hk]
      simp
      exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, toOdh, compI_inr_run, opImpl_revealT_run, opImpl_revealT_run,
      ← revealNext_envMap aO (bO d)]
    simp
    exact EvalDistEq.rfl
  · rw [flatImpl_inr_run, toOdh, compI_inr_run, opImpl_stepChallenge_run,
      opImpl_stepChallenge_run, envMap_challengeDone]
    rcases hd : e.challengeDone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine SigBad.joint_step _ _ _ _ _ _ _ _ _ _ (by
        erw [alice_odh o ae prm msg hasOPK kind valid good hAG uk tk d e.challenge.state
          (fun uk' h => (hx.1 uk' h).1) w s (fun uk' h => (hx.1 uk' h).2)]
        exact EvalDistEq.rfl) fun z _ => ?_
      have h1 := chalNext_envMap (H₂ := odhHooks o ae prm msg hasOPK kind uk (scrubSpk d tk))
        aO (bO d) e w z.1
      refine ⟨congrArg Prod.fst h1, ?_⟩
      have h2 := congrArg Prod.snd h1
      simp only [Prod.map, id] at h2
      simp only [toOdh, h2]
    · simp only [↓reduceIte]
      exact EvalDistEq.rfl

end Step

section Stages2

variable (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- A stage of the joint world maps to the stage of the logged scheme. -/
theorem stage_logged (spk : t.Pub) (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) :
    Prod.map id (toLogged o ae prm msg hasOPK kind) <$>
        (simulateQ (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk) oa).run x =
      (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk) oa).run
        (toLogged o ae prm msg hasOPK kind x) :=
  Proj.proj_sim _ _ (fun _ => True) _ (fun _ _ _ _ _ => trivial)
    (fun q y _ => jr_logged_step o ae prm msg hasOPK kind spk tk q y) oa x trivial

/-- A stage of the joint world maps to the stage of `odhRed` in the real game, in distribution,
from a state with `JInv`. -/
theorem stage_odh (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t)) (hx : JInv o ae prm msg hasOPK kind valid tk x) :
    Prod.map id (toOdh o ae prm msg hasOPK kind d) <$>
        (simulateQ (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind tk.spk.1) tk) oa).run
          x =ᵈ
      (simulateQ (compO o ae prm msg hasOPK kind good uk tk d true) oa).run
        (toOdh o ae prm msg hasOPK kind d x) :=
  Proj.proj_sim_dist _ _ (JInv o ae prm msg hasOPK kind valid tk) _
    (fun q y hy z hz => jinv_step o ae prm msg hasOPK kind valid hEC tk hlr _ q y hy z hz)
    (fun q y hy => jr_odh_step o ae prm msg hasOPK kind valid good hAG hDG hDR uk tk d hik hspk q y
      hy) oa x hx

/-- The pathwise invariant holds along a stage of the joint world. -/
theorem stage_pinv (spk : t.Pub) (tk : BobLT t) {α : Type}
    (oa : OracleComp (unifSpec + AKE.UAKE.oracleSpec t.Key (UMsg t C)) α)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk)) ×
      (UAKELog t × Ghost t)) (hx : PInv o ae prm msg hasOPK kind x) :
    ∀ z ∈ support ((simulateQ (flatImpl (prm := prm) (jrHooks o ae prm msg hasOPK kind spk) tk)
      oa).run x), PInv o ae prm msg hasOPK kind z.2 :=
  simulateQ_run_preserves_inv_of_query _ _
    (fun q y hy z hz => pinv_step o ae prm msg hasOPK kind tk spk q y hy z hz) oa x hx

/-- The initial ghost: the empty game state and no challenge keys. -/
def ghost₀ : Ghost t := (⟨[], none, false⟩, none)

theorem pinv_init (spk : t.Pub) (uk : AliceLT t Msg) :
    PInv o ae prm msg hasOPK kind
      ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))),
        ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t))) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun km h => by simp [ghost₀] at h,
    fun ts hts => by simp [initE] at hts, fun _ _ => rfl⟩

theorem jinv_init (spk : t.Pub) (uk : AliceLT t Msg) (tk : BobLT t) (huk : valid uk.ik) :
    JInv o ae prm msg hasOPK kind valid tk
      ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))),
        ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t))) :=
  ⟨fun uk' h => by
      simp only [initE] at h; cases h; exact ⟨huk, rfl, rfl⟩,
    fun ts hts => by simp [initE] at hts, fun km h => by simp [ghost₀] at h⟩

theorem toOdh_init (d : t.Priv) (uk' : AliceLT t Msg) (tk : BobLT t) (spk : t.Pub) (uk : AliceLT t
    Msg) :
    toOdh o ae prm msg hasOPK kind d
        (H := odhH o ae prm msg hasOPK kind uk' tk d)
        ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))),
          ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t))) =
      ((initE uk, RedState.init), ⟨[], none, false⟩) := rfl

theorem toLogged_init (spk : t.Pub) (uk : AliceLT t Msg) :
    toLogged o ae prm msg hasOPK kind
        ((initE uk : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind spk))),
          ((⟨none, []⟩ : UAKELog t), (ghost₀ : Ghost t))) =
      (initE uk, ⟨none, []⟩) := rfl

end Stages2

section ForgeReal

variable (valid : EC t → Prop) (good : t.Bytes → Prop)

/-- The forgery event of the logged challenge stage. -/
def forgeL (tk : BobLT t)
    (z : AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind false) × UAKELog t) : Prop :=
  (simForge (loggedPartnering o ae prm msg hasOPK kind false) (crOf z.1) z.1 &&
    !(sigBad kind tk z.1 || preHit z.2)) = true

/-- The score of `odhRed₅` with the game's mark, on its state. -/
def forgeO (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (w : (AKE.UAKE.Env (uakeSim prm (odhH o ae prm msg hasOPK kind uk tk d)) × RedState t) ×
      GODHState t) : Prop :=
  (simForge (tagPartnering prm (odhH o ae prm msg hasOPK kind uk tk d)) (crOf w.1.1) w.1.1 &&
    !sigBad kind (scrubSpk d tk) w.1.1 && !w.2.hit) = true

open Classical in
/-- **Pathwise inclusion of the forgery events.** On a state of the joint world with the
pathwise invariant, the logged forgery event implies the score of `odhRed₅`. -/
theorem forge_event (uk : AliceLT t Msg) (tk : BobLT t) (d : t.Priv)
    (x : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t)) (hP : PInv o ae prm msg hasOPK kind x)
    (h : forgeL o ae prm msg hasOPK kind tk (toLogged o ae prm msg hasOPK kind x)) :
    forgeO o ae prm msg hasOPK kind uk tk d (toOdh o ae prm msg hasOPK kind d x) := by
  obtain ⟨e, s⟩ := x
  simp only [forgeL, forgeO, toLogged, toOdh, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff] at h ⊢
  obtain ⟨hf, hsb, hph⟩ := h
  have hsb' : sigBad kind tk e = false := by
    rw [← EnvMap.sigBad_envMap (H₂ := loggedHooks o ae prm msg hasOPK kind false) id Prod.fst
      Prod.fst kind tk e]
    exact hsb
  refine ⟨⟨?_, by rw [sigBad_odh]; exact hsb'⟩, ?_⟩
  · simp only [simForge, crOf, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hf ⊢
    have hK : (keyOf (envMap (H₂ := loggedHooks o ae prm msg hasOPK kind false) (mapA Prod.fst)
        (mapB id Prod.fst) e)) = keyOf e := by
      simp only [keyOf]
      erw [envMap_challenge_state, Erasure.aliceOut_mapA]
    rw [hK] at hf
    have hf2 := of_decide_eq_false hf.2
    refine ⟨by rw [keyOf_odh]; exact hf.1, decide_eq_false fun ha => hf2 ?_⟩
    obtain ⟨ts', hts', hk, hp, ht⟩ := ha
    simp only [envMap, List.mem_map] at hts'
    obtain ⟨ts, hts, rfl⟩ := hts'
    refine ⟨tsMap (mapB id Prod.fst) ts, ?_, hk, ?_, ht⟩
    · simp only [envMap, List.mem_map]; exact ⟨ts, hts, rfl⟩
    · exact partner_odh_logged o ae prm msg hasOPK kind (e, s) hP ts hts hp
  · rcases hh : s.2.1.hit with _ | _
    · rfl
    · exfalso
      have hc : s.2.1.chal ≠ none := fun hc => by rw [hP.2.1 hc] at hh; cases hh
      obtain ⟨km, hkm⟩ := Option.ne_none_iff_exists'.1 hc
      obtain ⟨⟨rec, hrec, hrk⟩, hhit, -⟩ := hP.2.2.1 km hkm
      rw [hh] at hhit
      have hrec' : s.1.alice = some rec := hrec
      have hhit' : decide (km ∈ s.1.pre) = true := hhit.symm
      have : preHit s.1 = true := by
        simp only [preHit, hrec', hrk]
        exact hhit'
      rw [this] at hph; cases hph

/-- **The forgery stage**, for fixed long-term inputs: the logged forgery event has at most the
probability of the score of `odhRed₅` in the real game, with the signed prekey's private half
replaced by any `d`. -/
theorem forge_stage_le (hEC : EcKeysValid o valid) (hAG : AgreeGood o valid good)
    (hDG : DecapsGood o good) (hDR : DeriveReturns o good) (uk : AliceLT t Msg) (tk : BobLT t)
    (d : t.Priv) (huk : valid uk.ik) (hik : valid tk.ik) (hspk : valid tk.spk)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false) tk)
        (A.challenge uk none)).run (initE uk, ⟨none, []⟩)}[
        forgeL o ae prm msg hasOPK kind tk z.2] ≤
      Pr{let w ← (simulateQ (compO o ae prm msg hasOPK kind good uk tk d true)
        (A.challenge uk none)).run ((initE uk, RedState.init), ⟨[], none, false⟩)}[
        forgeO o ae prm msg hasOPK kind uk tk d w.2] := by
  let x₀ : AKE.UAKE.Env (uakeSim prm (jrHooks o ae prm msg hasOPK kind tk.spk.1)) ×
      (UAKELog t × Ghost t) := (initE uk, (⟨none, []⟩, ghost₀))
  have hL := stage_logged o ae prm msg hasOPK kind tk.spk.1 tk (A.challenge uk none) x₀
  have hO := stage_odh o ae prm msg hasOPK kind valid good hEC hAG hDG hDR uk tk d hik hspk hlr
    (A.challenge uk none) x₀ (jinv_init o ae prm msg hasOPK kind valid tk.spk.1 uk tk huk)
  rw [toLogged_init] at hL
  rw [toOdh_init] at hO
  rw [← hL, ← EvalDistEq.prEvent_eq hO, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  exact forge_event o ae prm msg hasOPK kind uk tk d z.2
    (stage_pinv o ae prm msg hasOPK kind tk.spk.1 tk _ x₀
      (pinv_init o ae prm msg hasOPK kind tk.spk.1 uk) z hz) h

end ForgeReal

section Exp

variable (good : t.Bytes → Prop)

/-- The long-term inputs of the reductions and of the logged scheme for the setup draws. -/
def ukOf (ikA ikB : EC t) : AliceLT t Msg := ⟨ikA, ikB.1, msg⟩

/-- `GenODH` for `odhRed₅`: the game's key pair `b`, the reduction's setup draws, the challenge
stage of the composed handler, and the score with the game's mark. -/
theorem odhExp₅_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind))
    (real : Bool) :
    GenODHExp o good (odhRed₅ o ae prm msg hasOPK kind A) real = (do
      let b ← o.ecKeys
      let dummy ← o.ecKeys
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC b.1)
      let lr ← lastResortDraw o kind ikB
      let tk : BobLT t := ⟨ikB, b, σ, lr⟩
      let w ← (simulateQ (compO o ae prm msg hasOPK kind good (ukOf msg ikA ikB) tk dummy.2 real)
        (A.challenge (ukOf msg ikA ikB) none)).run
          ((initE (ukOf msg ikA ikB), RedState.init), ⟨[], none, false⟩)
      pure (simForge (tagPartnering prm (odhH o ae prm msg hasOPK kind (ukOf msg ikA ikB) tk
          dummy.2)) (crOf w.2.1.1) w.2.1.1 && !sigBad kind (scrubSpk dummy.2 tk) w.2.1.1 &&
        !w.2.2.hit)) := by
  unfold GenODHExp odhRed₅
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun b => ?_
  have hl : ∀ {α : Type} (x : ProbComp α) (g : GODHState t),
      (simulateQ (AEAD.withUnif (godhImpl o good b real))
        (liftM x : OracleComp (GODHSpec t) α)).run g = (fun a => (a, g)) <$> x :=
    fun x g => Lift.run_withUnif_liftComp _ x g
  simp only [hl, bind_map_left, bind_assoc]
  refine bind_congr fun dummy => bind_congr fun ikA => bind_congr fun ikB =>
    bind_congr fun σ => bind_congr fun lr => ?_
  rw [SigBad.simChallenge_joint (H := odhHooks o ae prm msg hasOPK kind ⟨ikA, ikB.1, msg⟩
    ⟨ikB, (b.1, dummy.2), σ, lr⟩) (uk := ⟨ikA, ikB.1, msg⟩) (tk := ⟨ikB, (b.1, dummy.2), σ, lr⟩)
    (hsetup := rfl)]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind]
  rfl

/-- The forgery experiment of the Diffie-Hellman notion as the setup draws and the logged
challenge stage. -/
theorem forgeExp_eq (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .dh A}[b = true] = prEvent (do
      let ikA ← o.ecKeys
      let ikB ← o.ecKeys
      let spk ← o.ecKeys
      let σ ← o.sign ikB.2 (o.encodeEC spk.1)
      let lr ← lastResortDraw o kind ikB
      let z ← (simulateQ (flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind false)
        ⟨ikB, spk, σ, lr⟩) (A.challenge (ukOf msg ikA ikB) none)).run
          (initE (ukOf msg ikA ikB), ⟨none, []⟩)
      pure (forgeL o ae prm msg hasOPK kind ⟨ikB, spk, σ, lr⟩ z.2)) := by
  unfold forgeGoodExp
  rw [simChallenge_logged]
  have hs : (loggedHooks o ae prm msg hasOPK kind (decide (Notion.dh = .pq))).setup.run
      (⟨none, []⟩ : UAKELog t) = (fun a => (a, (⟨none, []⟩ : UAKELog t))) <$> uakeSetup o msg kind
          :=
    liftM_run_st _ _
  simp only [chNF, hs, uakeSetup, map_bind, bind_map_left, bind_assoc, map_pure, pure_bind]
  rfl

/-- **Forgery, real world.** The forgery probability of the Diffie-Hellman notion is at most the
probability that `odhRed₅` wins the real `GenODH` game. -/
theorem forgeGood_le_real (valid : EC t → Prop) (shape : PQ t → Prop) (cipher : t.CT → Prop)
    (h : ModelReqs o valid shape good cipher) (hDG : DecapsGood o good)
    (A : AKE.UAKE.Adversary (uakeInitiator o ae prm msg hasOPK kind)) :
    Pr{let b ← forgeGoodExp o ae prm msg hasOPK kind .dh A}[b = true] ≤
      Pr{let b ← GenODHExp o good (odhRed₅ o ae prm msg hasOPK kind A) true}[b = true] := by
  rw [forgeExp_eq, odhExp₅_eq]
  simp only [map_bind, map_pure]
  -- move the signed prekey draw to the front
  rw [Experiments.pe_congr _ _ _ fun ikA => prEvent_bind_bind_swap _ _ _,
    prEvent_bind_bind_swap]
  -- add the placeholder draw
  rw [← Experiments.pe_congr _ (fun _ => _) _ fun b => Experiments.pe_const o.ecKeys _]
  refine prEvent_bind_mono_of_support _ _ _ fun b hb => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun dummy _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun ikA hA => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun ikB hB => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun σ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun lr hlr => ?_
  have hlr' := (SigBad.lastResortDraw_mem o kind ikB lr hlr).1
  have := forge_stage_le o ae prm msg hasOPK kind valid good h.ecValid h.agreeGood hDG
    h.deriveReturns (ukOf msg ikA ikB) ⟨ikB, b, σ, lr⟩ dummy.2 (h.ecValid _ hA) (h.ecValid _ hB)
    (h.ecValid _ hb) (fun pq σ' hl => hlr' pq σ' hl) A
  simpa only [bind_pure_comp, forgeO] using this

end Exp

end Joint

end

end DH.Coupling

end Protocols.Models.PQXDHGen.UAKE

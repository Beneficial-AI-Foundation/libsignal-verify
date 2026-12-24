/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Replay

/-!
# Intermediate `ProbComp` games: threaded generator with and without the replay store

This file defines the two intermediate `ProbComp` experiments between the code-side experiment
`codeExp` and the frozen model experiment `PartneredExp` over `uakeInitiator`:

* `storeHooks`, `storePartnering`, `threadedStoreExp`: model-level hooks at
  `codeOps P.withCodeKeygen` in `StateT (CodeShared Rand) ProbComp`, keeping both Alice's threaded
  generator state (`codeAliceDraw` + `stateAt`) and the last-resort replay store `used`.
* `threadedHooks`, `threadedExp`: model-level hooks at `codeOps P.withCodeKeygen` in
  `StateT Rand ProbComp`, keeping Alice's threaded generator state after dropping the replay store
  into `dropReplays`.

`threadedStoreExp_eq_dropReplays` states exact equality of winning probabilities between
`threadedStoreExp ... A` and `threadedExp ... (dropReplays kind A)`. The store-contract lemmas
`storeHooks_bobKeys_used`, `storeHooks_bobEnc_used`, `storeStepT_reject_used`,
`storeOpImpl_used_prefix`, and `threadedStoreExp_post_used_persists` establish the `ProbComp`
counterparts of the replay-store invariants of `Experiment.lean`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering storesOf trustOf aliceTry bobTry openDraw uakeSetup
  bundleOf wireOf)

namespace Protocols.PQXDH

noncomputable section

open scoped Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- Model-side hooks at `codeOps P.withCodeKeygen` in `StateT (CodeShared Rand) ProbComp`,
retaining both Alice's threaded generator state and the last-resort replay store. -/
def storeHooks [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) :
    Hooks codeTypes Msg C Unit (Option ReplayKey) (StateT (CodeShared Rand) ProbComp) where
  setup := StateT.lift (uakeSetup (codeOps P.withCodeKeygen) msg kind)
  openT tk := StateT.lift ((fun s? => s?.map fun s => (s, ())) <$>
    openDraw (codeOps P.withCodeKeygen) hasOPK kind tk)
  bobKeys tk s _ w :=
    match bobTry (codeOps P.withCodeKeygen) prm tk s w with
    | .ok (some bv) =>
        if kind = .lastResort then do
          let st ← get
          if (replayKey w).any (· ∈ st.used) then pure none
          else pure (some (bv, replayKey w))
        else pure (some (bv, replayKey w))
    | _ => pure none
  bobDec _ k ad c := pure (P.aead.decrypt k.chain ad c)
  bobEnc g k ad m := do
    let c ← StateT.lift (P.aead.encrypt k.pqr ad m)
    if kind = .lastResort then
      modify fun st => { st with used := st.used ++ g.toList }
    pure c
  alice uk B := do
    let st ← get
    let (key, enc) := codeAliceDraw P B.kyber st.gen
    let (res, exit) := Protocols.Models.PQXDHGen.aliceStep (codeOps P.withCodeKeygen) prm.a prm.b
      (trustOf uk B) (.ok uk.ik) (.ok none) B key enc
    set { st with gen := stateAt P B.kyber st.gen exit }
    match res with
    | .ok av => pure (some (av, enc, none))
    | .error _ => pure none
  aliceEnc _ k ad m := StateT.lift (P.aead.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (P.aead.decrypt k.pqr ad c)

/-- Model-side hooks at `codeOps P.withCodeKeygen` in `StateT Rand ProbComp`, threading only
Alice's generator state without a replay store. -/
def threadedHooks [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) :
    Hooks codeTypes Msg C Unit Unit (StateT Rand ProbComp) where
  setup := StateT.lift (uakeSetup (codeOps P.withCodeKeygen) msg kind)
  openT tk := StateT.lift ((fun s? => s?.map fun s => (s, ())) <$>
    openDraw (codeOps P.withCodeKeygen) hasOPK kind tk)
  bobKeys tk s _ w := pure (match bobTry (codeOps P.withCodeKeygen) prm tk s w with
    | .ok (some bv) => some (bv, ())
    | _ => none)
  bobDec _ k ad c := pure (P.aead.decrypt k.chain ad c)
  bobEnc _ k ad m := StateT.lift (P.aead.encrypt k.pqr ad m)
  alice uk B := do
    let r ← get
    let (key, enc) := codeAliceDraw P B.kyber r
    let (res, exit) := Protocols.Models.PQXDHGen.aliceStep (codeOps P.withCodeKeygen) prm.a prm.b
      (trustOf uk B) (.ok uk.ik) (.ok none) B key enc
    set (stateAt P B.kyber r exit)
    match res with
    | .ok av => pure (some (av, enc, ()))
    | .error _ => pure none
  aliceEnc _ k ad m := StateT.lift (P.aead.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (P.aead.decrypt k.pqr ad c)

/-- Partnering for `uakeSim prm (storeHooks ...)`, pulled back from `genPartnering` along
`EnvMap.mapA` and `EnvMap.mapB`. -/
def storePartnering [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) :
    AKE.UAKE.Partnering (uakeSim prm (storeHooks P prm msg hasOPK kind)) where
  partner sa sb := (genPartnering (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind).partner
    (Protocols.Models.PQXDHGen.UAKE.EnvMap.mapA (fun _ => ()) sa)
    (Protocols.Models.PQXDHGen.UAKE.EnvMap.mapB id (fun _ => ()) sb)

/-- Intermediate `ProbComp` experiment with threaded generator and replay store. -/
def threadedStoreExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) : ProbComp Bool := do
  let R₀ ← P.coins
  (AKE.UAKE.PartneredExp (ProbCompLift.ofMonadLift (StateT (CodeShared Rand) ProbComp))
    (storePartnering P prm msg hasOPK kind) A.reindex).run' ⟨R₀, []⟩

/-- Intermediate `ProbComp` experiment with threaded generator and no replay store. -/
def threadedExp [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind)) :
    ProbComp Bool := do
  let R₀ ← P.coins
  let πT : AKE.UAKE.Partnering (uakeSim prm (threadedHooks P prm msg hasOPK kind)) :=
    ⟨(genPartnering (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind).partner⟩
  (AKE.UAKE.PartneredExp (ProbCompLift.ofMonadLift (StateT Rand ProbComp)) πT A'.reindex).run' R₀

/-! ### Replay-store contract lemmas for `storeHooks` -/

/-- `storeHooks.bobKeys` is read-only on `used`. -/
theorem storeHooks_bobKeys_used [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (tk : BobLT codeTypes) (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes)
    (w : Wire codeTypes) (σ : CodeShared Rand) :
    ∀ p ∈ support (((storeHooks P prm msg hasOPK kind).bobKeys tk s () w).run σ),
      p.2.used = σ.used := by
  intro p hp
  dsimp only [storeHooks] at hp
  cases hbob : bobTry (codeOps P.withCodeKeygen) prm tk s w with
  | error e =>
    simp only [hbob, StateT.run_pure, MonadAttach.mem_support_pure] at hp
    subst hp; rfl
  | ok opt =>
    cases opt with
    | none =>
      simp only [hbob, StateT.run_pure, MonadAttach.mem_support_pure] at hp
      subst hp; rfl
    | some bv =>
      simp only [hbob] at hp
      by_cases hk : kind = .lastResort
      · simp only [hk, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hp
        split_ifs at hp <;>
          · rw [StateT.run_pure, MonadAttach.mem_support_pure] at hp
            subst hp; rfl
      · simp only [hk, ↓reduceIte, StateT.run_pure, MonadAttach.mem_support_pure] at hp
        subst hp; rfl

/-- `storeHooks.bobEnc` appends `g.toList` to `used` when `kind = .lastResort` and leaves `used`
unchanged otherwise. -/
theorem storeHooks_bobEnc_used [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (g : Option ReplayKey) (k : Keys codeTypes) (ad : ECPub × ECPub × PQPub) (m : Msg)
    (σ : CodeShared Rand) :
    ∀ p ∈ support (((storeHooks P prm msg hasOPK kind).bobEnc g k ad m).run σ),
      p.2.used = if kind = .lastResort then σ.used ++ g.toList else σ.used := by
  intro p hp
  dsimp only [storeHooks] at hp
  rw [StateT.run_bind, MonadAttach.mem_support_bind] at hp
  obtain ⟨⟨c, σ₁⟩, h1, h2⟩ := hp
  rw [StateT.run_lift, MonadAttach.mem_support_bind] at h1
  obtain ⟨c', -, h1eq⟩ := h1
  rw [MonadAttach.mem_support_pure] at h1eq
  injection h1eq with _ hσ₁
  subst hσ₁
  by_cases hk : kind = .lastResort
  · simp only [hk, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
      MonadAttach.mem_support_pure] at h2
    subst h2; simp [hk]
  · simp only [hk, ↓reduceIte, StateT.run_pure, MonadAttach.mem_support_pure] at h2
    subst h2; simp [hk]

/-- A rejected responder step under `storeHooks` leaves `used` unchanged. -/
theorem storeStepT_reject_used [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (st : BobState codeTypes Unit (Option ReplayKey)) (w : UMsg codeTypes C)
    (σ : CodeShared Rand) :
    ∀ p ∈ support (((uakeSim prm (storeHooks P prm msg hasOPK kind)).T.step st w).run σ),
      p.1 = .reject → p.2.used = σ.used := by
  intro ⟨sr, σ'⟩ hp hrej
  suffices hmain :
      ∀ (sr : AKE.UAKE.Party.StepResult (BobState codeTypes Unit (Option ReplayKey))
          (UMsg codeTypes C)) (σ' : CodeShared Rand),
        (sr, σ') ∈ support (((Protocols.Models.PQXDHGen.UAKE.recipient prm
          (storeHooks P prm msg hasOPK kind)).step st w).run σ) →
        sr = .reject → σ'.used = σ.used from hmain sr σ' hp hrej
  intro sr σ' hp hrej
  cases st with
  | dead =>
    dsimp only [Protocols.Models.PQXDHGen.UAKE.recipient] at hp
    rw [StateT.run_pure] at hp
    erw [MonadAttach.mem_support_pure] at hp
    exact congrArg (fun x => x.2.used) hp
  | done tk s h bv g =>
    dsimp only [Protocols.Models.PQXDHGen.UAKE.recipient] at hp
    rw [StateT.run_pure] at hp
    erw [MonadAttach.mem_support_pure] at hp
    exact congrArg (fun x => x.2.used) hp
  | awaiting tk s h =>
    cases w with
    | bundle B =>
      dsimp only [Protocols.Models.PQXDHGen.UAKE.recipient] at hp
      rw [StateT.run_pure] at hp
      erw [MonadAttach.mem_support_pure] at hp
      exact congrArg (fun x => x.2.used) hp
    | confirmation c =>
      dsimp only [Protocols.Models.PQXDHGen.UAKE.recipient] at hp
      rw [StateT.run_pure] at hp
      erw [MonadAttach.mem_support_pure] at hp
      exact congrArg (fun x => x.2.used) hp
    | initial wire c =>
      dsimp only [Protocols.Models.PQXDHGen.UAKE.recipient] at hp
      rw [StateT.run_bind] at hp
      erw [MonadAttach.mem_support_bind] at hp
      obtain ⟨⟨bk, σ₁⟩, hbk, hrest⟩ := hp
      have hσ₁ : σ₁.used = σ.used :=
        storeHooks_bobKeys_used P prm msg hasOPK kind tk s wire σ (bk, σ₁) hbk
      cases bk with
      | none =>
        rw [StateT.run_pure] at hrest
        erw [MonadAttach.mem_support_pure] at hrest
        exact (congrArg (fun x => x.2.used) hrest).trans hσ₁
      | some pbg =>
        obtain ⟨bv, g⟩ := pbg
        rw [StateT.run_bind] at hrest
        erw [MonadAttach.mem_support_bind] at hrest
        obtain ⟨⟨dec, σ₂⟩, hdec, hrest2⟩ := hrest
        dsimp only [storeHooks] at hdec
        rw [StateT.run_pure] at hdec
        erw [MonadAttach.mem_support_pure] at hdec
        injection hdec with _ hσ₂
        subst hσ₂
        cases dec with
        | none =>
          rw [StateT.run_pure] at hrest2
          erw [MonadAttach.mem_support_pure] at hrest2
          exact (congrArg (fun x => x.2.used) hrest2).trans hσ₁
        | some m =>
          rw [StateT.run_bind] at hrest2
          erw [MonadAttach.mem_support_bind] at hrest2
          obtain ⟨⟨c', σ₃⟩, _, hrest3⟩ := hrest2
          rw [StateT.run_pure] at hrest3
          erw [MonadAttach.mem_support_pure] at hrest3
          injection hrest3 with hsr _
          rw [hsr] at hrej
          cases hrej

/-- Every oracle operation under `storeHooks` only extends `used`, and only a responding `.stepT`
returning `.inl _` can append to `used`. -/
theorem storeOpImpl_used_prefix [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (tk : BobLT codeTypes) (op : AKE.UAKE.Op (UMsg codeTypes C))
    (env : AKE.UAKE.Env (uakeSim prm (storeHooks P prm msg hasOPK kind)))
    (σ : CodeShared Rand) :
    ∀ p ∈ support (((AKE.UAKE.opImpl (uakeSim prm (storeHooks P prm msg hasOPK kind)) tk op).run
      env).run σ),
      (∃ ext, p.2.used = σ.used ++ ext) ∧
      (match op, p.1.1 with
       | .stepT _ _, .inl _ => True
       | _, _ => p.2.used = σ.used) := by
  sorry

/-- `used` only extends during `finalizePartnered` and persists from `challengeSession` into
`finalizePartnered` inside `PartneredExp` under `storeHooks`. -/
theorem threadedStoreExp_post_used_persists [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary (uakeSim prm (storeHooks P prm msg hasOPK kind))) :
    let liftS := ProbCompLift.ofMonadLift (StateT (CodeShared Rand) ProbComp)
    let πS := storePartnering P prm msg hasOPK kind
    (∀ st cr b K1 (σ₁ : CodeShared Rand),
      ∀ p ∈ support ((AKE.UAKE.finalizePartnered liftS πS A' st cr b K1).run σ₁),
        ∃ ext, p.2.used = σ₁.used ++ ext) ∧
    (∀ (σ₀ : CodeShared Rand),
      ∀ p ∈ support ((AKE.UAKE.PartneredExp liftS πS A').run σ₀),
        ∃ uk tk σs cr st b σ₁,
          ((uk, tk), σs) ∈ support ((uakeSim prm (storeHooks P prm msg hasOPK kind)).setup.run σ₀) ∧
          ((cr, st), σ₁) ∈ support ((AKE.UAKE.challengeSession liftS A' uk tk).run σs) ∧
          (p = (true, σ₁) ∨
            ∃ K1, p ∈ support ((AKE.UAKE.finalizePartnered liftS πS A' st cr b K1).run σ₁) ∧
              ∃ ext, p.2.used = σ₁.used ++ ext)) := by
  sorry

/-- Exact equivalence between the replay-store experiment `threadedStoreExp` on `A` and the
store-free experiment `threadedExp` on `dropReplays kind A`. -/
theorem threadedStoreExp_eq_dropReplays [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) :
    let A' := dropReplays kind (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator
      (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) A
    Pr{let b ← threadedStoreExp P prm msg hasOPK kind cc A}[b = true] =
      Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true] := by
  sorry

end

end Protocols.PQXDH

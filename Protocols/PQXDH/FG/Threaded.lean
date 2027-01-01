/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.FG.Replay

/-!
# Intermediate `ProbComp` FG experiments: threaded generator with and without the replay store

This file defines the two intermediate `ProbComp` FG experiments between the code-side
experiment `fgCodeExp` and the abstract model experiment `AKE.FG.Exp ... fgModelScheme`:

* `fgStoreHooks` / `fgThreadedStoreExp`: model-level hooks at `codeOps P.toParams.withCodeKeygen`
  in `StateT (FGCodeShared Rand n_p) ProbComp`, keeping both Alice's threaded generator state
  (`codeAliceDraw` + `stateAt`) and the per-user reduced-mode replay store `used`.
* `fgThreadedHooks` / `fgThreadedExp`: model-level hooks at `codeOps P.toParams.withCodeKeygen`
  in `StateT Rand ProbComp`, keeping only Alice's threaded generator state after lifting the
  replay store into `fgDropReplays`.

`fgThreadedStoreExp_eq_dropReplays` equates the winning probabilities of `fgThreadedStoreExp`
on `A` and `fgThreadedExp` on `fgDropReplays A` for any observable-only clean predicate.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.FG (TripleKey FGModelParams SSBatch FGSession FGEnv FGAdversary
  FGHooks fgSetup fgOpenDraw fgBobTry fgSim)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Model-side FG hooks at `codeOps P.toParams.withCodeKeygen` in
`StateT (FGCodeShared Rand n_p) ProbComp`, retaining both Alice's threaded generator state and
the per-user reduced-mode replay store. -/
def fgStoreHooks {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (n_ss : ℕ) :
    FGHooks codeTypes n_p n_ss Unit (StateT (FGCodeShared Rand n_p) ProbComp) where
  setup := StateT.lift (fgSetup (codeOps P.toParams.withCodeKeygen) n_p n_ss)
  openResp _ ik _ kemBatch htype := StateT.lift
    ((fun s? => s?.map fun s => (s, ())) <$>
      fgOpenDraw (codeOps P.toParams.withCodeKeygen) ik kemBatch htype)
  bobRun resp sender ltpkSender ikResp spkResp s _ w :=
    match fgBobTry (codeOps P.toParams.withCodeKeygen) prm resp sender ltpkSender ikResp
        spkResp s w with
    | .ok (some bv) =>
        if s.opk.isNone then do
          let st ← get
          if (replayKey w).any (· ∈ st.used resp) then
            pure none
          else do
            set { st with
              used := fun u => if u = resp then st.used u ++ (replayKey w).toList else st.used u }
            pure (some bv)
        else
          pure (some bv)
    | _ => pure none
  aliceRun u v ikU ltpkV B := do
    let st ← get
    let (key, enc) := codeAliceDraw P.toParams B.kyber st.gen
    let (res, exit) := Protocols.Models.PQXDHGen.aliceStep (codeOps P.toParams.withCodeKeygen)
      (prm.addr u) (prm.addr v) (.ok (decide (B.identity = ltpkV)))
      (.ok ikU) (.ok none) B key enc
    set { st with gen := stateAt P.toParams B.kyber st.gen exit }
    match res with
    | .ok av => pure (some av)
    | .error _ => pure none

/-- Model-side FG hooks at `codeOps P.toParams.withCodeKeygen` in `StateT Rand ProbComp`,
threading only Alice's generator state without a replay store. -/
def fgThreadedHooks {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (n_ss : ℕ) :
    FGHooks codeTypes n_p n_ss Unit (StateT Rand ProbComp) where
  setup := StateT.lift (fgSetup (codeOps P.toParams.withCodeKeygen) n_p n_ss)
  openResp _ ik _ kemBatch htype := StateT.lift
    ((fun s? => s?.map fun s => (s, ())) <$>
      fgOpenDraw (codeOps P.toParams.withCodeKeygen) ik kemBatch htype)
  bobRun resp sender ltpkSender ikResp spkResp s _ w :=
    pure (match fgBobTry (codeOps P.toParams.withCodeKeygen) prm resp sender ltpkSender ikResp
        spkResp s w with
      | .ok (some bv) => some bv
      | _ => none)
  aliceRun u v ikU ltpkV B := do
    let r ← get
    let (key, enc) := codeAliceDraw P.toParams B.kyber r
    let (res, exit) := Protocols.Models.PQXDHGen.aliceStep (codeOps P.toParams.withCodeKeygen)
      (prm.addr u) (prm.addr v) (.ok (decide (B.identity = ltpkV)))
      (.ok ikU) (.ok none) B key enc
    set (stateAt P.toParams B.kyber r exit)
    match res with
    | .ok av => pure (some av)
    | .error _ => pure none

/-- Intermediate `ProbComp` FG experiment with threaded generator and reduced-mode replay
store. -/
def fgThreadedStoreExp {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A : FGAdversary codeTypes n_p n_ss) : ProbComp Bool := do
  let R₀ ← P.coins
  (AKE.FG.Exp (ProbCompLift.ofMonadLift (StateT (FGCodeShared Rand n_p) ProbComp))
    scope clean (fgSim prm codeDHNorm (fgStoreHooks P prm n_ss)) A).run' ⟨R₀, fun _ => []⟩

/-- Intermediate `ProbComp` FG experiment with threaded generator and no replay store. -/
def fgThreadedExp {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A' : FGAdversary codeTypes n_p n_ss) : ProbComp Bool := do
  let R₀ ← P.coins
  (AKE.FG.Exp (ProbCompLift.ofMonadLift (StateT Rand ProbComp))
    scope clean (fgSim prm codeDHNorm (fgThreadedHooks P prm n_ss)) A').run' R₀

/-- Dropping replayed reduced-mode deliveries at the adversary boundary preserves the exact
winning probability of `fgThreadedStoreExp` for any observable-only clean predicate. -/
theorem fgThreadedStoreExp_eq_dropReplays {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : ∀ {η : Type},
      AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss η)
        (FGSession codeTypes (Option (Slice U8)) n_p n_ss η))
    (hClean : CleanObsOnly clean)
    (A : FGAdversary codeTypes n_p n_ss) :
    Pr{let b ← fgThreadedStoreExp P prm scope clean A}[b = true] =
      Pr{let b ← fgThreadedExp P prm scope clean (fgDropReplays A)}[b = true] := by
  sorry

end

end Protocols.PQXDH.FG

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.FG.Requirements
import Protocols.PQXDH.FG.Threaded
import Protocols.PQXDH.Security.Bridge
import Protocols.Realization.StateRefinement

/-!
# Refinement bridge, generator-domain preservation, and no-lost-mass for FG

This file connects the code-side FG experiment `fgCodeExp` (`RustOracleComp unifSpec`) to the
intermediate `ProbComp` experiment `fgThreadedStoreExp`:

* `FGKeysOk`, `FGRecordsOk`, `FGHooksRefine`, `FGEnvOk`, and `FGEnvRel`: long-term key,
  extracted prekey-record, hook, and environment invariants mapping `BobRecords` handles to
  `Unit`.
* `fgCodeHooks_refine`: hook-by-hook stateful refinement from `fgCodeHooks` to `fgStoreHooks`.
* `fgCodeExp_refines_threaded`: full-experiment fault refinement from `fgCodeExp` to
  `fgThreadedStoreExp` for any observable-only clean predicate.
* `fgCodeExp_gen_dom`: support-level generator-domain preservation across `fgCodeExp`.
* `fgCodeExp_noLostMass`: `rustRuntime.prFail (fgCodeExp ...) = 0` under `FGExtractedContracts`
  and `A.SendsFittingFGMessages`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.FG (TripleKey FGModelParams SSBatch FGProtoSt FGSession FGEnv
  FGAdversary FGHooks fgStoresOf)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Long-term and semi-static key invariant established by `setup`: every Curve25519 signed
prekey is clamped and every semi-static Kyber key pair has Kyber-1024 shape. -/
def FGKeysOk {n_p n_ss : ℕ} (_lts : Fin n_p → EC codeTypes)
    (sss : Fin n_p → Fin n_ss → SSBatch codeTypes) : Prop :=
  ∀ (u : Fin n_p) (s : Fin n_ss),
    state.ECKeyPairClamped ⟨(sss u s).spk.1, (sss u s).spk.2⟩ ∧
    PQKeyPairShape ⟨(sss u s).pqspk.1, (sss u s).pqspk.2⟩

/-- Responder prekey-record handle invariant: decoded records match `fgStoresOf`. -/
def FGRecordsOk {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (ik spk : EC codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (h : BobRecords) : Prop :=
  storesRep (fgCodeStores prm ik spk s h) =
    fgStoresOf (codeOps P.toParams.withCodeKeygen) prm ik spk s

/-- Strip the responder handle `η` from a protocol-internal session state. -/
def fgStripProto {t : Types} {n_ss : ℕ} {η : Type} :
    FGProtoSt t n_ss η → FGProtoSt t n_ss Unit
  | .empty => .empty
  | .respAwaiting ssidDH ssidKEM htype s _ => .respAwaiting ssidDH ssidKEM htype s ()
  | .respDone => .respDone

/-- Strip the responder handle `η` from an FG session record. -/
def fgStripSession {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    (s : FGSession t DHNorm n_p n_ss η) : FGSession t DHNorm n_p n_ss Unit :=
  { s with proto := fgStripProto s.proto }

/-- Strip all responder handles from an FG environment. -/
def fgStripEnv {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    (e : FGEnv t DHNorm n_p n_ss η) : FGEnv t DHNorm n_p n_ss Unit :=
  { e with sessions := e.sessions.map fun p => (p.1, fgStripSession p.2) }

/-- Hook-by-hook stateful refinement between `fgCodeHooks` and `fgStoreHooks`. -/
structure FGHooksRefine {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (n_ss : ℕ) (cc : FGConsts n_p) : Prop where
  setup : RefinesS Eq (fgCodeHooks P prm n_ss cc).setup
    (fun p q => p = q ∧ FGKeysOk p.1 p.2) (fgStoreHooks P prm n_ss).setup
  openResp : ∀ (u : Fin n_p) (ik : EC codeTypes) (spkBatch kemBatch : SSBatch codeTypes)
      (htype : AKE.FG.HandshakeType) (σS : Slice U8),
    state.ECKeyPairClamped ⟨spkBatch.spk.1, spkBatch.spk.2⟩ →
    PQKeyPairShape ⟨kemBatch.pqspk.1, kemBatch.pqspk.2⟩ →
    spkBatch.spkSig = .ok σS →
    RefinesS Eq ((fgCodeHooks P prm n_ss cc).openResp u ik spkBatch kemBatch htype)
      (fun a b => Option.Rel (fun x y => x.1 = y.1 ∧ FGRecordsOk P prm ik spkBatch.spk x.1 x.2) a b)
      ((fgStoreHooks P prm n_ss).openResp u ik spkBatch kemBatch htype)
  bobRun : ∀ resp sender ltpkSender ikResp spkResp s h w,
    FGRecordsOk P prm ikResp spkResp s h →
    RefinesS Eq ((fgCodeHooks P prm n_ss cc).bobRun resp sender ltpkSender ikResp spkResp s h w)
      Eq ((fgStoreHooks P prm n_ss).bobRun resp sender ltpkSender ikResp spkResp s () w)
  aliceRun : ∀ u v ikU ltpkV B,
    RefinesS Eq ((fgCodeHooks P prm n_ss cc).aliceRun u v ikU ltpkV B)
      Eq ((fgStoreHooks P prm n_ss).aliceRun u v ikU ltpkV B)

/-- Reachable code-environment invariant: every awaiting responder session holds records
satisfying `FGRecordsOk`. -/
def FGEnvOk {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (lts : Fin n_p → EC codeTypes)
    (sss : Fin n_p → Fin n_ss → SSBatch codeTypes)
    (ec : FGEnv codeTypes (Option (Slice U8)) n_p n_ss BobRecords) : Prop :=
  ∀ p ∈ ec.sessions, match p.2.proto with
    | .respAwaiting ssidDH _ _ s h =>
        FGRecordsOk P prm (lts p.2.oid) (sss p.2.oid ssidDH).spk s h
    | _ => True

/-- Two-side FG environment relation combining `fgStripEnv` with `FGEnvOk`. -/
def FGEnvRel {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (lts : Fin n_p → EC codeTypes)
    (sss : Fin n_p → Fin n_ss → SSBatch codeTypes)
    (ec : FGEnv codeTypes (Option (Slice U8)) n_p n_ss BobRecords)
    (em : FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit) : Prop :=
  fgStripEnv ec = em ∧ FGEnvOk P prm lts sss ec

/-- `fgCodeHooks` refines `fgStoreHooks` under `X25519SecretContract` and `PQKeyPairShape` (no
generator domain `Dom` needed). -/
theorem fgCodeHooks_refine {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (n_ss : ℕ) (cc : FGConsts n_p)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    FGHooksRefine P prm n_ss cc := by
  sorry

/-- Full-experiment refinement: `fgCodeExp` refines `fgThreadedStoreExp` along equality for any
observable-only clean predicate. -/
theorem fgCodeExp_refines_threaded {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p) (scope : AKE.FG.TestScope)
    (clean : ∀ {η : Type},
      AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss η)
        (FGSession codeTypes (Option (Slice U8)) n_p n_ss η))
    (hClean : CleanObsOnly clean)
    (hX : X25519SecretContract) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : FGAdversary codeTypes n_p n_ss) :
    Refines (fgCodeExp P prm cc scope clean A) Eq (fgThreadedStoreExp P prm scope clean A) := by
  sorry

/-- Support-level generator-domain preservation across `AKE.FG.Exp` over `fgCodeScheme`. -/
theorem fgCodeExp_gen_dom {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss BobRecords)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss BobRecords))
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (A : FGAdversary codeTypes n_p n_ss) (σ₀ : FGCodeShared Rand n_p) (hσ₀ : Dom σ₀.gen) :
    ∀ p ∈ support ((AKE.FG.Exp (fgCodeLift Rand n_p) scope clean
        (fgCodeScheme P prm n_ss cc) A).run σ₀),
      Dom p.2.gen := by
  sorry

/-- No-lost-mass theorem for `fgCodeExp`: under `FGExtractedContracts` and
`A.SendsFittingFGMessages`, the code-side FG experiment never panics or diverges (`Pr[⊥] = 0`).
-/
theorem fgCodeExp_noLostMass {Rand : Type} (P : FGParams Rand) {n_p n_ss q : ℕ}
    (prm : FGModelParams codeTypes n_p) (cc : FGConsts n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss BobRecords)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss BobRecords))
    (hExt : FGExtractedContracts P prm q)
    (A : FGAdversary codeTypes n_p n_ss) (hA : A.SendsFittingFGMessages) :
    rustRuntime.prFail (fgCodeExp P prm cc scope clean A) = 0 := by
  sorry

end

end Protocols.PQXDH.FG

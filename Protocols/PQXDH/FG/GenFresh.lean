/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.FG.Threaded
import Protocols.PQXDH.Security.GenFreshZero

/-!
# Generator-freshness reduction `fgGenRed` for the FG experiment

In `fgThreadedExp`, Alice's generator state `Rand` is threaded across all initiator runs
(`Send (.init ...)`), whereas `fgModelScheme` draws fresh coins from `P.coins` on every
initiator run. This file reuses `GenFreshSpec`, `GenFreshAdversary`, `GenFreshExp`, and the
zero-`sorry` `genFreshAdvantage_eq_zero_of_fresh` of `Protocols/PQXDH/Security/GenFreshZero.lean`
via the FG reduction `fgGenRed`:

* `fgGenHooks` simulates `fgSim` inside `OracleComp GenFreshSpec`, querying the masked draw
  oracle only when `fgPreGenerateOk` holds and requesting encapsulation bytes via
  `fgReachesEncaps`.
* `fgGenRed_eq_threaded` and `fgGenRed_eq_fresh` identify the two worlds of `GenFreshExp` on
  `fgGenRed` with `fgThreadedExp` and `AKE.FG.Exp ... fgModelScheme`.
* `fgGenRed_within` bounds the draw-oracle queries of `fgGenRed` by `β.initSends`.
* `fgGenFreshAdvantage_eq_zero` proves (with zero `sorry` of its own, via `fgGenRed_within` and
  `genFreshAdvantage_eq_zero_of_fresh`) that `genFreshAdvantage` on `fgGenRed` is `0` under
  `CoinsDrawsFresh P.toParams (max 1 β.initSends)`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.FG (TripleKey FGModelParams SSBatch FGSession FGEnv FGAdversary
  FGHooks fgSetup fgOpenDraw fgAliceTry fgBobTry fgSim fgModelScheme)

namespace Protocols.PQXDH.FG

noncomputable section

open scoped Protocols.PQXDH

/-- Public pre-generate checks of Alice's FG step: pinned peer identity and both bundle
signatures. -/
def fgPreGenerateOk (o : Ops codeTypes) (ltpkV : codeTypes.Pub) (B : Bundle codeTypes) : Bool :=
  decide (B.identity = ltpkV) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
    o.verify B.identity (o.encodePQ B.kyber) B.kyberSig

/-- Whether `aliceStep` reaches the Kyber encapsulation draw given key-generation answer `g`. -/
def fgReachesEncaps (o : Ops codeTypes) {n_p : ℕ} (prm : FGModelParams codeTypes n_p)
    (u v : Fin n_p) (ikU : EC codeTypes) (ltpkV : codeTypes.Pub) (B : Bundle codeTypes)
    (g : GenAns) : Bool :=
  (Protocols.Models.PQXDHGen.aliceStep o (prm.addr u) (prm.addr v)
    (.ok (decide (B.identity = ltpkV))) (.ok ikU) (.ok none) B g (.error o.badBase)).2 ==
      .encapsulated

/-- FG hooks running inside `OracleComp GenFreshSpec`. -/
def fgGenHooks {Rand : Type} (P : FGParams Rand) {n_p : ℕ}
    (prm : FGModelParams codeTypes n_p) (n_ss : ℕ) :
    FGHooks codeTypes n_p n_ss Unit (OracleComp GenFreshSpec) where
  setup := liftM (fgSetup (codeOps P.toParams.withCodeKeygen) n_p n_ss)
  openResp _ ik _ kemBatch htype := liftM
    ((fun s? => s?.map fun s => (s, ())) <$>
      fgOpenDraw (codeOps P.toParams.withCodeKeygen) ik kemBatch htype)
  bobRun resp sender ltpkSender ikResp spkResp s _ w :=
    pure (match fgBobTry (codeOps P.toParams.withCodeKeygen) prm resp sender ltpkSender ikResp
        spkResp s w with
      | .ok (some bv) => some bv
      | _ => none)
  aliceRun u v ikU ltpkV B :=
    if fgPreGenerateOk (codeOps P.toParams.withCodeKeygen) ltpkV B then do
      let (g, e?) ← query (spec := GenFreshSpec)
        (Sum.inr (B.kyber, fgReachesEncaps (codeOps P.toParams.withCodeKeygen) prm u v ikU ltpkV B))
      let e := e?.getD (.error (codeOps P.toParams.withCodeKeygen).badBase)
      pure (match fgAliceTry (codeOps P.toParams.withCodeKeygen) prm u v ikU ltpkV B g e with
        | .ok av => some av
        | .error _ => none)
    else
      pure none

/-- The `GenFresh` reduction wrapping a model-side FG adversary `A'`. -/
def fgGenRed {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A' : FGAdversary codeTypes n_p n_ss) : GenFreshAdversary P.toParams where
  run := AKE.FG.Exp (ProbCompLift.ofMonadLift (OracleComp GenFreshSpec)) scope clean
    (fgSim prm codeDHNorm (fgGenHooks P prm n_ss)) A'

/-- Real world of `fgGenRed` matches `fgThreadedExp` exactly. -/
theorem fgGenRed_eq_threaded {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A' : FGAdversary codeTypes n_p n_ss) :
    Pr{let b ← fgThreadedExp P prm scope clean A'}[b = true] =
      Pr{let b ← GenFreshExp P.toParams (fgGenRed P prm scope clean A') true}[b = true] := by
  sorry

/-- Ideal world of `fgGenRed` matches the abstract model experiment `AKE.FG.Exp` over
`fgModelScheme` exactly. -/
theorem fgGenRed_eq_fresh {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A' : FGAdversary codeTypes n_p n_ss) :
    Pr{let b ← AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift scope clean
        (fgModelScheme (codeOps P.toParams.withCodeKeygen) prm codeDHNorm n_ss) A'}[b = true] =
      Pr{let b ← GenFreshExp P.toParams (fgGenRed P prm scope clean A') false}[b = true] := by
  sorry

/-- Query bound for `fgGenRed`: at most `β.initSends` draw-oracle queries (at most one per
initiator `Send (.init ...)` query). -/
theorem fgGenRed_within {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (A' : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget) (hβ : A'.Within β) :
    (fgGenRed P prm scope clean A').run.IsQueryBoundP (· matches Sum.inr _) β.initSends := by
  sorry

/-- Under `CoinsDrawsFresh P.toParams (max 1 β.initSends)` and the key-generation and
encapsulation contracts, `fgGenRed` has generator advantage `0`. -/
theorem fgGenFreshAdvantage_eq_zero {Rand : Type} (P : FGParams Rand) {n_p n_ss : ℕ}
    (prm : FGModelParams codeTypes n_p) (scope : AKE.FG.TestScope)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv codeTypes (Option (Slice U8)) n_p n_ss Unit)
      (FGSession codeTypes (Option (Slice U8)) n_p n_ss Unit))
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (A' : FGAdversary codeTypes n_p n_ss) (β : AKE.FG.Budget) (hβ : A'.Within β)
    (hFresh : CoinsDrawsFresh P.toParams (max 1 β.initSends)) :
    genFreshAdvantage P.toParams (fgGenRed P prm scope clean A') = 0 :=
  genFreshAdvantage_eq_zero_of_fresh P.toParams hX hPkFrom hEncL hCtRef _
    (fgGenRed_within P prm scope clean A' β hβ) (hFresh.mono (le_max_right 1 _))

end

end Protocols.PQXDH.FG

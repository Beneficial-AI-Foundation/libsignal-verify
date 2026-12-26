/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Threaded

/-!
# The `GenFresh` distinguishing game and generator reduction `genRed`

In the code-side experiment, Alice's generator state `gen : Rand` is threaded across retries
(including rejected attempts), whereas the frozen model draws fresh randomness from `P.coins` on
every attempt. `GenFreshExp` measures the distinguishing advantage between these two behaviours
through a masked oracle:

* Query `(pk, wantEncaps) : PQPub × (GenAns → Bool)`.
* In the real world (`real = true`), the oracle runs `codeGenerate` on the threaded state `R`,
  updates the state to `R₁`, and—only when `wantEncaps g = true` and `g = .ok _`—runs `codeEncaps`
  on `R₁` and updates the state to `R₂`. Every value revealed to the adversary is consumed by the
  real-world state.
* In the ideal world (`real = false`), the oracle draws `(g, e) ← codeAliceDraw P pk <$> P.coins`
  afresh and masks `e` whenever `wantEncaps g = false`.

`genRed` simulates `uakeInitiator` using this oracle, issuing no query when Alice's pre-generate
checks fail (`preGenerateOk`) and setting `wantEncaps` via `reachesEncaps`. `genRed_eq_threaded`
and `genRed_eq_fresh` identify its two worlds with `threadedExp` and the frozen model's
`PartneredExp`, and `genRed_within` bounds its oracle queries by `β.ch.challenges`.

`Protocols/PQXDH/Security/GenFreshZero.lean` proves without `sorry` that `genFreshAdvantage` is `0`
in two cases: unconditionally when the adversary makes at most one draw query
(`genFresh_one_draw_eq_zero`), and for at most `q` draw queries under `CoinsDrawsFresh P q` and the
key-generation and encapsulation contracts (`genFreshAdvantage_eq_zero_of_fresh`), specialized to
`genRed` via `genRed_within` as `genFreshAdvantage_genRed_eq_zero`.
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

/-- Answer type of `codeGenerate`. -/
abbrev GenAns : Type := Ans codeTypes (EC codeTypes)

/-- Answer type of `codeEncaps`. -/
abbrev EncAns : Type := Ans codeTypes (Slice U8 × Slice U8)

/-- Oracle specification of the `GenFresh` game: uniform sampling plus the masked draw oracle. -/
abbrev GenFreshSpec := unifSpec + ((PQPub × (GenAns → Bool)) →ₒ (GenAns × Option EncAns))

/-- An adversary against `GenFreshExp`. -/
structure GenFreshAdversary (P : Params Rand Msg C IdC IdK) where
  /-- The adversary's computation. -/
  run : OracleComp GenFreshSpec Bool

/-- Oracle implementation for `GenFreshExp`: `real = true` threads the generator state `Rand`;
`real = false` draws fresh coins from `P.coins` on every query. -/
def genFreshImpl (P : Params Rand Msg C IdC IdK) (real : Bool) :
    QueryImpl ((PQPub × (GenAns → Bool)) →ₒ (GenAns × Option EncAns)) (StateT Rand ProbComp) :=
  fun (pk, wantEncaps) =>
    if real then do
      let R ← get
      let (g, R₁) := codeGenerate P.rngInst P.cryptoRngInst R
      if wantEncaps g then
        match g with
        | .ok _ =>
            let (e, R₂) := codeEncaps P.cryptoRngInst pk R₁
            set R₂
            pure (g, some e)
        | .error e =>
            set R₁
            pure (.error e, some (.error e))
      else
        set R₁
        pure (g, none)
    else StateT.lift (do
      let z ← codeAliceDraw P pk <$> P.coins
      pure (z.1, if wantEncaps z.1 then some z.2 else none))

/-- The `GenFresh` distinguishing experiment in world `real`. -/
def GenFreshExp (P : Params Rand Msg C IdC IdK) (A : GenFreshAdversary P) (real : Bool) :
    ProbComp Bool := do
  let R₀ ← P.coins
  (simulateQ (AEAD.withUnif (genFreshImpl P real)) A.run).run' R₀

/-- Distinguishing advantage of `A` between threaded and fresh draws in `GenFreshExp`. -/
def genFreshAdvantage (P : Params Rand Msg C IdC IdK) (A : GenFreshAdversary P) : ℝ :=
  |(Pr{let b ← GenFreshExp P A true}[b = true]).toReal -
    (Pr{let b ← GenFreshExp P A false}[b = true]).toReal|

/-- Public pre-generate checks of Alice's step: identity pin and both bundle signatures. -/
def preGenerateOk (o : Ops codeTypes) (uk : AliceLT codeTypes Msg) (B : Bundle codeTypes) :
    Bool :=
  decide (B.identity = uk.pin) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
    o.verify B.identity (o.encodePQ B.kyber) B.kyberSig

/-- Whether `aliceStep` reaches the encapsulation draw given the key-generation answer `g`. -/
def reachesEncaps (o : Ops codeTypes) (prm : UParams codeTypes) (uk : AliceLT codeTypes Msg)
    (B : Bundle codeTypes) (g : GenAns) : Bool :=
  (Protocols.Models.PQXDHGen.aliceStep o prm.a prm.b (trustOf uk B) (.ok uk.ik) (.ok none)
    B g (.error o.badBase)).2 == .encapsulated

/-- Hooks for `genRed` running inside `OracleComp GenFreshSpec`. -/
def genHooks [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) :
    Hooks codeTypes Msg C Unit Unit (OracleComp GenFreshSpec) where
  setup := liftM (uakeSetup (codeOps P.withCodeKeygen) msg kind)
  openT tk := liftM ((fun s? => s?.map fun s => (s, ())) <$>
    openDraw (codeOps P.withCodeKeygen) hasOPK kind tk)
  bobKeys tk s _ w := pure (match bobTry (codeOps P.withCodeKeygen) prm tk s w with
    | .ok (some bv) => some (bv, ())
    | _ => none)
  bobDec _ k ad c := pure (P.aead.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (P.aead.encrypt k.pqr ad m)
  alice uk B :=
    if preGenerateOk (codeOps P.withCodeKeygen) uk B then do
      let (g, e?) ← query (spec := GenFreshSpec)
        (Sum.inr (B.kyber, reachesEncaps (codeOps P.withCodeKeygen) prm uk B))
      let e := e?.getD (.error (codeOps P.withCodeKeygen).badBase)
      pure (match aliceTry (codeOps P.withCodeKeygen) prm uk B g e with
        | .ok av => some (av, e, ())
        | .error _ => none)
    else pure none
  aliceEnc _ k ad m := liftM (P.aead.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (P.aead.decrypt k.pqr ad c)

/-- The `GenFresh` reduction wrapping a model-side UAKE adversary `A'`. -/
def genRed [DecidableEq Msg] (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes)
    (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind)) :
    GenFreshAdversary P where
  run := AKE.UAKE.PartneredExp (ProbCompLift.ofMonadLift (OracleComp GenFreshSpec))
    (⟨(genPartnering (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind).partner⟩ :
      AKE.UAKE.Partnering (uakeSim prm (genHooks P prm msg hasOPK kind))) A'.reindex

/-- Real world of `genRed` matches `threadedExp` exactly. -/
theorem genRed_eq_threaded [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind)) :
    Pr{let b ← threadedExp P prm msg hasOPK kind A'}[b = true] =
      Pr{let b ← GenFreshExp P (genRed P prm msg hasOPK kind A') true}[b = true] := by
  sorry

/-- Ideal world of `genRed` matches the frozen model's `PartneredExp` exactly. -/
theorem genRed_eq_fresh [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind)) :
    Pr{let b ← AKE.UAKE.PartneredExp ProbCompRuntime.probComp.toProbCompLift
        (genPartnering (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) A'}[b = true] =
      Pr{let b ← GenFreshExp P (genRed P prm msg hasOPK kind A') false}[b = true] := by
  sorry

/-- Query bound for `genRed`: at most `β.ch.challenges` draw-oracle queries (Alice is never
stepped after `challengeDone` becomes `true`). -/
theorem genRed_within [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A'.Within β) :
    (genRed P prm msg hasOPK kind A').run.IsQueryBoundP (· matches Sum.inr _)
      β.ch.challenges := by
  sorry

end

end Protocols.PQXDH

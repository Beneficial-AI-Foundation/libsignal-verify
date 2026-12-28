/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Experiment

/-!
# Dropping replayed last-resort messages at the adversary boundary

The code-side experiment records `(kyber_pre_key_id, signed_pre_key_id, base_key)` triples in its
shared state when a last-resort responder session completes, and rejects later initial messages
carrying a recorded triple. `dropReplays` lifts that store into a stateless adversary wrapper over
the model scheme:

* For `kind = .oneTime`, no replay store exists, so `dropReplays .oneTime A` is `A.reindex`.
* For `kind = .lastResort`, `dropReplays .lastResort A` tracks the list of accepted replay triples
  across both stages (`challenge` and `post`). On a `.stepT sid (.initial w c)` query whose
  `replayKey w` is already recorded, it answers `.inr ()` locally without forwarding the query;
  otherwise it forwards the query and records `replayKey w` when the oracle replies `.inl _`.

`dropReplays_within` records that dropping replayed queries never increases any query count in
either stage.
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

/-- Stateful query interceptor for `dropReplays .lastResort`: drops repeated initial-message
`stepT` queries whose `replayKey` has already been accepted and forwards all other queries
unchanged. -/
def dropReplaysImpl :
    QueryImpl (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (StateT (List ReplayKey)
        (OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C)))) :=
  fun q =>
    match q with
    | .inr (.stepT sid (.initial w c)) => do
        let used ← get
        if (replayKey w).any (· ∈ used) then
          pure (.inr ())
        else do
          let ans ← StateT.lift
            (query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
              (.inr (.stepT sid (.initial w c))))
          match ans with
          | .inl _ =>
              modify fun u => u ++ (replayKey w).toList
              pure ans
          | .inr () => pure ans
    | q => StateT.lift
        (query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C)) q)

/-- Lift the last-resort replay store out of the scheme into an adversary wrapper. For `.oneTime`,
returns `A.reindex`; for `.lastResort`, intercepts repeated initial-message `stepT` queries across
both stages using `dropReplaysImpl`. -/
def dropReplays (kind : PrekeyKind) {m m' : Type → Type} {TK TK' : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    {proto' : AKE.UAKE.Scheme m' Key (AliceLT codeTypes Msg) TK' (UMsg codeTypes C)}
    (A : AKE.UAKE.Adversary proto) : AKE.UAKE.Adversary proto' :=
  match kind with
  | .oneTime => A.reindex
  | .lastResort =>
      { State := A.State × List ReplayKey
        challenge := fun uk w => (simulateQ dropReplaysImpl (A.challenge uk w)).run []
        post := fun ⟨st, used⟩ k => (simulateQ dropReplaysImpl (A.post st k)).run' used }

/-- `dropReplays` preserves any query budget `β` of the wrapped adversary. -/
theorem dropReplays_within [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (β : AKE.UAKE.Budget) (h : A.Within β) :
    (dropReplays kind
      (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) A).Within β := by
  sorry

end

end Protocols.PQXDH

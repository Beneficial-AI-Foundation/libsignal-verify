/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget

/-!
# Reindexing a UAKE adversary across schemes with matching public types

`AKE.UAKE.Adversary proto` mentions only the key type `K`, the initiator's long-term input `UK`,
and the wire message type `W`; it depends neither on the ambient monad `m` nor on the responder's
long-term input `TK`. `Adversary.reindex` therefore views an adversary for `proto` as an adversary
for any scheme `proto'` with the same `K`, `UK`, and `W`, leaving its state and both oracle
computations unchanged. `Adversary.Within.reindex` records that reindexing preserves any query
budget.
-/

namespace AKE.UAKE

/-- View an adversary for `proto` as an adversary for any scheme `proto'` with the same key,
initiator-input, and wire-message types. -/
def Adversary.reindex {m m' : Type → Type} {K UK TK TK' W : Type}
    {proto : Scheme m K UK TK W} {proto' : Scheme m' K UK TK' W}
    (A : Adversary proto) : Adversary proto' :=
  ⟨A.State, A.challenge, A.post⟩

/-- Reindexing an adversary preserves its query budget. -/
theorem Adversary.Within.reindex {m m' : Type → Type} {K UK TK TK' W : Type}
    {proto : Scheme m K UK TK W} {proto' : Scheme m' K UK TK' W}
    {A : Adversary proto} {β : Budget}
    (h : A.Within β) : (A.reindex (proto' := proto')).Within β :=
  h

end AKE.UAKE

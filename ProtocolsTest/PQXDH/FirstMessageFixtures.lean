/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRecords
import Protocols.Specs.AxiomSets
import ProtocolsTest.PQXDH.CallerFaultFixtures

/-!
# Fixtures for the first message on the extracted callers' steps

These fixtures exercise the two experiments of the first message on the code: the delivery run
`Protocols.PQXDH.StagedRecords.callerFirstMessageRun`, whose honest run has prekey records in Bob's
stores, and the sender's run `Protocols.PQXDH.callerFirstMessageSendRun`.

- `callerFirstMessage_abort`: when the AEAD scheme's decryption always returns `none`, the delivery
  event has probability `0`, for every entry points.
- `callerFirstMessage_neverAgrees`: when the initiator's entry point never returns an agreement
  (`EntryPoints.NeverAgrees`), the delivery event has probability `0`.
- `callerFirstMessageSent_acceptDiv`: replacing the responder's entry point by one that does not
  terminate leaves the whole sender's run unchanged, so Bob's step cannot change the distribution of
  Alice's view and ciphertext.
- `callerFirstMessageSent_neverAgrees`: when the initiator's entry point never returns an agreement,
  the sender's run returns a view with probability `0`.

-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH.StagedRecords

variable {Rand Msg C IdC IdK : Type}

/-- With a decryption that always returns `none`, Bob never recovers the first message, so the
delivery event has probability `0`. -/
theorem callerFirstMessage_abort [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg) :
    let Q := { P with aead := { P.aead with decrypt := fun _ _ _ => none } }
    rustRuntime.evalDist (callerFirstMessageExp Q E c tsS tsK m) {true} = 0 := by
  intro Q
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerFirstMessageExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨out, hout, h⟩ := h
  unfold callerFirstMessageRun at hout
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hout
  obtain ⟨i, -, hi⟩ := hout
  rcases i with _ | ⟨a, b⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hi
    subst hi
    simp at h
  · simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hi
    obtain ⟨body, -, rfl⟩ := hi
    simp [Q] at h

/-- If the initiator's entry point never returns an agreement, the honest run of the callers with
prekey records in Bob's stores, followed by any continuation, returns nothing. The proof stops at
Alice's run, before the construction of the records. -/
private theorem callerRunWith_recordsNone {E : EntryPoints Rand} (hE : E.NeverAgrees)
    (P : Params Rand Msg C IdC IdK) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) {α : Type}
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) :
    ∀ x ∈ support (callerRunWith P E c tsS tsK finish), x = none := by
  intro x hx
  unfold callerRunWith at hx
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨_, -, sig₁, -, hx⟩ := hx
  cases sig₁ with
  | Err e => simpa using hx
  | Ok σ₁ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨⟨pq, sig₂⟩, -, hx⟩ := hx
  cases sig₂ with
  | Err e => simpa using hx
  | Ok σ₂ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨R, -, al, hal, hx⟩ := hx
  rw [mem_support_liftResult] at hal
  cases al with
  | none => simpa using hx
  | some a => exact absurd hal (aliceSteps_ne_some hE _ _ _ _ _ _ _ _ _ a)

/-- If the initiator's entry point never returns an agreement, the delivery event of the first
message has probability `0`. -/
theorem callerFirstMessage_neverAgrees [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (hE : E.NeverAgrees) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (m : Msg) :
    rustRuntime.evalDist (callerFirstMessageExp P E c tsS tsK m) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerFirstMessageExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨out, hout, h⟩ := h
  unfold callerFirstMessageRun at hout
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hout
  obtain ⟨i, hi, hout⟩ := hout
  have hn : i = none := callerRunWith_recordsNone hE P c tsS tsK _ i hi
  subst hn
  simp only [support_pure, Set.mem_singleton_iff] at hout
  subst hout
  simp at h

end Protocols.PQXDH.StagedRecords

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The sender's run of the first message does not call the responder's entry point: replacing it
by one that does not terminate leaves the run unchanged. -/
theorem callerFirstMessageSent_acceptDiv (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (m : Msg) :
    callerFirstMessageSendRun P { E with accept := fun _ => .div } c m =
      callerFirstMessageSendRun P E c m := by
  rfl

/-- If the initiator's entry point never returns an agreement, the sender's run of the first
message returns a view with probability `0`. -/
theorem callerFirstMessageSent_neverAgrees (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (hE : E.NeverAgrees) (c : CallerInputs) (m : Msg) :
    rustRuntime.evalDist (callerFirstMessageSentExp P E c m) {true} = 0 := by
  rw [probOutput_rustRuntime_eq_zero_iff]
  intro h
  simp only [callerFirstMessageSentExp, support_bind, Set.mem_iUnion, exists_prop] at h
  obtain ⟨x, hx, h⟩ := h
  unfold callerFirstMessageSendRun at hx
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨_, -, sig₁, -, hx⟩ := hx
  cases sig₁ with
  | Err e => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; simp at h
  | Ok σ₁ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨⟨pq, sig₂⟩, -, hx⟩ := hx
  cases sig₂ with
  | Err e => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; simp at h
  | Ok σ₂ =>
  simp only [support_bind, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨R, -, al, hal, hx⟩ := hx
  rw [mem_support_liftResult] at hal
  cases al with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; simp at h
  | some a => exact absurd hal (aliceSteps_ne_some hE _ _ _ _ _ _ _ _ _ a)

end Protocols.PQXDH

/-! ## Axioms of the fixtures

The two fixtures on the delivery run reach the extracted callers' run with prekey records in Bob's
stores, so their axioms are those of `recordCallerRunAxioms`. The two fixtures on the sender's run
reach Alice's run and Bob's two signatures and no record, so their axioms are those of
`callerSendRunAxioms`. -/

open Protocols.AxiomSets

guard_axioms Protocols.PQXDH.StagedRecords.callerFirstMessage_abort = recordCallerRunAxioms
guard_axioms Protocols.PQXDH.StagedRecords.callerFirstMessage_neverAgrees = recordCallerRunAxioms
guard_axioms Protocols.PQXDH.callerFirstMessageSent_acceptDiv = callerSendRunAxioms
guard_axioms Protocols.PQXDH.callerFirstMessageSent_neverAgrees = callerSendRunAxioms

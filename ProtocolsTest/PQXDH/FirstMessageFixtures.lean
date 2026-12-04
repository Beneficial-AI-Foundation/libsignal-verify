/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRecords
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

The proofs of the four fixtures are deferred; `Protocols/LEDGER.md` lists them.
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
  sorry

/-- If the initiator's entry point never returns an agreement, the delivery event of the first
message has probability `0`. -/
theorem callerFirstMessage_neverAgrees [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (hE : E.NeverAgrees) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (m : Msg) :
    rustRuntime.evalDist (callerFirstMessageExp P E c tsS tsK m) {true} = 0 := by
  sorry

end Protocols.PQXDH.StagedRecords

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The sender's run of the first message does not call the responder's entry point: replacing it
by one that does not terminate leaves the run unchanged. -/
theorem callerFirstMessageSent_acceptDiv (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (m : Msg) :
    callerFirstMessageSendRun P { E with accept := fun _ => .div } c m =
      callerFirstMessageSendRun P E c m := by
  sorry

/-- If the initiator's entry point never returns an agreement, the sender's run of the first
message returns a view with probability `0`. -/
theorem callerFirstMessageSent_neverAgrees (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (hE : E.NeverAgrees) (c : CallerInputs) (m : Msg) :
    rustRuntime.evalDist (callerFirstMessageSentExp P E c m) {true} = 0 := by
  sorry

end Protocols.PQXDH

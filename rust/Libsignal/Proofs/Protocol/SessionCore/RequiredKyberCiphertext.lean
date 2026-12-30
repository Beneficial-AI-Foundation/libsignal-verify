/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro D'Angelo
-/
import Libsignal.Translated.Protocol.Funs

/-! # Spec theorem for `session_core::required_kyber_ciphertext`

The Kyber ciphertext that the message must carry. A `PreKeySignalMessage` holds an optional Kyber
payload with an ID and a ciphertext. If the call `to_owned` on the text "missing pq ciphertext"
returns, the step returns the ciphertext when the payload is present, and an `InvalidMessage` error
for a prekey message, holding the string that `to_owned` returned, when it is absent.

The extraction reads the optional ciphertext, then builds the text of the error with
`str::to_owned`, and only then tests whether the ciphertext is present. So the call runs `to_owned`
in both cases. `to_owned` is a function outside libsignal. The hypothesis `hs` names the value of
that call and nothing else about it.

The callers of this step, `process_prekey` and its helpers, are `async` and call the stores of the
application, so the extraction leaves them out. The order of the steps, and of the store calls
between them, is read from `rust/protocol/src/session.rs`. No statement here proves it.

**Source**: rust/protocol/src/session_core.rs, lines 194:0-205:1 (`required_kyber_ciphertext`) of
the work copy that Aeneas reads.
-/

open Aeneas Aeneas.Std Result

namespace libsignal_protocol.session_core

/-
natural language description:

• Reads the Kyber ciphertext of the message. Builds the text "missing pq ciphertext". If there is a
  ciphertext, returns it. Otherwise returns an `InvalidMessage` error for a prekey message with
  the text.

natural language specs:

• If the Kyber payload of the message is `p`, and `to_owned` on the text returns `s`, the call
  returns `Ok p.ciphertext`.
-/

/-- **Spec theorem for `session_core.required_kyber_ciphertext`**, present branch: if the message
has the Kyber payload `p` and the call `to_owned` on the error text returns `s`, the step returns
`Ok` of the ciphertext of `p`. `to_owned` is outside libsignal, and the step calls it before it
tests whether the payload is present. -/
theorem required_kyber_ciphertext_some (m : protocol.PreKeySignalMessage)
    (p : protocol.KyberPayload) (h : m.kyber_payload = some p) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s) :
    required_kyber_ciphertext m = .ok (.Ok p.ciphertext) := by
  simp [required_kyber_ciphertext, protocol.PreKeySignalMessage.kyber_ciphertext, h, hs,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

/-- Weakest-precondition specification for `session_core.required_kyber_ciphertext`: when a
Kyber payload `p` is present and `to_owned` succeeds, returns `Ok p.ciphertext`. -/
@[step]
theorem required_kyber_ciphertext_spec (m : protocol.PreKeySignalMessage)
    (p : protocol.KyberPayload) (h : m.kyber_payload = some p) (s : String)
    (hs : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s) :
    required_kyber_ciphertext m ⦃ r => r = .Ok p.ciphertext ⦄ := by
  rw [required_kyber_ciphertext_some m p h s hs, WP.spec_ok]

end libsignal_protocol.session_core

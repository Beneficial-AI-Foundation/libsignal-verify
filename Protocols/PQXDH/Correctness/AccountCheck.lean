/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.IdentityKey.IsSameAccount
import Protocols.PQXDH.Contracts

/-!
# The account check returns

`IdentityKey::is_same_account` compares two identity keys and, when they are equal, parses the
names of the two protocol addresses as service ids and compares them. Its Boolean result passes
through a PQXDH run as the flag `self_session`. `isSameAccount_returns` states that
`IdentityKey::is_same_account` returns under the contract `UuidTryParseTotal` and the input premise
`AddressFitsInMemory` for both addresses. It restates `is_same_account_returns`
(`rust/Libsignal/Proofs/Protocol/IdentityKey/IsSameAccount.lean`) using these two definitions.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH

/-- **The account check returns.** Under `UuidTryParseTotal`, `IdentityKey::is_same_account`
returns a Boolean on all identity keys and on all addresses that satisfy `AddressFitsInMemory`. -/
theorem isSameAccount_returns (hUuid : UuidTryParseTotal)
    (ik : identity_key.IdentityKey) (addr : libsignal_core.address.ProtocolAddress)
    (otherIk : identity_key.IdentityKey) (otherAddr : libsignal_core.address.ProtocolAddress)
    (hAddr : AddressFitsInMemory addr) (hOtherAddr : AddressFitsInMemory otherAddr) :
    ∃ b, identity_key.IdentityKey.is_same_account ik addr otherIk otherAddr = .ok b :=
  identity_key.IdentityKey.is_same_account_returns hUuid ik addr otherIk otherAddr hAddr hOtherAddr

end Protocols.PQXDH

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRecords
import Protocols.PQXDH.KeyGen

/-!
# Fixtures for Bob's steps with prekey records

These fixtures exercise `Protocols.PQXDH.StagedRecords.bobStep`, whose stores return prekey records
that the step decodes with the extracted `key_pair`, and the premises on clamped keys.

- `bobStep_signed31`: a signed prekey record whose public key is the type byte `5` with 32 bytes
  and whose private key has 31 bytes makes the step return the error `BadKeyLength` of curve25519
  with the length `31`.
- `bobStep_kyberBadTag`: when the signed prekey record decodes to a key pair, a Kyber prekey record
  whose public key is the single byte `0` makes the step return the error `BadKEMKeyType 0`.
- `exists_valid_clamped`: under the contracts on `clamp_integer` and on x25519-dalek's
  `StaticSecret`, some curve25519 key pair is both valid (`ECKeyPairValid`) and clamped
  (`ECKeyPairClamped`), so the premises on clamped keys can hold together with the premises on
  valid keys.

The proofs of the three fixtures are deferred; `Protocols/LEDGER.md` lists them.
-/

open Aeneas Aeneas.Std
open libsignal_protocol

namespace Protocols.PQXDH.StagedRecords

open libsignal_protocol.state

variable {Rand : Type}

/-- A byte vector of length `n` filled with `x`. -/
private def fillVec (n : Usize) (x : U8) : alloc.vec.Vec U8 :=
  { slice := (Aeneas.Std.Array.repeat n x).to_slice }

/-- A signed prekey record with ID `0` and timestamp `0`, whose public key is the type byte `5`
followed by 32 bytes, whose private key has 31 bytes, and whose signature is empty. -/
def signed31 : state.signed_prekey.SignedPreKeyRecord :=
  ⟨⟨0#u32, fillVec 33#usize 5#u8, fillVec 31#usize 0#u8,
    fillVec 0#usize 0#u8, 0#u64⟩⟩

/-- A Kyber prekey record with ID `0` and timestamp `0`, whose public key is the single byte `0`,
and whose secret key and signature are empty. -/
def kyberBadTag : state.kyber_prekey.KyberPreKeyRecord :=
  ⟨⟨0#u32, fillVec 1#usize 0#u8, fillVec 0#usize 0#u8,
    fillVec 0#usize 0#u8, 0#u64⟩⟩

/-- On every store whose signed prekey store returns `signed31`, Bob's step on the trust answer
`true`, a message that is not of the pre-Kyber version and a record with no matching session
returns the error `BadKeyLength` of curve25519 with the length `31`, and the same record. The proof
is deferred. -/
theorem bobStep_signed31 (E : EntryPoints Rand)
    (a b : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (r : state.session.SessionRecord)
    (hr : session_core.reuse_matching_session m r = .ok (.Ok false, r))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    bobStep E a b (.Ok true) { S with signedPreKey := fun _ => .Ok signed31 } m r =
      .ok (.error (.BadKeyLength .Djb 31#usize), r) := by
  sorry

/-- On every store whose signed prekey record under the message's ID decodes to a key pair and
whose Kyber prekey store returns `kyberBadTag`, Bob's step on the trust answer `true`, a message
with a Kyber payload that is not of the pre-Kyber version, and a record with no matching session
returns the error `BadKEMKeyType 0`, and the same record. The proof is deferred. -/
theorem bobStep_kyberBadTag (E : EntryPoints Rand)
    (a b : libsignal_core.address.ProtocolAddress) (S : BobStores)
    (m : protocol.PreKeySignalMessage) (r : state.session.SessionRecord)
    (p : protocol.KyberPayload) (hp : m.kyber_payload = some p)
    (spr : state.signed_prekey.SignedPreKeyRecord) (sp : ECKeyPair)
    (hs : S.signedPreKey m.signed_pre_key_id = .Ok spr)
    (hd : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok sp))
    (hr : session_core.reuse_matching_session m r = .ok (.Ok false, r))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) :
    bobStep E a b (.Ok true) { S with kyberPreKey := fun _ => .Ok kyberBadTag } m r =
      .ok (.error (.BadKEMKeyType 0#u8), r) := by
  sorry

/-- Under `ClampIntegerContract` and `X25519SecretContract`, some curve25519 key pair is valid and
clamped. The proof is deferred. -/
theorem exists_valid_clamped (hClamp : ClampIntegerContract) (hX : X25519SecretContract) :
    ∃ kp : ECKeyPair, ECKeyPairValid kp ∧ ECKeyPairClamped kp := by
  sorry

end Protocols.PQXDH.StagedRecords

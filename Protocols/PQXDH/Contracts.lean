/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Libsignal.Proofs.Protocol.Crypto.HkdfSha256
import Libsignal.Translated.Protocol.Funs
import Proofs.Helpers.AsNat
import Proofs.Helpers.ByteValues
import Proofs.Scalar.ClampInteger
import Protocols.PQXDH.BranchHelpers
import Protocols.PQXDH.Curve25519Bytes
import Protocols.PQXDH.Defs
import Protocols.PQXDH.EdwardsMap

/-!
# Contracts for the opaque leaves of the PQXDH entry points

The extraction leaves opaque the primitives that `pqxdh_initiate` and `pqxdh_accept` call: the
calls into x25519-dalek, SHA-512, the Kyber1024 backend and the random-number generator. The
hand-maintained external files declare them without a body, so Lean knows only their types. Most
calls into curve25519-dalek are not opaque: they are bound to upstream's translated definitions
(below). libsignal's XEdDSA signer and verifier (`PrivateKey::calculate_signature` and
`PublicKey::verify_signature_for_multipart_message`, with `curve25519::PrivateKey::{calculate_signature,
verify_signature}`) are extracted with their bodies. A translation patch routes their three SHA-512
computations through the helper `curve25519::sha512_parts`, which stays external; the
curve25519-dalek items their bodies call are bound to upstream's translated definitions. `SignTotal`,
`VerifyTotal` and `SignVerify` speak of these definitions. The allocation of a string, `<str as ToOwned>::to_owned`, has a
Lean definition in `rust/Libsignal/Translated/Protocol/FunsExternal.lean` and needs no contract.
On every string literal, it returns that string
(`Str.Insts.AllocBorrowToOwnedString.to_owned_toStr`).

A contract states what such a leaf does on an explicit domain: which values or errors it returns,
and that it terminates without panicking. Each contract is a proposition that a theorem takes as a
named hypothesis. A `Result` type allows a panic and a loop, and a contract excludes them only
where it says so. Each contract cites the Rust code it describes. We read that code but did not
check it in Lean, so a contract is trusted unless a theorem proves it, as `clampIntegerContract`
proves `ClampIntegerContract` from upstream. Each has its own row in `Protocols/LEDGER.md`.

Core's `KeyPair::generate`, `PrivateKey::public_key`, `PrivateKey::calculate_agreement` and
`PublicKey::is_torsion_free` are extracted with their bodies, and `GenerateTotal` and the contracts
that name these functions speak of these definitions. The three curve25519-dalek calls they make
(`clamp_integer`, `MontgomeryPoint::to_edwards`, `EdwardsPoint::is_torsion_free`, and the type
`EdwardsPoint`) are bound to upstream `dalek-cryptography/curve25519-dalek` (`«64bit-tables»`
serial configuration), so `ClampIntegerContract`, `TorsionFreeTotal` and the torsion half of
`DerivedCanonical` are proved directly from upstream's theorems rather than assumed. The bodies
still call items of x25519-dalek that have no body in Lean: the types `StaticSecret`, `PublicKey`
and `SharedSecret`, and the functions `From<[u8; 32]> for StaticSecret`, `StaticSecret::to_bytes`,
`From<&StaticSecret> for PublicKey`, `From<[u8; 32]> for PublicKey`, `PublicKey::as_bytes`,
`StaticSecret::diffie_hellman` and `SharedSecret::as_bytes`. Two contracts state what those
x25519-dalek calls compute, in the curve mathematics of upstream
`dalek-cryptography/curve25519-dalek` (RFC 7748):

* `X25519SecretContract`: `StaticSecret` keeps its bytes `x`, and the public key derived from it
  has the bytes `X25519(x, 9)`.
* `X25519AgreementContract`: `PublicKey` keeps its bytes `b`, and agreement of a secret with
  bytes `x` and that key returns the bytes `X25519(x, b)`.

Upstream's `Array.toVector` and `Array.ofVector` (`Proofs.ToAeneas.Array`) read an Aeneas array as
a byte string and back. From `X25519SecretContract` and upstream's `clamp_integer_spec`
(`clampIntegerContract`), `generateTotal_of_contracts` (`Protocols/PQXDH/KeyGen.lean`) proves
`GenerateTotal`.

Several contracts come in two forms, a total form and a fault-or-value form: agreement
(`AgreementPartial`), canonical derived keys (`DerivedCanonicalPartial`), signing and verification
on derived keys (`SignaturePartial`), the Kyber1024 wrappers (`KyberPartial`) and HKDF
(`HkdfSha256Partial`). The total form says that a leaf returns, and what it returns.
`CoreContracts` bundles the total forms for agreement, canonical derived keys and the Kyber1024
wrappers, and `TorsionFreeTotal`, which says that the torsion check returns. `SignatureContracts`
bundles `SignTotal`, `SignVerify` and `VerifyTotal`. The total form for HKDF,
`HkdfSha256Contract H`, is in neither bundle. Every statement that takes `CoreContracts` also has
`HkdfSha256Contract H` as a separate hypothesis.

In the Full realization (`Protocols/PQXDH/Correctness/Full.lean`), `coreReturnsKeys_extracted` and
`jointKeyAgreement_extracted` take `CoreContracts`, and neither `SignatureContracts` nor
`GenerateTotal`. The two `wrapperAgreement_*` statements take `CoreContracts`, `SignatureContracts`
and `GenerateTotal`, the total form for Core's key generator `KeyPair::generate`. The lemmas
`uakeInitiator_agreement_le` and `uakeRecipient_agreement_le`
(`Protocols/PQXDH/Correctness/WrapperRun.lean`) take `CoreContracts`, `SignTotal`, `SignVerify` and
`GenerateTotal`. The restated code-side security bounds `uakeInitiator_secure_dh`,
`uakeInitiator_secure_kem`, and the two `_total` corollaries, and the no-lost-mass theorem
`fullExp_noLostMass` (`Protocols/PQXDH/Security/Full.lean`), take neither `CoreContracts` nor
`PartialContracts`. Each takes narrow outside-crate contracts as separate hypotheses
(`X25519SecretContract`, `X25519AgreementContract`, the `libcrux-ml-kem` contracts, total HKDF
`HkdfSha256Contract`, `RngTotal` for both generator views, and `UuidTryParseTotal` on the
no-fault forms). On signing, the two fault forms take `SignTotal`, `fullExp_noLostMass` takes
`SignatureContracts`, and the two `_total` corollaries take `Sha512PartsTotal` in place of
`SignatureContracts`, from which `signatureContracts_of_contracts` derives it. The four bounds
also take `CoinsDrawsFresh`;
`fullExp_noLostMass` does not. Among the UAKE statements, only the two headline theorems and
their two ε-form corollaries (`Protocols/PQXDH/Security.lean`) bundle these premises; the
code-side BAKE statements (`Protocols/PQXDH/BAKE/Security.lean`) and the FG KEM record
(`FGExtractedKEMContracts` in `Protocols/PQXDH/FG/Premises.lean`) also use the same records,
`ExtractedContracts` and `ExtractedKEMContracts` (`Protocols/PQXDH/Security/Premises.lean`); the
adversary conditions stay explicit hypotheses there.

The theorems on the callers' steps `callerSteps_joint_ok` and `callerAliceSteps_ok`
(`Protocols/PQXDH/Correctness/CallerSteps.lean`) and the component theorems
`callerReturnsKeys_extracted` and `callerJointKeyAgreement_extracted`
(`Protocols/PQXDH/Correctness.lean`) take `AgreementDerived` and `GenerateTotal` as separate
premises, and all but `callerAliceSteps_ok` also take `DerivedCanonical`. None of them takes
`AgreementTotal` or `CoreContracts`. The three main correctness theorems of
`Protocols/PQXDH/Correctness.lean`, `pqxdh_keyAgreement_correct_extracted`,
`pqxdh_correct_extracted` and `sessionSetup_returnsSessions`, take neither `CoreContracts` nor
`GenerateTotal`. Instead, they take the two contracts on x25519-dalek above.
From these and upstream `dalek-cryptography/curve25519-dalek`, their proofs derive
`AgreementDerived` (`agreementDerived_of_contracts`, `Protocols/PQXDH/Agreement.lean`),
`DerivedCanonical` (`derivedCanonical_of_contracts`, `Protocols/PQXDH/Torsion.lean`) and
`GenerateTotal`. These three theorems also replace
`KyberEncapsBackend` and `KyberDecaps` with the six contracts on `libcrux-ml-kem` below.
In addition, the specialized `pqxdh_correct_extracted` takes `LibcruxCiphertextRoundTrip`,
`CoinsDrawsUniform`, and `LibcruxKyberDeltaCorrect` and derives `KyberDeltaCorrectAfterGenerate`
from them via `kyberDeltaAfterGenerate_of_libcrux` (`Protocols/PQXDH/MessageCipher.lean`), whereas
`pqxdh_keyAgreement_correct_extracted` and `sessionSetup_returnsSessions` do not take
`LibcruxCiphertextRoundTrip`.
`Protocols/PQXDH/Correctness/KyberWrappers.lean` proves the two wrapper statements from those six
contracts. `callerFirstMessageSent_extracted` (`Protocols/PQXDH/Correctness/Refinement.lean`)
takes `X25519SecretContract` and `X25519AgreementContract` in place of `AgreementDerived` and
`GenerateTotal`, and keeps `KyberEncapsBackend`.

The fault-or-value form says only what a leaf returns if it returns. The total forms imply the
fault-or-value forms, except two parts, which are stated for every generator, while `SignTotal` and
`KyberEncapsBackend` assume a total generator (`RngTotal`): the first part of `SignaturePartial` and
the part of `KyberPartial` for encapsulation on a 1568-byte key. These two parts are separate
assumptions. For HKDF the implication is proved (`hkdfSha256Partial_of_contract`).
`PartialContracts` bundles the fault-or-value forms from an earlier formulation of the security
bounds. The restated code-side security bounds in `Protocols/PQXDH/Security/Full.lean`
(`uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`, and their `_total` corollaries) and the
headline theorems `pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted`
(`Protocols/PQXDH/Security.lean`) do not use `PartialContracts`; they take narrow outside-crate
contracts instead (bundled as `ExtractedContracts` and `ExtractedKEMContracts` in
`Protocols/PQXDH/Security/Premises.lean`), because the frozen model theorems require total HKDF
and total key-generation operations. `generate` has no fault-or-value form, so `PartialContracts`
does not cover it. The two contracts on x25519-dalek and the proved `ClampIntegerContract` are
stated in one form only.
-/

open Aeneas Aeneas.Std Result
open libsignal_protocol

namespace Protocols.PQXDH

section Rng

variable {R : Type}

/-- On every state in `Dom`, the three methods of the random-number generator terminate without
panicking and return a state in `Dom`, and `fill_bytes` keeps the length of the buffer. This is
the hypothesis that the caller's generator instance is total. The type `rand_core::CryptoRng` does
not guarantee it, because a `CryptoRng` adapter can panic (`rand_core` 0.9.3, `UnwrapErr`,
`src/lib.rs:300-317`). -/
def RngTotal (core : rand_core_1.RngCore R) (Dom : R → Prop) : Prop :=
  ∀ r, Dom r →
    (core.next_u32 r ⦃ _ r' => Dom r' ⦄) ∧ (core.next_u64 r ⦃ _ r' => Dom r' ⦄) ∧
      ∀ buf, core.fill_bytes r buf ⦃ r' buf' => buf'.length = buf.length ∧ Dom r' ⦄

end Rng

section Curve

/-- If the public keys `pk₁` and `pk₂` are those derived from the private keys `sk₁` and `sk₂`,
then agreement of `sk₁` with `pk₂` and of `sk₂` with `pk₁` both succeed with the same 32 bytes.

`PrivateKey::calculate_agreement` (`rust/core/src/curve.rs:296-309`) clamps its scalar
(`rust/core/src/curve/curve25519.rs:170-174`) and computes X25519, and `PrivateKey::public_key`
(`rust/core/src/curve.rs:259-267`) multiplies the clamped scalar into the base point. Both values
are therefore the u-coordinate of the product of the two clamped scalars with the base point. A
clamped scalar is a multiple of 8 in `[2^254, 2^255)`. It is not divisible by the prime group
order `ℓ ≈ 2^252`: a multiple `kℓ` in that range has `k < 8`, while `8 ∣ kℓ` with `ℓ` odd forces
`8 ∣ k`. So both clamped scalars are nonzero modulo `ℓ`, the product point is not the identity,
and its u-coordinate is not zero: the all-zero rejection never triggers.

`agreementDerived_of_contracts` (`Protocols/PQXDH/Agreement.lean`) proves this statement from
`X25519SecretContract` and `X25519AgreementContract`. -/
def AgreementDerived : Prop :=
  ∀ (sk₁ sk₂ : ECPriv) (pk₁ pk₂ : ECPub),
    curve.PrivateKey.public_key sk₁ = .ok (.Ok pk₁) →
      curve.PrivateKey.public_key sk₂ = .ok (.Ok pk₂) →
        ∃ s : Slice U8, s.length = 32 ∧
          curve.PrivateKey.calculate_agreement sk₁ pk₂ = .ok (.Ok s) ∧
          curve.PrivateKey.calculate_agreement sk₂ pk₁ = .ok (.Ok s)

/-- On every private and public key, agreement terminates without panicking and returns either
32 bytes or the error `InvalidKeyAgreement`, which it returns for the all-zero shared value
(`rust/core/src/curve.rs:296-309`). `agreementTotal_of_contracts`
(`Protocols/PQXDH/Agreement.lean`) proves this statement from `X25519SecretContract`,
`X25519AgreementContract` and upstream's `clamp_integer_spec`. -/
def AgreementTotal : Prop :=
  ∀ (sk : ECPriv) (pk : ECPub),
    curve.PrivateKey.calculate_agreement sk pk ⦃ r =>
      (∃ s, r = .Ok s ∧ s.length = 32) ∨ r = .Err .InvalidKeyAgreement ⦄

/-- On every public key, the torsion check `is_torsion_free` returns a Boolean
(`rust/core/src/curve.rs:165-174`). `torsionFreeTotal` (`Protocols/PQXDH/Torsion.lean`) proves
this statement from upstream `dalek-cryptography/curve25519-dalek`. -/
def TorsionFreeTotal : Prop :=
  ∀ pk : ECPub, ∃ b, curve.PublicKey.is_torsion_free pk = .ok b

/-- A public key derived from a private key passes the check `is_canonical` that `pqxdh_accept`
applies to the initiator's ephemeral key (`rust/protocol/src/pqxdh.rs:339`): it is torsion-free
and its encoding is reduced (`rust/core/src/curve.rs:165-190`). A derived key is a multiple of
the base point, which lies in the prime-order subgroup, and its u-coordinate is encoded below
`2^255 - 19`. `derivedCanonical_of_contracts` (`Protocols/PQXDH/Torsion.lean`) proves this
statement from `X25519SecretContract` and upstream `dalek-cryptography/curve25519-dalek`. -/
def DerivedCanonical : Prop :=
  ∀ (sk : ECPriv) (pk : ECPub), curve.PrivateKey.public_key sk = .ok (.Ok pk) →
    libsignal_core.curve.PublicKey.is_canonical pk = .ok true

end Curve

section Signature

/-- When both views of the generator are total on `Dom` and the state is in `Dom`, signing
returns a 64-byte signature and a state in `Dom`. Signing first draws 64 random bytes
(`rust/core/src/curve/curve25519.rs:66-75`). Apart from that draw, its `Result` is always `Ok`
(`rust/core/src/curve.rs:283-294`). -/
def SignTotal : Prop :=
  ∀ {R : Type} (crng : rand_core_1.CryptoRng R) (rng : rand.rng.Rng R) (Dom : R → Prop),
    RngTotal crng.RngCoreInst Dom → RngTotal rng.rand_core_1RngCoreInst Dom →
      ∀ (sk : ECPriv) (msg : Slice U8) (r : R), Dom r →
        curve.PrivateKey.calculate_signature crng rng sk msg r ⦃ res r' =>
          (∃ σ, res = .Ok σ ∧ σ.length = 64) ∧ Dom r' ⦄

/-- A signature that the private key `sk` computes on `msg` verifies under the public key derived
from `sk` (XEdDSA, `rust/core/src/curve/curve25519.rs:66-158`). This is signature completeness
for the identity key used for both signing and agreement. -/
def SignVerify : Prop :=
  ∀ {R : Type} (crng : rand_core_1.CryptoRng R) (rng : rand.rng.Rng R) (sk : ECPriv)
    (pk : ECPub) (msg σ : Slice U8) (r r' : R),
    curve.PrivateKey.public_key sk = .ok (.Ok pk) →
      curve.PrivateKey.calculate_signature crng rng sk msg r = .ok (.Ok σ, r') →
        libsignal_core.curve.PublicKey.verify_signature pk msg σ = .ok true

/-- On every public key, list of message parts and signature, the multipart verification
terminates without a panic and returns a Boolean
(`rust/core/src/curve.rs:138-151`; `rust/core/src/curve/curve25519.rs:119-139`). -/
def VerifyTotal : Prop :=
  ∀ (pk : ECPub) (parts : Slice (Slice U8)) (σ : Slice U8),
    ∃ b, curve.PublicKey.verify_signature_for_multipart_message pk parts σ = .ok b

end Signature

section Curve25519Bytes

/-- curve25519-dalek's `clamp_integer` returns, on every 32-byte array `b`, the 32 little-endian
bytes of RFC 7748's `decodeScalar25519` of `b` (RFC 7748 §5). It clears the three low bits of
byte 0, clears bit 7 of byte 31 and sets bit 6 of byte 31 (`curve25519-dalek` 5.0.0,
`src/scalar.rs:1407-1412`). Proved below (`clampIntegerContract`) from upstream
`Curve25519Dalek.scalar.clamp_integer_spec`. -/
def ClampIntegerContract : Prop :=
  ∀ b : Array U8 32#usize, curve25519_dalek.scalar.clamp_integer b =
    .ok (Array.ofVector (curve25519.encodeLittleEndian 32
      (curve25519.decodeScalar25519 b.toVector)))

/-- `ClampIntegerContract` holds by upstream `Curve25519Dalek.scalar.clamp_integer_spec`, using
only Lean's standard axioms. -/
theorem clampIntegerContract : ClampIntegerContract := by
  intro b
  obtain ⟨r, hr, hnat⟩ := exists_ok_of_spec (Curve25519Dalek.scalar.clamp_integer_spec b)
  have hrhs : (Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32
      (curve25519.decodeScalar25519 b.toVector))).asNat 8 =
      2 ^ 254 + 8 * (b.asNat 8 % 2 ^ 254 / 8) := by
    rw [← Array.decodeLittleEndian_toVector, Array.toVector_ofVector]
    exact (curve25519.decodeLittleEndian_encodeLittleEndian 32
      (curve25519.decodeScalar25519 b.toVector)).trans (by
      rw [curve25519.decodeScalar25519, Array.decodeLittleEndian_toVector,
        Nat.mod_eq_of_lt ((curve25519.clamp_lt _).trans (by norm_num)), curve25519.clamp])
  have heq : r = Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32
      (curve25519.decodeScalar25519 b.toVector)) :=
    Array.eq_of_asNat_eq (ty := .U8) (hnat.trans hrhs.symm)
  exact hr.trans (congrArg ok heq)

/-- x25519-dalek's `StaticSecret` keeps the 32 bytes it is built from, and the public key derived
from a secret with bytes `x` has the bytes `X25519(x, 9)` of RFC 7748 §6.1 (`K_A = X25519(a, 9)`;
`9` is the encoded u-coordinate of the base point). `From<[u8; 32]> for StaticSecret` stores the
bytes unchanged and `StaticSecret::to_bytes` returns them (`x25519-dalek` 3.0.0,
`src/x25519.rs:247-252`, `:235-237`). `From<&StaticSecret> for PublicKey` computes
`EdwardsPoint::mul_base_clamped(secret.0).to_montgomery()` (`:255-260`), and
`PublicKey::as_bytes` returns the bytes of that point (`:50-52`). Upstream proves that the
u-coordinate of the clamped multiple of the Edwards base point is `X25519` on the base point
(`curve25519.x25519Nat_basepoint_edwards`); the contract trusts that x25519-dalek calls those
functions and returns their result. -/
def X25519SecretContract : Prop :=
  (∀ x : Array U8 32#usize, ∃ s,
    x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from x = .ok s ∧
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x) ∧
  ∀ s : x25519_dalek.x25519.StaticSecret, ∃ x pk,
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x ∧
    x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
    x25519_dalek.x25519.PublicKey.as_bytes pk =
      .ok (Array.ofVector (curve25519.X25519 x.toVector (curve25519.encodeUCoordinate 9)))

/-- x25519-dalek's public key keeps the 32 bytes it is built from, and Diffie-Hellman agreement of
a secret with bytes `x` and a public key with bytes `b` returns the bytes `X25519(x, b)` of
RFC 7748 §5, as in the key agreement of RFC 7748 §6.1. `From<[u8; 32]> for PublicKey` stores the
bytes as a `MontgomeryPoint` (`x25519-dalek` 3.0.0, `src/x25519.rs:34-39`), and
`PublicKey::as_bytes` returns them (`:50-52`). `StaticSecret::diffie_hellman` computes
`their_public.0.mul_clamped(self.0)` (`:212-214`): the Montgomery ladder on the point of the
public key with the scalar `clamp_integer` of the secret bytes (`curve25519-dalek` 5.0.0,
`src/montgomery.rs:150-162`). `SharedSecret::as_bytes` returns the bytes of the result
(`:297-299`). -/
def X25519AgreementContract : Prop :=
  (∀ b : Array U8 32#usize, ∃ pk,
    x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from b = .ok pk ∧
    x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b) ∧
  ∀ (s : x25519_dalek.x25519.StaticSecret) (pk : x25519_dalek.x25519.PublicKey)
    (x b : Array U8 32#usize),
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x →
    x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b →
    ∃ ss, x25519_dalek.x25519.StaticSecret.diffie_hellman s pk = .ok ss ∧
      x25519_dalek.x25519.SharedSecret.as_bytes ss =
        .ok (Array.ofVector (curve25519.X25519 x.toVector b.toVector))

/-- Clamping twice gives the same bytes as clamping once: under `ClampIntegerContract`,
`clamp_integer` returns on every array, and on its output it returns that output. -/
theorem ClampIntegerContract.idem (h : ClampIntegerContract) (b : Array U8 32#usize) :
    ∃ c, curve25519_dalek.scalar.clamp_integer b = .ok c ∧
      curve25519_dalek.scalar.clamp_integer c = .ok c := by
  have hfix (k : Vector UInt8 32) :
      curve25519.decodeScalar25519
          (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 k)) =
        curve25519.decodeScalar25519 k := by
    simp only [curve25519.decodeScalar25519]
    rw [curve25519.decodeLittleEndian_encodeLittleEndian,
      Nat.mod_eq_of_lt ((curve25519.clamp_lt _).trans (by norm_num)), clamp_clamp]
  refine ⟨_, h b, ?_⟩
  rw [h, Array.toVector_ofVector, hfix]

/-- Under `X25519SecretContract`, the public-key derivation returns on every secret, and so does
`PublicKey::as_bytes` on the derived key. -/
theorem X25519SecretContract.derive_total (h : X25519SecretContract)
    (s : x25519_dalek.x25519.StaticSecret) : ∃ pk a,
      x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
      x25519_dalek.x25519.PublicKey.as_bytes pk = .ok a := by
  obtain ⟨_, pk, -, hpk, ha⟩ := h.2 s
  exact ⟨pk, _, hpk, ha⟩

end Curve25519Bytes

section KeyGen

/-- On a state in `Dom`, Core's extracted `KeyPair::generate` (`curve.KeyPair.generate`) returns a
curve25519 pair satisfying `ECKeyPairValid` and a state in `Dom`, provided both generator views
are total on `Dom`. It reads 32 bytes through `fill_bytes`, clamps them and derives the public key
(`rust/core/src/curve.rs:327-341`, `rust/core/src/curve/curve25519.rs:27-37`).
`generateTotal_of_contracts` (`Protocols/PQXDH/KeyGen.lean`) proves it from `X25519SecretContract`
and `clampIntegerContract`, through `ClampIntegerContract.idem` (clamping returns, and returns
its output unchanged), the first part of `X25519SecretContract` and
`X25519SecretContract.derive_total`. It does not use which bytes `clamp_integer` returns or which
public key is derived. -/
def GenerateTotal : Prop :=
  ∀ {R : Type} (rng : rand.rng.Rng R) (crng : rand_core_1.CryptoRng R) (Dom : R → Prop),
    RngTotal crng.RngCoreInst Dom → RngTotal rng.rand_core_1RngCoreInst Dom →
      ∀ r : R, Dom r →
        curve.KeyPair.generate rng crng r ⦃ kp r' => ECKeyPairValid kp ∧ Dom r' ⦄

end KeyGen

section Kyber

/-- On a key whose length is not 1568 bytes, encapsulation returns `BadKEMKeyLength` and leaves
the generator state unchanged, because it checks the length before it draws any randomness
(`rust/protocol/src/kem/kyber1024.rs:31-40`). -/
def KyberEncapsBadLength : Prop :=
  ∀ {R : Type} (crng : rand_core_1.CryptoRng R) (key : kem.KeyMaterial kem.Public) (r : R),
    key.data.length ≠ 1568 →
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate crng key r =
        .ok (.Err (), r)

/-- The backend contract for encapsulation. When the generator is total on `Dom` and the state is
in `Dom`, encapsulation on a 1568-byte key terminates without panicking, with a 32-byte shared
secret, a 1568-byte ciphertext and a state in `Dom`. libcrux 0.0.10 converts the key by length
only (`libcrux-ml-kem-0.0.10/src/types.rs:45-54`) and validates nothing else. Its rejection
sampling loop has no bound in the code (`src/sampling.rs:74`, `:95-102`). ePrint 2023/708 proves
that Kyber's sampling, as specified, ends on every seed; that proof is about the algorithm, not this
code, so the contract trusts termination. -/
def KyberEncapsBackend : Prop :=
  ∀ {R : Type} (crng : rand_core_1.CryptoRng R) (Dom : R → Prop), RngTotal crng.RngCoreInst Dom →
    ∀ (key : kem.KeyMaterial kem.Public) (r : R), key.data.length = 1568 → Dom r →
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate crng key r
        ⦃ res r' => (∃ ss ct, res = .Ok (ss, ct) ∧ ss.length = 32 ∧ ct.length = 1568) ∧ Dom r' ⦄

/-- On every secret key and ciphertext, decapsulation terminates without panicking and returns:
`BadKeyLength` if the secret key does not have 3168 bytes; otherwise `BadCiphertext` if the
ciphertext does not have 1568 bytes; otherwise a 32-byte shared secret
(`rust/protocol/src/kem/kyber1024.rs:42-54`). On a mismatched ciphertext, Kyber returns a
pseudorandom secret, not an error, so success says nothing about agreement. `KyberDeltaCorrect`
bounds how often the secrets differ. Termination rests on the same unbounded sampling loop as
encapsulation. -/
def KyberDecaps : Prop :=
  ∀ (sk : kem.KeyMaterial kem.Secret) (ct : Slice U8),
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate sk ct ⦃ res =>
      (sk.data.length ≠ 3168 → res = .Err .BadKeyLength) ∧
      (sk.data.length = 3168 → ct.length ≠ 1568 → res = .Err .BadCiphertext) ∧
      (sk.data.length = 3168 → ct.length = 1568 → ∃ ss, res = .Ok ss ∧ ss.length = 32) ⦄

end Kyber

/-- The contracts on the opaque leaves that the two entry points and the KEM experiment call:
curve25519 agreement and checks, and the Kyber1024 backend. The four theorems of
`Protocols/PQXDH/Correctness/Full.lean` and the lemmas `uakeInitiator_agreement_le` and
`uakeRecipient_agreement_le` take this bundle. The restated code-side security bounds in
`Protocols/PQXDH/Security/Full.lean` (`uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`,
`fullExp_noLostMass`, and the two `_total` corollaries) and the headlines
`pqxdh_secure_dh_extracted` and `pqxdh_secure_kem_extracted` (`Protocols/PQXDH/Security.lean`) do
not take `CoreContracts` or `PartialContracts`; they take narrow outside-crate contracts instead
(bundled as `ExtractedContracts` and `ExtractedKEMContracts` in
`Protocols/PQXDH/Security/Premises.lean`). The statements on the extracted callers' steps take only
the fields they use, as separate premises; the three main correctness theorems derive the
curve25519 fields among them from the two contracts on x25519-dalek and upstream
`dalek-cryptography/curve25519-dalek`'s theorems. -/
structure CoreContracts : Prop where
  /-- Agreement on derived keys; see `AgreementDerived`. -/
  agreementDerived : AgreementDerived
  /-- Agreement terminates on every input; see `AgreementTotal`. -/
  agreementTotal : AgreementTotal
  /-- The torsion check terminates; see `TorsionFreeTotal`. -/
  torsionFreeTotal : TorsionFreeTotal
  /-- Derived public keys are canonical; see `DerivedCanonical`. -/
  derivedCanonical : DerivedCanonical
  /-- Encapsulation rejects a wrong key length; see `KyberEncapsBadLength`. -/
  kyberEncapsBadLength : KyberEncapsBadLength
  /-- The encapsulation backend contract; see `KyberEncapsBackend`. -/
  kyberEncapsBackend : KyberEncapsBackend
  /-- Decapsulation; see `KyberDecaps`. -/
  kyberDecaps : KyberDecaps

/-- The contracts on the opaque signature leaves that the synthetic wrapper calls. -/
structure SignatureContracts : Prop where
  /-- Signing terminates; see `SignTotal`. -/
  signTotal : SignTotal
  /-- Completeness on derived keys; see `SignVerify`. -/
  signVerify : SignVerify
  /-- Verification terminates; see `VerifyTotal`. -/
  verifyTotal : VerifyTotal

section Partial

/-- The fault-or-value form of `AgreementTotal` and `AgreementDerived`. When agreement returns, it
returns 32 bytes or `InvalidKeyAgreement`. When both agreements between two keys with derived
public halves return, they return the same 32 bytes. -/
def AgreementPartial : Prop :=
  (∀ (sk : ECPriv) (pk : ECPub) r, curve.PrivateKey.calculate_agreement sk pk = .ok r →
    (∃ s, r = .Ok s ∧ s.length = 32) ∨ r = .Err .InvalidKeyAgreement) ∧
  ∀ (sk₁ sk₂ : ECPriv) (pk₁ pk₂ : ECPub) r₁ r₂,
    curve.PrivateKey.public_key sk₁ = .ok (.Ok pk₁) →
      curve.PrivateKey.public_key sk₂ = .ok (.Ok pk₂) →
        curve.PrivateKey.calculate_agreement sk₁ pk₂ = .ok r₁ →
          curve.PrivateKey.calculate_agreement sk₂ pk₁ = .ok r₂ →
            r₁ = r₂ ∧ ∃ s, r₁ = .Ok s ∧ s.length = 32

/-- The fault-or-value form of `DerivedCanonical`. When the canonicality check returns on a
derived public key, it returns `true`. -/
def DerivedCanonicalPartial : Prop :=
  ∀ (sk : ECPriv) (pk : ECPub) b, curve.PrivateKey.public_key sk = .ok (.Ok pk) →
    libsignal_core.curve.PublicKey.is_canonical pk = .ok b → b = true

/-- The fault-or-value form of `SignTotal` and `SignVerify`. When signing returns, it returns a
64-byte signature. When verification of a signature by the private key `sk` returns under the
public key derived from `sk`, it returns `true`. -/
def SignaturePartial : Prop :=
  (∀ {R : Type} (crng : rand_core_1.CryptoRng R) (rng : rand.rng.Rng R) (sk : ECPriv)
    (msg : Slice U8) (r r' : R) res,
    curve.PrivateKey.calculate_signature crng rng sk msg r = .ok (res, r') →
      ∃ σ, res = .Ok σ ∧ σ.length = 64) ∧
  ∀ {R : Type} (crng : rand_core_1.CryptoRng R) (rng : rand.rng.Rng R) (sk : ECPriv)
    (pk : ECPub) (msg σ : Slice U8) (r r' : R) b,
    curve.PrivateKey.public_key sk = .ok (.Ok pk) →
      curve.PrivateKey.calculate_signature crng rng sk msg r = .ok (.Ok σ, r') →
        libsignal_core.curve.PublicKey.verify_signature pk msg σ = .ok b → b = true

/-- The fault-or-value form of the Kyber contracts. When encapsulation returns on a key that does
not have 1568 bytes, it returns `BadKEMKeyLength` and the unchanged state. When it returns on a
1568-byte key, it returns a 32-byte secret and a 1568-byte ciphertext. When decapsulation returns,
it follows the three branches of `KyberDecaps`. -/
def KyberPartial : Prop :=
  (∀ {R : Type} (crng : rand_core_1.CryptoRng R) (key : kem.KeyMaterial kem.Public) (r r' : R)
    res, kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate crng key r =
      .ok (res, r') →
    (key.data.length ≠ 1568 → res = .Err () ∧ r' = r) ∧
    (key.data.length = 1568 → ∃ ss ct, res = .Ok (ss, ct) ∧ ss.length = 32 ∧ ct.length = 1568)) ∧
  ∀ (sk : kem.KeyMaterial kem.Secret) (ct : Slice U8) res,
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate sk ct = .ok res →
      (sk.data.length ≠ 3168 → res = .Err .BadKeyLength) ∧
      (sk.data.length = 3168 → ct.length ≠ 1568 → res = .Err .BadCiphertext) ∧
      (sk.data.length = 3168 → ct.length = 1568 → ∃ ss, res = .Ok ss ∧ ss.length = 32)

/-- The fault-or-value form of `HkdfSha256Contract H`. When the helper returns on a 96-byte buffer,
no salt, and `ikm` and `info` in the domain `HkdfSha256Domain` of HKDF-SHA256, it returns `Ok(())`
and the RFC 5869 output computed from the MAC interface `H`. -/
def HkdfSha256Partial (H : crypto.HmacSha256) : Prop :=
  ∀ (ikm info out : Slice U8) r out', out.length = 96 →
    crypto.HkdfSha256Domain none ikm.val info.val →
    crypto.hkdf_sha256 none ikm info out = .ok (r, out') →
      r = .Ok () ∧ out'.length = out.length ∧
        out'.val = crypto.hkdfSha256Okm96 H none ikm.val info.val

/-- The fault-or-value form of the HKDF contract follows from its total form:
`HkdfSha256Contract H` implies `HkdfSha256Partial H`. -/
theorem hkdfSha256Partial_of_contract {H : crypto.HmacSha256} (h : crypto.HkdfSha256Contract H) :
    HkdfSha256Partial H := by
  intro ikm info out r out' h96 h_dom h_eq
  have hs := h ikm info out h96 h_dom
  rw [h_eq] at hs
  simpa using hs

end Partial

/-- The fault-or-value contracts on the opaque leaves that the Full realization calls, for the
MAC interface `H`, except Core's `generate`, which has only the total form `GenerateTotal`.
Retained from an earlier formulation of the security bounds: the restated code-side security bounds
in `Protocols/PQXDH/Security/Full.lean` (`uakeInitiator_secure_dh`, `uakeInitiator_secure_kem`,
and their `_total` corollaries) and the headlines `pqxdh_secure_dh_extracted` and
`pqxdh_secure_kem_extracted` (`Protocols/PQXDH/Security.lean`) do not use `PartialContracts`; they
take narrow outside-crate contracts instead (`ExtractedContracts` and `ExtractedKEMContracts` in
`Protocols/PQXDH/Security/Premises.lean`). -/
structure PartialContracts (H : crypto.HmacSha256) : Prop where
  /-- See `AgreementPartial`. -/
  agreement : AgreementPartial
  /-- See `DerivedCanonicalPartial`. -/
  derivedCanonical : DerivedCanonicalPartial
  /-- See `SignaturePartial`. -/
  signature : SignaturePartial
  /-- See `KyberPartial`. -/
  kyber : KyberPartial
  /-- See `HkdfSha256Partial`. -/
  hkdf : HkdfSha256Partial H

section LibcruxKyber

/-!
The extracted `encapsulate` and `decapsulate` of `kem::kyber1024::Parameters`
(`rust/protocol/src/kem/kyber1024.rs:31-54` in the committed tree, `:31-63` in the patched copy)
have Lean bodies. They call six functions of `libcrux-ml-kem` 0.0.10 that have no Lean body:

* three `TryFrom<&[u8]>` conversions (`MlKemPublicKey`, `MlKemPrivateKey` and `MlKemCiphertext`);
* one `AsRef<[u8]>` conversion, for `MlKemCiphertext`;
* two KEM functions, `kyber1024::encapsulate` and `kyber1024::decapsulate`.

Each contract below states what one of these functions does at the single size that
`kem::kyber1024` uses. The macro `impl_generic_struct!` (`src/types.rs:1-136`) generates the three
types at `:138` (`MlKemCiphertext`), `:139` (`MlKemPrivateKey`) and `:140` (`MlKemPublicKey`).
Each type wraps a byte array `value: [u8; SIZE]` (`:5-7`). Paths are relative to the root of the
crate at the version that `Cargo.lock` pins (`Cargo.lock:2512-2515`). `kyber1024` is the
pre-standard Kyber (`src/lib.rs:104-114`), not ML-KEM.
-/

open libcrux_ml_kem.types

/-- `MlKemPublicKey::<1568>::try_from` on a byte slice returns a key exactly when the slice has
1568 bytes, and otherwise returns the error `TryFromSliceError` (represented as `()` in the Aeneas
library). In `libcrux-ml-kem` 0.0.10 the conversion uses `value.try_into()` into `[u8; SIZE]` and
passes any error through unchanged (`src/types.rs:45-54`, instantiated at `:140`). The call
terminates without a panic. Encapsulation on the honest run uses the success direction. The error
direction gives the rejection of a key of any other length (`KyberEncapsBadLength`). -/
def LibcruxPublicKeyTryFrom : Prop :=
  ∀ s : Slice U8,
    (s.length = 1568 → ∃ pk,
      MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        1568#usize s = .ok (.Ok pk)) ∧
    (s.length ≠ 1568 →
      MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        1568#usize s = .ok (.Err ()))

/-- `MlKemPrivateKey::<3168>::try_from` on a byte slice returns a key exactly when the slice has
3168 bytes, and otherwise returns the error `TryFromSliceError` (`()`). The conversion uses the
same macro body as for public keys (`libcrux-ml-kem` 0.0.10, `src/types.rs:45-54`, instantiated at
`:139`). The call terminates without a panic. The error direction gives the error `BadKeyLength` of
decapsulation. -/
def LibcruxPrivateKeyTryFrom : Prop :=
  ∀ s : Slice U8,
    (s.length = 3168 → ∃ sk,
      MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        3168#usize s = .ok (.Ok sk)) ∧
    (s.length ≠ 3168 →
      MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        3168#usize s = .ok (.Err ()))

/-- `MlKemCiphertext::<1568>::try_from` on a byte slice returns a ciphertext exactly when the slice
has 1568 bytes, and otherwise returns the error `TryFromSliceError` (`()`). The conversion uses the
same macro body as for public keys (`libcrux-ml-kem` 0.0.10, `src/types.rs:45-54`, instantiated at
`:138`). The call terminates without a panic. The error direction gives the error `BadCiphertext`
of decapsulation. -/
def LibcruxCiphertextTryFrom : Prop :=
  ∀ s : Slice U8,
    (s.length = 1568 → ∃ ct,
      MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        1568#usize s = .ok (.Ok ct)) ∧
    (s.length ≠ 1568 →
      MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        1568#usize s = .ok (.Err ()))

/-- `MlKemCiphertext::<1568>::as_ref` returns a slice of 1568 bytes. In `libcrux-ml-kem` 0.0.10 it
returns `&self.value`, the inner `[u8; 1568]` (`src/types.rs:15-21`, instantiated at `:138`), so it
terminates without a panic.

The contract states the length only. The round trip with `try_from` is the separate contract
`LibcruxCiphertextRoundTrip`, which the correctness statements do not take. The only link between
the secret from Alice's encapsulation and the secret from Bob's decapsulation is
`KyberDeltaCorrectAfterGenerate`. That contract is stated over
libsignal's `kem::Key` encapsulation and decapsulation (`Protocols/PQXDH/Kem.lean`). Those two
functions call the extracted wrappers, so the bound already covers the conversions between the two
libcrux calls, `as_ref` and `try_from` included. -/
def LibcruxCiphertextAsRef : Prop :=
  ∀ ct : MlKemCiphertext 1568#usize, ∃ s : Slice U8,
    MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref ct = .ok s ∧
      s.length = 1568

/-- `MlKemCiphertext::<1568>::try_from` and `as_ref` are inverses of each other: `try_from` on a
slice `s` returns the ciphertext `ct` exactly when `as_ref` on `ct` returns `s`. In
`libcrux-ml-kem` 0.0.10, the ciphertext is a struct with one field `value: [u8; 1568]`
(`src/types.rs:5-7`, instantiated at `:138`). `try_from` copies the slice into `value`
(`:45-54`), and `as_ref` returns `&self.value` (`:15-21`). The direction from `try_from` to
`as_ref` says that converting bytes to a ciphertext and back gives the same bytes. The other
direction says that the bytes determine the ciphertext.

The correctness statements do not take this contract. `decapsulate_of_exported`
(`Protocols/PQXDH/Correctness/KyberWrappers.lean`) uses it to show that libsignal's extracted
`decapsulate` passes to libcrux the ciphertext whose bytes it receives. -/
def LibcruxCiphertextRoundTrip : Prop :=
  ∀ (s : Slice U8) (ct : MlKemCiphertext 1568#usize),
    MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        1568#usize s = .ok (.Ok ct) ↔
      MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref ct = .ok s

/-- `kyber1024::encapsulate` returns a ciphertext and a 32-byte shared secret for every public key
and every 32 bytes of randomness (`libcrux-ml-kem` 0.0.10, `src/mlkem1024.rs:646-665`). Its Rust
signature has no `Result`, so the contract asserts only that the call terminates without a panic
and says nothing about the returned values. Termination rests on the sampling of the public matrix,
whose loop has no bound in the code (`src/sampling.rs:75-105`, marked `verification_status(lax)` at
`:74`). The contract trusts termination. `Protocols/CONTRACTS.md` reviews this claim. -/
def LibcruxKyberEncapsTotal : Prop :=
  ∀ (pk : MlKemPublicKey 1568#usize) (rnd : Array U8 32#usize),
    ∃ ct ss, libcrux_ml_kem.mlkem1024.kyber.encapsulate pk rnd = .ok (ct, ss)

/-- `kyber1024::decapsulate` returns a 32-byte shared secret for every private key and ciphertext
(`libcrux-ml-kem` 0.0.10, `src/mlkem1024.rs:671-694`). Its Rust signature has no `Result`, so the
contract asserts only that the call terminates without a panic. On a ciphertext that does not match
the key, Kyber uses implicit rejection and returns a pseudorandom secret instead of an error. The
contract says nothing about which secret is returned. Decapsulation re-encrypts and samples the
same public matrix as encapsulation, so termination rests on the same unbounded loop. -/
def LibcruxKyberDecapsTotal : Prop :=
  ∀ (sk : MlKemPrivateKey 3168#usize)
    (ct : MlKemCiphertext 1568#usize),
    ∃ ss, libcrux_ml_kem.mlkem1024.kyber.decapsulate sk ct = .ok ss

end LibcruxKyber

section Uuid

/-- `Uuid::try_parse` in `uuid` 1.23.4 (`Cargo.lock:5982-5985`) returns a UUID or an error on every
string. It calls `try_parse_ascii` on the input bytes (`src/parser.rs:110-112`). That function
matches on the result of the private `try_parse` and maps any error to
`Error(ErrorKind::ParseOther)` (`:137-144`). The private `try_parse` matches on the input length
with slice patterns. Length 32 goes to `parse_simple` and length 36 goes to `parse_hyphenated`.
Length 38 enters `parse_hyphenated` only when the input is wrapped in braces `{...}`, and length 45
only when it starts with the lowercase prefix `urn:uuid:`. Every other input returns an error
(`:147-163`). Both parsers check the length again and run bounded loops of at most 16 and 8 steps
that return early on an invalid hex digit or hyphen (`:208-225`, `:253-275`). They index the input
only below that length and index their two 256-entry tables only with a byte (`:188-283`, tables at
`:285` and `:305`).

The contract is stated for every `Str`. On the honest path, the only caller is
`ServiceId::parse_from_service_id_string`, which calls `try_parse` only on 36 bytes, the length of
the hyphenated form (`rust/core/src/address.rs:263-280` in the committed tree, `:267-284` in the
patched copy; `src/fmt.rs:292`). The contract says nothing about which UUID or error is returned.
The account check `IdentityKey::is_same_account` compares the two parsed service ids, and its
Boolean result passes through the run as the flag `self_session`. -/
def UuidTryParseTotal : Prop :=
  ∀ s : Str, ∃ r, uuid.parser.Uuid.try_parse s = .ok r

end Uuid

section Sha512

/-- Totality of the opaque in-crate multipart SHA-512 translation-patch adapter
(`rust/core/src/curve/curve25519.rs`, translation patch `core-curve_curve25519-sha512_parts`),
which initializes `Sha512`, loops `update` across the three slice arrays `(p1, p2, p3)`, and calls
`finalize` over the `sha2` crate. The adapter stays opaque in
`rust/Libsignal/Translated/Core/FunsExternal.lean` because of Charon generic-associated-type
limits on `sha2`, so the adapter's loop and ordering over `sha2` are trusted through this
contract. On every triple `(p1, p2, p3)`, it terminates without panicking and returns a 64-byte
digest.

XEdDSA signing (`calculate_signature`) calls `sha512_parts` twice and verification
(`verify_signature`) calls it once with the exact same challenge inputs when the public key
recovers the signing Edwards point. Because `sha512_parts` is a Lean function, determinism is
automatic and totality alone suffices for `SignTotal`, `VerifyTotal`, and `SignVerify`.

Scope note: because the contract quantifies over arbitrary Lean slices, it is stronger than the
Rust adapter only at aggregate inputs of `2^125` bytes or more (where checked `u128` bit-length
multiplication in `sha2` would overflow; this workspace's release profile disables overflow
checks for `sha2` at `Cargo.toml:257-258`). -/
def Sha512PartsTotal : Prop :=
  ∀ (p1 p2 p3 : Slice (Slice U8)),
    ∃ out : Array U8 64#usize, _root_.curve.curve25519.sha512_parts p1 p2 p3 = .ok out

end Sha512

end Protocols.PQXDH

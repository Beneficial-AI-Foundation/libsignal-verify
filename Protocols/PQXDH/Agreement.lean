/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Core.Curve.PrivateKey
import Libsignal.Proofs.Subtle.ConstantTimeEq
import Protocols.PQXDH.BranchHelpers
import Protocols.PQXDH.Contracts
import Protocols.PQXDH.X25519

/-!
# Key agreement from the contracts on x25519-dalek

Core's `PrivateKey::calculate_agreement` (`rust/core/src/curve.rs:296-309`) builds the private key
from its bytes (`clamp_integer`, then `StaticSecret::from`), wraps the public bytes in an
x25519-dalek `PublicKey`, computes `diffie_hellman` and takes the bytes of the shared secret. It
compares them in constant time with 32 zero bytes and returns `InvalidKeyAgreement` when they are
all zero, otherwise the 32 bytes.

* `agreementDerived_of_contracts` proves `AgreementDerived` from `X25519SecretContract` and
  `X25519AgreementContract`. A derived public key has the bytes `X25519(c, 9)` of the clamped
  private bytes `c`, so the two agreements give `X25519(c₁, X25519(c₂, 9))` and
  `X25519(c₂, X25519(c₁, 9))`, which are equal (`x25519_basepoint_comm`) and not the encoding of
  `0` (`x25519_basepoint_ne_zero`). The clamp is read off the successful `public_key` calls, so
  no contract on `clamp_integer` is needed.
* `agreementTotal_of_contracts` proves `AgreementTotal` from `ClampIntegerContract`,
  `X25519SecretContract` and `X25519AgreementContract`: on every pair of keys the call returns
  either 32 bytes or `InvalidKeyAgreement`.

The comparison with zero uses `subtle`'s `ConstantTimeEq` for byte slices, through its model and
`Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice`.
-/

open Aeneas Aeneas.Std Result

namespace Protocols.PQXDH

/-- Under `X25519SecretContract`, a public key that `public_key` derives from the private bytes
`b` has the bytes `X25519(c, 9)`, where `c` is what `clamp_integer` returns on `b`. -/
private theorem public_key_djb_bytes (hX : X25519SecretContract) {b : Array U8 32#usize}
    {pk : ECPub}
    (h : libsignal_core.curve.PrivateKey.public_key { key := .DjbPrivateKey b } = .ok (.Ok pk)) :
    ∃ c, curve25519_dalek.scalar.clamp_integer b = .ok c ∧
      pk = ⟨.DjbPublicKey
        (ofBytes32 (curve25519.X25519 (bytes32 c) (curve25519.encodeUCoordinate 9)))⟩ := by
  rw [libsignal_core.curve.PrivateKey.public_key_djb_eq] at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨c, hc, sec, hsec, pk', hpk', a, ha, h⟩ := h
  obtain ⟨sec', hsec', hbytes⟩ := hX.1 c
  obtain rfl := Result.ok_injective (hsec.symm.trans hsec')
  obtain ⟨x, pk'', hx, hpk'', ha'⟩ := hX.2 sec
  obtain rfl := Result.ok_injective (hbytes.symm.trans hx)
  obtain rfl := Result.ok_injective (hpk'.symm.trans hpk'')
  obtain rfl := Result.ok_injective (ha.symm.trans ha')
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
  exact ⟨c, hc, h.symm⟩

/-- Under the two x25519-dalek contracts, agreement of the private bytes `b`, which
`clamp_integer` turns into `c`, with the public bytes `a` returns `InvalidKeyAgreement` when
`X25519(c, a)` is all zero and the bytes `X25519(c, a)` otherwise. -/
private theorem calculate_agreement_djb (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) {b c : Array U8 32#usize}
    (hc : curve25519_dalek.scalar.clamp_integer b = .ok c) (a : Array U8 32#usize) :
    libsignal_core.curve.PrivateKey.calculate_agreement { key := .DjbPrivateKey b }
        { key := .DjbPublicKey a } =
      .ok (if ofBytes32 (curve25519.X25519 (bytes32 c) (bytes32 a)) = Array.repeat 32#usize 0#u8
        then .Err .InvalidKeyAgreement
        else .Ok (ofBytes32 (curve25519.X25519 (bytes32 c) (bytes32 a))).to_slice) := by
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, hpk, hpkb⟩ := hXA.1 a
  obtain ⟨ss, hss, hssb⟩ := hXA.2 sec pk c a hbytes hpkb
  have hslice (v w : Array U8 32#usize) : v.to_slice = w.to_slice ↔ v = w := by
    rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, Array.eq_iff]
  simp only [libsignal_core.curve.PrivateKey.calculate_agreement,
    libsignal_core.curve.curve25519.PrivateKey.Insts.CoreConvertFromArrayU832.from,
    libsignal_core.curve.curve25519.PrivateKey.calculate_agreement, hc, hsec, hpk, hss, hssb,
    bind_ok, lift]
  rw [Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice _ _ (by simp)]
  by_cases hz : ofBytes32 (curve25519.X25519 (bytes32 c) (bytes32 a)) = Array.repeat 32#usize 0#u8
  · simp [hz, Bool.Insts.CoreConvertFromChoice.from]
  · simp [hz, hslice, Bool.Insts.CoreConvertFromChoice.from]

/-- Under `X25519SecretContract` and `X25519AgreementContract`, agreement between derived keys
succeeds on both sides with the same 32 bytes: `AgreementDerived`. -/
theorem agreementDerived_of_contracts (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) : AgreementDerived := by
  rintro ⟨⟨b₁⟩⟩ ⟨⟨b₂⟩⟩ pk₁ pk₂ h₁ h₂
  obtain ⟨c₁, hc₁, rfl⟩ := public_key_djb_bytes hX h₁
  obtain ⟨c₂, hc₂, rfl⟩ := public_key_djb_bytes hX h₂
  have hne : ofBytes32 (curve25519.X25519 (bytes32 c₁)
      (curve25519.X25519 (bytes32 c₂) (curve25519.encodeUCoordinate 9))) ≠
      Array.repeat 32#usize 0#u8 := by
    rw [← ofBytes32_encodeUCoordinate_zero]
    exact ofBytes32_injective.ne (x25519_basepoint_ne_zero _ _)
  simp only [_root_.curve.PrivateKey.calculate_agreement]
  rw [calculate_agreement_djb hX hXA hc₁, calculate_agreement_djb hX hXA hc₂, bytes32_ofBytes32,
    bytes32_ofBytes32, x25519_basepoint_comm (bytes32 c₂) (bytes32 c₁)]
  simp only [hne, ↓reduceIte]
  exact ⟨_, by simp, rfl, rfl⟩

/-- Under `ClampIntegerContract`, `X25519SecretContract` and `X25519AgreementContract`, agreement
returns on every pair of keys, either 32 bytes or `InvalidKeyAgreement`: `AgreementTotal`. -/
theorem agreementTotal_of_contracts (hClamp : ClampIntegerContract) (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) : AgreementTotal := by
  rintro ⟨⟨b⟩⟩ ⟨⟨a⟩⟩
  simp only [_root_.curve.PrivateKey.calculate_agreement]
  rw [calculate_agreement_djb hX hXA (hClamp b)]
  split_ifs <;> simp

end Protocols.PQXDH

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Correctness.KyberWrappers

/-!
# Correctness of PQXDH with fewer premises on libsignal's own code

This file states the three correctness theorems of `Protocols/PQXDH/Correctness.lean`,
`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and
`sessionSetup_returnsSessions`, with the same conclusions and fewer premises on libsignal's own
code. Their proofs are stubs.

Against the theorems of the same names in `Protocols.PQXDH`, the premises change as follows:

* `CoreContracts` is removed. Of its fields, the theorems keep `AgreementDerived` and
  `DerivedCanonical` as two separate premises. The proofs in `Protocols.PQXDH` do not use
  `AgreementTotal`, `TorsionFreeTotal` or `KyberEncapsBadLength`. Because `encapsulate` and
  `decapsulate` of `kem::kyber1024::Parameters` now have extracted Lean bodies, the theorems
  replace `KyberEncapsBackend` and `KyberDecaps` with the six contracts on `libcrux-ml-kem` 0.0.10
  in `Protocols/PQXDH/Contracts.lean`. `kyberEncapsBackend_of_libcrux` and
  `kyberDecaps_of_libcrux` of `Protocols/PQXDH/Correctness/KyberWrappers.lean` prove the two
  wrapper statements from those six contracts.
  `str::to_owned` needs no premise: it has a Lean definition that decodes UTF-8, and it returns
  the string on every string literal.
* The two premises asserting that the account check returns are removed. In their place, the
  theorems take `UuidTryParseTotal`, a contract on `uuid` 1.23.4, and `AddressFitsInMemory` for
  each of the two addresses.
* Every other premise remains, the HKDF contract `hH` included.

The fixtures of the new definitions and of the extracted Kyber wrappers are in
`ProtocolsTest/PQXDH/PremiseFixtures.lean`.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std Result
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH.Reduced

variable {Rand Msg C IdC IdK : Type}

open libsignal_protocol.state in
/-- **Key agreement of PQXDH on the extracted callers' steps, with fewer premises on libsignal's
own code.** The conclusion matches `Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted`: for all
timestamps `tsS` and `tsK`, both callers return keys with probability `1` in one honest run on the
extracted entry points, and with probability at least `1 - δ` their joint key records agree and the
chain index is `0`. The code premises are the two curve25519 contracts `AgreementDerived` and
`DerivedCanonical`, the signature and key-generation contracts, the HKDF contract for some MAC
interface `H`, the six contracts on `libcrux-ml-kem` and `UuidTryParseTotal`. The remaining
premises are the honest-input premises from `Protocols.PQXDH`, `AddressFitsInMemory` for both
addresses and the bound `δ` on the Kyber correctness error after key generation. The proof is a
stub. -/
theorem pqxdh_keyAgreement_correct_extracted (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true} := by
  sorry

open libsignal_protocol.state in
/-- **Correctness of the first message of PQXDH on the extracted callers' steps, with fewer
premises on libsignal's own code.** The conclusion matches
`Protocols.PQXDH.pqxdh_correct_extracted`: for all timestamps `tsS` and `tsK` and every plaintext
`m`, in one honest run on the extracted entry points followed by the first message, Bob decrypts
`m`, the two joint key records agree and the chain index is `0`, with probability at least
`1 - δ`. The premises are those of `pqxdh_keyAgreement_correct_extracted` in this namespace,
together with perfect correctness of `P.aead`. The proof is a stub. -/
theorem pqxdh_correct_extracted [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (m : Msg)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hAead : AEAD.PerfectlyCorrect P.aead)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist
      (callerFirstMessageExp P EntryPoints.extracted c tsS tsK m) {true} := by
  sorry

open libsignal_protocol.state in
/-- **Both session set-ups return sessions, with fewer premises on libsignal's own code.** The
conclusion matches `Protocols.PQXDH.sessionSetup_returnsSessions`: `sessionSetupExp` returns `true`
with probability `1`. Relative to `pqxdh_keyAgreement_correct_extracted` in this namespace, the
premises replace the 96-byte HKDF contract with the RFC 5869 contract `HkdfSha256RfcContract H`,
drop the Kyber bound `δ`, and add the assumption `InitialStateContract` on `spqr::initial_state`.
The proof is a stub. -/
theorem sessionSetup_returnsSessions (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    -- honest data
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    -- address names that fit in memory
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c tsS tsK) {true} = 1 := by
  sorry

end Protocols.PQXDH.Reduced

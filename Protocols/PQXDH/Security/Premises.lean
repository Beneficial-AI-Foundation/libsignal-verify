/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Defs
import Protocols.PQXDH.Security.Requirements

/-!
# Premise records of the code-side PQXDH security headlines

The two headline theorems of `Protocols/PQXDH/Security.lean` take their premises in two records:

* `ExtractedContracts P prm q` holds the premises that both headlines share: the
  extraction-boundary contracts — on crates outside libsignal (`x25519-dalek`, `libcrux-ml-kem`,
  `uuid`) and on the opaque libsignal adapters `curve25519::sha512_parts` (over `sha2`) and
  `crypto::hkdf_sha256` (over `hkdf`) — a domain `Dom` on which both views of the generator are
  total and which contains every state from `P.coins`, the generator contract `CoinsDrawsFresh P q`
  for `q` draws, the Kyber1024 shape of the key pairs from `P.pqKeygen`, and the size of the two
  protocol addresses.
* `ExtractedKEMContracts P εpk δ` holds the premises of the KEM-route headline only: the libcrux
  ciphertext round trip, the bound `εpk` on the probability of each Kyber public key, and the
  Kyber correctness error `δ`.

The HMAC-SHA256 function `H` of the HKDF contract and the domain `Dom` appear in no conclusion, so
the shared record states them existentially. Both the `_total` corollaries in
`Protocols/PQXDH/Security/Full.lean` and the `_extracted` headlines in
`Protocols/PQXDH/Security.lean` take these records, and are logically equivalent to the earlier
unbundled `_total` forms recorded in `ProtocolsTest/PQXDH/FaithfulnessUAKE.lean`. No field is a
hardness assumption.
-/

open OracleSpec OracleComp NNReal ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen.UAKE (UParams)

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}

/-- The premises that both code-side headlines share, for `q` draws of Alice's generator: the
extraction-boundary contracts (on crates outside libsignal — `x25519-dalek`, `libcrux-ml-kem`,
`uuid` — and on the opaque libsignal adapters `curve25519::sha512_parts` and
`crypto::hkdf_sha256`), a common generator domain, the generator contract `CoinsDrawsFresh P q`,
the shape of the Kyber key pairs, and the size of the two addresses. -/
structure ExtractedContracts (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (q : ℕ) :
    Prop where
  /-- See `X25519SecretContract`. -/
  x25519Secret : X25519SecretContract
  /-- See `X25519AgreementContract`. -/
  x25519Agreement : X25519AgreementContract
  /-- See `LibcruxPublicKeyTryFrom`. -/
  pkFrom : LibcruxPublicKeyTryFrom
  /-- See `LibcruxPrivateKeyTryFrom`. -/
  skFrom : LibcruxPrivateKeyTryFrom
  /-- See `LibcruxCiphertextTryFrom`. -/
  ctFrom : LibcruxCiphertextTryFrom
  /-- See `LibcruxCiphertextAsRef`. -/
  ctRef : LibcruxCiphertextAsRef
  /-- See `LibcruxKyberEncapsTotal`. -/
  encapsTotal : LibcruxKyberEncapsTotal
  /-- See `LibcruxKyberDecapsTotal`. -/
  decapsTotal : LibcruxKyberDecapsTotal
  /-- See `Sha512PartsTotal`. -/
  sha512 : Sha512PartsTotal
  /-- Some HMAC-SHA256 function satisfies the HKDF contract `crypto.HkdfSha256Contract`. -/
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  /-- See `UuidTryParseTotal`. -/
  uuid : UuidTryParseTotal
  /-- Both views of the generator are total (`RngTotal`) on one domain `Dom` that contains every
  state drawn from `P.coins`. -/
  rng : ∃ Dom : Rand → Prop,
    RngTotal P.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support P.coins, Dom r
  /-- At most `q` draws of Alice's threaded generator are independent and uniform; see
  `CoinsDrawsFresh`. -/
  drawsFresh : CoinsDrawsFresh P q
  /-- Every Kyber key pair from `P.pqKeygen` has the Kyber1024 lengths (`PQKeyPairShape`). -/
  pqKeyShape : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp
  /-- Both protocol addresses fit in memory (`AddressFitsInMemory`). -/
  addrFits : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b

/-- The premises of the KEM-route code-side headline only: the libcrux ciphertext round trip, the
bound `εpk` on the probability that `P.pqKeygen` returns any given public key, and the Kyber
correctness error `δ`. -/
structure ExtractedKEMContracts (P : Params Rand Msg C IdC IdK) (εpk : ℝ) (δ : ℝ≥0) : Prop where
  /-- See `LibcruxCiphertextRoundTrip`. -/
  ctRoundTrip : LibcruxCiphertextRoundTrip
  /-- `P.pqKeygen` returns each public key with probability at most `εpk`. -/
  pkMaxProb : ∀ pk : PQPub,
    (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk
  /-- See `LibcruxKyberDeltaCorrect`. -/
  deltaCorrect : LibcruxKyberDeltaCorrect P δ

end Protocols.PQXDH

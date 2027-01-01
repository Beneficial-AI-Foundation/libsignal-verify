/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Libsignal.Proofs.Protocol.SessionCore.ReuseMatchingSession
import Libsignal.Proofs.Protocol.State.Session.SessionRecord.PromoteMatchingSession
import Libsignal.Proofs.Subtle.ConstantTimeEq
import Protocols.PQXDH.KemKeyGen
import Protocols.PQXDH.MessageCipher
import Protocols.PQXDH.Security
import Protocols.PQXDH.Security.Full
import Protocols.PQXDH.Security.Premises
import Protocols.PQXDH.Security.PromotionFacts
import Protocols.PQXDH.XEdDSA
import ProtocolsTest.PQXDH.CodeSecurityFixtures

/-!
# Fixtures for Gate C2: XEdDSA, Kyber keygen, session promotion, and reduced premises

Every named fixture theorem in this file is proved with zero `sorry` and zero `sorryAx`:

* Frozen 15-field `LegacyExtractedContracts` (matching the original `ExtractedContracts` before
  replacing `sig : SignatureContracts` with `sha512 : Sha512PartsTotal`), its inhabitance witness,
  and verbatim type-level legacy derivation implications for both DH and KEM `_total` and
  `_extracted` bounds (including derivations from the untouched fault forms and
  `fullExp_noLostMass`).
* Conditional joint satisfiability of the reduced headline premises given the extraction-boundary
  contracts taken as arguments: shape-only `toyP` / `toyP320` assembly for `idleA` and
  `guardedHonestA`, concrete `toyPQDist16` witnessing simultaneous `PQKeyPairShape` and
  `pkMaxProb ≤ 1 / 16` (`0 sorryAx`), and a **single-record KEM witness**
  (`c2_unified_kem_witness`) on `Pstar := compP okAE pqDist` (`bufParams 160 okAE pqDist`) at
  `idleA` and `Budget.zero` (`q = 1`) where `ExtractedContracts`, `ExtractedKEMContracts`
  (`δ ≤ 1 / 8`), fitting, `Within Budget.zero`, `hβF`, honest completion
  (`1 - δ ≤ Pr[complete]` and `0 < Pr[complete]` via `guardedHonestA` at 160 bytes), and
  conditional non-triviality of the exact KEM headline right-hand side (`≤ 3 / 32` for `.oneTime`,
  `≤ 3 / 8` for `.lastResort`, `< 1 / 2` given explicit `≤ ε` bounds with `ε ≤ 1 / 32` on all 8
  real reduction advantages) all hold on `Pstar`; plus the matching conditional 5-term DH
  right-hand-side bound (`c2_rhs_lt_half_dh`, `≤ 5 / 32`) on `Pstar`, and a separate pure
  arithmetic control (`c2_rhs_lt_half_kem`) checking nonzero `.oneTime` `collTerm` at
  `honestBudget`.
* Clamping audit witness on the unclamped all-zero 32-byte key (`c2_outer_clamps_unclamped`).
* Conditional Kyber packaging witness (`c2_kemKeyPairGenerate_shape`) invoking the assumption-free
  theorem `kemKeyPairGenerate_shape_of_params`.
* Eight concrete `SessionRecord` promotion and `reuse_matching_session` fixtures (including an
  interior-match fixture with distinct surviving neighbors and pending-prekey clearing verifying
  `PromotedArchive`) proved directly by unfolding without invoking any deferred specification
  theorem.

Live type-ascribed unification checks connecting `NewTotalDHType`, `NewTotalKEMType`,
`NewExtractedDHType`, and `NewExtractedKEMType` to the live restated theorems reside in
`ProtocolsTest/PQXDH/C2Axioms.lean`.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std Result
open libsignal_protocol
open Protocols.Realization
open Protocols.PQXDH
open Protocols.PQXDH.Fixtures
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind mult collTerm
  sigRed odhRed₅ odhRed₆ ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆
  genODHAdvantage genCCAAdvantage genPRFAdvantage
  idleA idleA_within honestBudget)

namespace Protocols.PQXDH.C2Fixtures

noncomputable section

open scoped Protocols.PQXDH

/-! ## Frozen 15-field `LegacyExtractedContracts` and verbatim legacy derivation implications -/

/-- Frozen 15-field `ExtractedContracts` record prior to replacing `sig : SignatureContracts` with
`sha512 : Sha512PartsTotal`. Kept verbatim here so legacy derivation implications quantify over the
original record rather than the updated `ExtractedContracts`. -/
structure LegacyExtractedContracts {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (q : ℕ) : Prop where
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
  /-- Original signature bundle field (`SignatureContracts`). -/
  sig : SignatureContracts
  /-- Some HMAC-SHA256 function satisfies `crypto.HkdfSha256Contract`. -/
  hkdf : ∃ H : crypto.HmacSha256, crypto.HkdfSha256Contract H
  /-- See `UuidTryParseTotal`. -/
  uuid : UuidTryParseTotal
  /-- Common total RNG domain containing `support P.coins`. -/
  rng : ∃ Dom : Rand → Prop,
    RngTotal P.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom ∧
    ∀ r ∈ support P.coins, Dom r
  /-- See `CoinsDrawsFresh`. -/
  drawsFresh : CoinsDrawsFresh P q
  /-- Every Kyber key pair from `P.pqKeygen` has `PQKeyPairShape`. -/
  pqKeyShape : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp
  /-- Both protocol addresses fit in memory. -/
  addrFits : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b

/-- Converting a frozen `LegacyExtractedContracts` record to the updated `ExtractedContracts`
requires `Sha512PartsTotal`, because `SignatureContracts` does not constrain `sha512_parts` on
arbitrary slice triples. -/
theorem LegacyExtractedContracts.toExtracted {Rand Msg C IdC IdK : Type}
    {P : Params Rand Msg C IdC IdK} {prm : UParams codeTypes} {q : ℕ}
    (h : LegacyExtractedContracts P prm q) (hSha : Sha512PartsTotal) :
    ExtractedContracts P prm q where
  x25519Secret := h.x25519Secret
  x25519Agreement := h.x25519Agreement
  pkFrom := h.pkFrom
  skFrom := h.skFrom
  ctFrom := h.ctFrom
  ctRef := h.ctRef
  encapsTotal := h.encapsTotal
  decapsTotal := h.decapsTotal
  sha512 := hSha
  hkdf := h.hkdf
  uuid := h.uuid
  rng := h.rng
  drawsFresh := h.drawsFresh
  pqKeyShape := h.pqKeyShape
  addrFits := h.addrFits

/-- Converting an updated `ExtractedContracts` record back to `LegacyExtractedContracts` given an
abstract `SignatureContracts` witness (zero `sorryAx`). -/
theorem ExtractedContracts.toLegacy {Rand Msg C IdC IdK : Type}
    {P : Params Rand Msg C IdC IdK} {prm : UParams codeTypes} {q : ℕ}
    (h : ExtractedContracts P prm q) (hS : SignatureContracts) :
    LegacyExtractedContracts P prm q where
  x25519Secret := h.x25519Secret
  x25519Agreement := h.x25519Agreement
  pkFrom := h.pkFrom
  skFrom := h.skFrom
  ctFrom := h.ctFrom
  ctRef := h.ctRef
  encapsTotal := h.encapsTotal
  decapsTotal := h.decapsTotal
  sig := hS
  hkdf := h.hkdf
  uuid := h.uuid
  rng := h.rng
  drawsFresh := h.drawsFresh
  pqKeyShape := h.pqKeyShape
  addrFits := h.addrFits

/-- Conditional inhabitance witness: given the extraction-boundary contracts (`X25519*`,
`Libcrux*`, `HkdfSha256Contract H`, `UuidTryParseTotal`) and `SignatureContracts` taken as
arguments, every remaining field of `LegacyExtractedContracts` holds at `toyP`. -/
theorem c2_legacyExtractedContracts_inhabited (d : libsignal_core.address.DeviceId)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    LegacyExtractedContracts toyP (toyPrm d) 1 where
  x25519Secret := hX
  x25519Agreement := hXA
  pkFrom := hPkFrom
  skFrom := hSkFrom
  ctFrom := hCtFrom
  ctRef := hCtRef
  encapsTotal := hEncL
  decapsTotal := hDecL
  sig := hS
  hkdf := ⟨H, hH⟩
  uuid := hUuid
  rng := ⟨fun _ => True, rngTotal_buf, rngTotal_buf, fun _ _ => trivial⟩
  drawsFresh := coinsDrawsFresh_buf 1 160 (by decide) _ _
  pqKeyShape := toy_pqKeyShape 160
  addrFits := toyPrm_addrFits d

/-- Verbatim statement type of the restated `uakeInitiator_secure_dh_total`. -/
abbrev NewTotalDHType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    Sha512PartsTotal → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    UuidTryParseTotal →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')

/-- Verbatim legacy statement type of `uakeInitiator_secure_dh_total` (taking
`SignatureContracts`). -/
abbrev OldTotalDHType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    SignatureContracts → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    UuidTryParseTotal →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')

/-- Verbatim statement type of the restated `uakeInitiator_secure_kem_total`. -/
abbrev NewTotalKEMType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxCiphertextRoundTrip →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    Sha512PartsTotal → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    UuidTryParseTotal →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) →
    ∀ (εpk : ℝ), (∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) →
    ∀ (δ : ℝ≥0), LibcruxKyberDeltaCorrect P δ →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β → (β.ch.steps + β.po.steps + 1 < 2 ^ 768) →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')

/-- Verbatim legacy statement type of `uakeInitiator_secure_kem_total` (taking
`SignatureContracts`). -/
abbrev OldTotalKEMType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxCiphertextRoundTrip →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    SignatureContracts → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    UuidTryParseTotal →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) →
    ∀ (εpk : ℝ), (∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) →
    ∀ (δ : ℝ≥0), LibcruxKyberDeltaCorrect P δ →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β → (β.ch.steps + β.po.steps + 1 < 2 ^ 768) →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')

/-- Verbatim statement type of the restated `pqxdh_secure_dh_extracted`. -/
abbrev NewExtractedDHType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β →
    ExtractedContracts P prm (max 1 β.ch.challenges) →
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')

/-- Verbatim legacy statement type of `pqxdh_secure_dh_extracted` (taking frozen 15-field
`LegacyExtractedContracts`). -/
abbrev OldExtractedDHType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β →
    LegacyExtractedContracts P prm (max 1 β.ch.challenges) →
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')

/-- Verbatim statement type of the restated `pqxdh_secure_kem_extracted`. -/
abbrev NewExtractedKEMType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β → (β.ch.steps + β.po.steps + 1 < 2 ^ 768) →
    ExtractedContracts P prm (max 1 β.ch.challenges) →
    ∀ (εpk : ℝ) (δ : ℝ≥0), ExtractedKEMContracts P εpk δ →
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')

/-- Verbatim legacy statement type of `pqxdh_secure_kem_extracted` (taking frozen 15-field
`LegacyExtractedContracts`). -/
abbrev OldExtractedKEMType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    ∀ (β : AKE.UAKE.Budget), A.Within β → (β.ch.steps + β.po.steps + 1 < 2 ^ 768) →
    LegacyExtractedContracts P prm (max 1 β.ch.challenges) →
    ∀ (εpk : ℝ) (δ : ℝ≥0), ExtractedKEMContracts P εpk δ →
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind) := dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')

/-- Verbatim statement type of frozen `uakeInitiator_secure_dh`. -/
abbrev FaultDHType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    SignTotal → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    ∀ (β : AKE.UAKE.Budget), A.Within β →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal

/-- Verbatim statement type of frozen `uakeInitiator_secure_kem`. -/
abbrev FaultKEMType {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxCiphertextAsRef →
    LibcruxCiphertextRoundTrip → LibcruxKyberEncapsTotal →
    SignTotal → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    ∀ (εpk : ℝ), (∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) →
    ∀ (δ : ℝ≥0), LibcruxKyberDeltaCorrect P δ →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    ∀ (β : AKE.UAKE.Budget), A.Within β → (β.ch.steps + β.po.steps + 1 < 2 ^ 768) →
    CoinsDrawsFresh P (max 1 β.ch.challenges) →
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')
      + (rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A)).toReal

/-- Verbatim statement type of frozen `fullExp_noLostMass`. -/
abbrev NoLostMassType {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts) : Prop :=
  X25519SecretContract → X25519AgreementContract →
    LibcruxPublicKeyTryFrom → LibcruxPrivateKeyTryFrom →
    LibcruxCiphertextTryFrom → LibcruxCiphertextAsRef →
    LibcruxKyberEncapsTotal → LibcruxKyberDecapsTotal →
    SignatureContracts → ∀ (H : crypto.HmacSha256), crypto.HkdfSha256Contract H →
    UuidTryParseTotal →
    ∀ (Dom : Rand → Prop), RngTotal P.cryptoRngInst.RngCoreInst Dom →
    RngTotal P.rngInst.rand_core_1RngCoreInst Dom →
    (∀ r ∈ support P.coins, Dom r) →
    (∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) →
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) →
    ∀ (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)),
    A.SendsFittingCodeMessages →
    rustRuntime.prFail (fullExp P prm msg hasOPK kind cc A) = 0

/-- Type-level legacy derivation (DH `_total`): given the restated DH `_total` bound and
`Sha512PartsTotal`, derive the verbatim legacy DH `_total` bound (zero `sorryAx`). -/
theorem c2_derive_old_total_under_sha512_dh {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hNew : NewTotalDHType P prm msg hasOPK kind cc) (hSha : Sha512PartsTotal) :
    OldTotalDHType P prm msg hasOPK kind cc := by
  intro hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL _hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA β hβ hFresh
  exact hNew hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA β hβ hFresh

/-- Type-level legacy derivation (KEM `_total`): given the restated KEM `_total` bound and
`Sha512PartsTotal`, derive the verbatim legacy KEM `_total` bound (zero `sorryAx`). -/
theorem c2_derive_old_total_under_sha512_kem {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hNew : NewTotalKEMType P prm msg hasOPK kind cc) (hSha : Sha512PartsTotal) :
    OldTotalKEMType P prm msg hasOPK kind cc := by
  intro hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL _hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr εpk hpk δ hδ A hA β hβ hβF hFresh
  exact hNew hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hSha H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr εpk hpk δ hδ A hA β hβ hβF hFresh

/-- Type-level legacy derivation (DH `_extracted`): given the restated DH `_extracted` headline
and `Sha512PartsTotal`, derive the verbatim legacy DH `_extracted` headline over frozen 15-field
`LegacyExtractedContracts` (zero `sorryAx`). -/
theorem c2_derive_old_extracted_under_sha512_dh {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hNew : NewExtractedDHType P prm msg hasOPK kind cc) (hSha : Sha512PartsTotal) :
    OldExtractedDHType P prm msg hasOPK kind cc := by
  intro A hA β hβ hC
  exact hNew A hA β hβ (hC.toExtracted hSha)

/-- Type-level legacy derivation (KEM `_extracted`): given the restated KEM `_extracted` headline
and `Sha512PartsTotal`, derive the verbatim legacy KEM `_extracted` headline over frozen 15-field
`LegacyExtractedContracts` (zero `sorryAx`). -/
theorem c2_derive_old_extracted_under_sha512_kem {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hNew : NewExtractedKEMType P prm msg hasOPK kind cc) (hSha : Sha512PartsTotal) :
    OldExtractedKEMType P prm msg hasOPK kind cc := by
  intro A hA β hβ hβF hC εpk δ hKem
  exact hNew A hA β hβ hβF (hC.toExtracted hSha) εpk δ hKem

/-- Unconditional type-level derivation of the legacy DH `_total` statement (taking
`SignatureContracts`, without needing `Sha512PartsTotal`) directly from the untouched fault form
`FaultDHType` and `NoLostMassType` (zero `sorryAx`). -/
theorem c2_legacy_total_of_fault_and_noLostMass_dh {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hFault : FaultDHType P prm msg hasOPK kind cc)
    (hNoFail : NoLostMassType P prm msg hasOPK kind cc) :
    OldTotalDHType P prm msg hasOPK kind cc := by
  intro hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA β hβ hFresh
  have h := hFault hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS.signTotal H hH
    Dom hRng hSigRng hCoins hPQ A β hβ hFresh
  have hf := hNoFail hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hf, ENNReal.toReal_zero, add_zero] at h

/-- Unconditional type-level derivation of the legacy KEM `_total` statement (taking
`SignatureContracts`, without needing `Sha512PartsTotal`) directly from the untouched fault form
`FaultKEMType` and `NoLostMassType` (zero `sorryAx`). -/
theorem c2_legacy_total_of_fault_and_noLostMass_kem {Rand Msg C IdC IdK : Type}
    [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hFault : FaultKEMType P prm msg hasOPK kind cc)
    (hNoFail : NoLostMassType P prm msg hasOPK kind cc) :
    OldTotalKEMType P prm msg hasOPK kind cc := by
  intro hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr εpk hpk δ hδ A hA β hβ hβF hFresh
  have h := hFault hX hXA hPkFrom hCtRef hCtRT hEncL hS.signTotal H hH
    Dom hRng hSigRng hCoins hPQ εpk hpk δ hδ A β hβ hβF hFresh
  have hf := hNoFail hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid
    Dom hRng hSigRng hCoins hPQ hAddr A hA
  intro o A'
  dsimp only [o, A'] at h ⊢
  rwa [hf, ENNReal.toReal_zero, add_zero] at h

/-- Pure bundle assembly of `SignatureContracts` from abstract `SignTotal`, `SignVerify`, and
`VerifyTotal` witnesses (zero `sorryAx`). -/
theorem c2_signatureContracts_of_abstract_xeddsa
    (hST : SignTotal) (hSV : SignVerify) (hVT : VerifyTotal) :
    SignatureContracts :=
  ⟨hST, hSV, hVT⟩

/-! ## Conditional joint satisfiability, unified KEM witness, honest completion, and `< 1 / 2` -/

/-- Conditional joint satisfiability: from the extraction-boundary contracts taken as arguments
(`X25519SecretContract`, `X25519AgreementContract`, the six `Libcrux*` contracts,
`Sha512PartsTotal`, `HkdfSha256Contract H`, `UuidTryParseTotal`), every remaining premise of the
reduced DH headline holds at `toyP` (`idleA`, `Budget.zero`) and `toyP320` (`guardedHonestA`,
`honestBudget`). -/
theorem c2_jointSat_dh (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    (ExtractedContracts toyP prm (max 1 AKE.UAKE.Budget.zero.ch.challenges) ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).Within
        AKE.UAKE.Budget.zero) ∧
    (ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc)
        w₀).SendsFittingCodeMessages ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within
        honestBudget) :=
  jointSat_dh d hasOPK kind hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid

/-- Conditional joint satisfiability (shape-only point-mass `pure fixturePQ` with trivial `εpk = 1`,
`δ = 1`): from the extraction-boundary contracts taken as arguments (`X25519*`, the seven
`Libcrux*` contracts, `Sha512PartsTotal`, `HkdfSha256Contract H`, `UuidTryParseTotal`), every
remaining premise of the reduced KEM headline holds at `toyP` and `toyP320`. Because
`pure fixturePQ` forces `1 ≤ εpk` and `δ = 1` does not give `RHS < 1 / 2`, see
`c2_unified_kem_witness` below for a single-record KEM witness on `compP okAE pqDist` at `idleA`
and `Budget.zero` (`q = 1`) pairing the contract records, honest completion, and conditional
`RHS < 1 / 2` over the real reduction-advantage terms. -/
theorem c2_jointSat_kem (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    (ExtractedContracts toyP prm (max 1 AKE.UAKE.Budget.zero.ch.challenges) ∧
      ExtractedKEMContracts toyP 1 1 ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).Within
        AKE.UAKE.Budget.zero ∧
      AKE.UAKE.Budget.zero.ch.steps + AKE.UAKE.Budget.zero.po.steps + 1 < 2 ^ 768) ∧
    (ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
      ExtractedKEMContracts toyP320 1 1 ∧
      (guardedHonestA
        (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).SendsFittingCodeMessages ∧
      (guardedHonestA
        (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within honestBudget ∧
      honestBudget.ch.steps + honestBudget.po.steps + 1 < 2 ^ 768) :=
  jointSat_kem d hasOPK kind hX hXA hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL
    hSha H hH hUuid

/-- Synthetic shaped Kyber1024 key pair tagged in byte `0` by `i : Fin 16`. Used only to witness
unconditionally that `PQKeyPairShape` and `pkMaxProb ≤ 1 / 16` are simultaneously satisfiable
without a point-mass distribution (not a generated `libcrux-ml-kem` key pair). -/
def toyPQKeyOf (i : Fin 16) : PQKeyPair :=
  ⟨⟨.Kyber1024, ⟨Slice.from (⟨BitVec.ofNat 8 i.val⟩ :: List.replicate 1567 0#u8)
      (by simp only [List.length_cons, List.length_replicate]; scalar_tac), ⟨⟩⟩⟩,
   fixturePQ.secret_key⟩

/-- Uniform distribution over 16 distinct shaped `PQKeyPair` values. -/
noncomputable def toyPQDist16 : ProbComp PQKeyPair :=
  toyPQKeyOf <$> ($[0..15] : ProbComp (Fin 16))

/-- Unconditional shape witness for `toyPQDist16` (`0 sorryAx`). -/
theorem toyPQDist16_shape : ∀ kp ∈ support toyPQDist16, PQKeyPairShape kp := by
  intro kp hkp
  simp only [toyPQDist16, support_map, Set.mem_image] at hkp
  obtain ⟨i, _, rfl⟩ := hkp
  refine ⟨rfl, rfl, ?_, fixturePQ_shape.2.2.2⟩
  simp only [toyPQKeyOf, Slice.length, Slice.from_val, List.length_cons, List.length_replicate]

/-- Unconditional non-degenerate public-key unpredictability witness (`εpk = 1 / 16 ≤ 1 / 8`) for
`toyPQDist16` (`0 sorryAx`): `PQKeyPairShape` and `pkMaxProb ≤ 1 / 16` hold simultaneously on an
explicit distribution, unlike the point mass `pure fixturePQ` which forces `1 ≤ εpk`. -/
theorem toyPQDist16_pkMaxProb :
    ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> toyPQDist16}[y = pk]).toReal ≤ 1 / 16 := by
  intro pk
  let f : Fin 16 → PQPub := fun i => (toyPQKeyOf i).public_key
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hdata : (toyPQKeyOf i).public_key.key_data.data.val =
        (toyPQKeyOf j).public_key.key_data.data.val := by
      simpa [f] using congrArg (fun k => k.key_data.data.val) hij
    simp only [toyPQKeyOf, Slice.from_val, List.cons.injEq] at hdata
    have hval : (⟨BitVec.ofNat 8 i.val⟩ : U8).val = (⟨BitVec.ofNat 8 j.val⟩ : U8).val :=
      congrArg UScalar.val hdata.1
    have hi : i.val < 256 := Nat.lt_trans i.isLt (by decide)
    have hj : j.val < 256 := Nat.lt_trans j.isLt (by decide)
    have hmod : i.val % 256 = j.val % 256 := by
      simpa [UScalar.val, BitVec.toNat_ofNat] using hval
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact Fin.ext hmod
  have heq : ((·.public_key) <$> toyPQDist16) = (f <$> ($[0..15] : ProbComp (Fin 16))) := by
    simp [toyPQDist16, f, Functor.map_map]
  have h16 : ((15 : ℕ) : ℝ≥0∞) + 1 = 16 := by norm_num
  rw [heq, prEvent_map, ProbComp.prEvent_uniformFin, h16]
  have hcard : (Finset.univ.filter fun x : Fin 16 => f x = pk).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hf_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hle : ((Finset.univ.filter fun x : Fin 16 => f x = pk).card : ℝ≥0∞) / 16 ≤
      (1 : ℝ≥0∞) / 16 :=
    ENNReal.div_le_div_right (by exact_mod_cast hcard) 16
  have hne : (1 : ℝ≥0∞) / 16 ≠ ⊤ := by simp
  calc (((Finset.univ.filter fun x : Fin 16 => f x = pk).card : ℝ≥0∞) / 16).toReal
      ≤ ((1 : ℝ≥0∞) / 16).toReal := ENNReal.toReal_mono hne hle
    _ = 1 / 16 := by norm_num

private theorem libcruxKyberDeltaCorrect_of_pqKeygen_eq
    {Rand₁ Msg₁ C₁ IdC₁ IdK₁ Rand₂ Msg₂ C₂ IdC₂ IdK₂ : Type}
    {P₁ : Params Rand₁ Msg₁ C₁ IdC₁ IdK₁} (P₂ : Params Rand₂ Msg₂ C₂ IdC₂ IdK₂)
    {δ : ℝ≥0} (hδ : LibcruxKyberDeltaCorrect P₁ δ) (h : P₁.pqKeygen = P₂.pqKeygen) :
    LibcruxKyberDeltaCorrect P₂ δ := by
  unfold LibcruxKyberDeltaCorrect libcruxKyberOK at hδ ⊢
  rwa [← h]

/-- **Single-record KEM witness (`0 sorryAx`, conditional on extraction-boundary contracts and
explicit `≤ ε` reduction-advantage hypotheses):** on one parameter record
`Pstar := compP okAE pqDist` (`bufParams 160 okAE pqDist`), `A := idleA`,
`A' := dropReplays kind idleA`, and `β := AKE.UAKE.Budget.zero` (`q = max 1 0 = 1`), proves for
every `hasOPK` and `kind : PrekeyKind`:
1. `ExtractedContracts Pstar (toyPrm d) (max 1 β.ch.challenges)`,
   `ExtractedKEMContracts Pstar εpk δ` (with `(δ : ℝ) ≤ 1 / 8`), `A.SendsFittingCodeMessages`,
   `A.Within β`, and `β.ch.steps + β.po.steps + 1 < 2 ^ 768`;
2. Honest completion on `Pstar`: `1 - δ ≤ Pr[completionExp Pstar ... = true]` and
   `0 < Pr[completionExp Pstar ... = true].toReal`, via `codeCompletes`, `codeCompletes_pos`, and
   the proved `0 sorryAx` `MessageCipher.kyberDeltaAfterGenerate_of_libcrux`;
3. Conditional non-triviality of the exact `pqxdh_secure_kem_extracted` right-hand side on `Pstar`
   with all 8 real reduction-advantage expressions preserved (no literal `0` substitutions): given
   `ε ≤ 1 / 32` and each of the 8 reduction advantages `≤ ε`, the exact headline RHS satisfies
   `≤ 3 / 32` for `.oneTime`, `≤ 3 / 8` for `.lastResort`, and `< 1 / 2` in both cases.

**Disclosures:**
* *Single record & budget (`compP okAE`, 160 bytes vs. `honestBudget`, 320 bytes).* All three
  clause groups share `Pstar := compP okAE pqDist` (`160` bytes) with `A := idleA`,
  `β := Budget.zero`, `q = 1`. Clause (2) exercises honest completion (`completionExp`, which
  runs `guardedHonestA` at 160 bytes) separately from the `idleA` advantage bound. `honestBudget`
  cannot be used on `compP` because `honestBudget.ch.challenges = 2` requires 320 bytes under
  `coinsDrawsFresh_buf`, whereas `codeCompletes` is proved only at 160 bytes.
* *Deferred bridge argument (`hSignBridge`).* The parameter
  `hSignBridge : X25519SecretContract → Sha512PartsTotal → SignatureContracts` has the exact type
  of the deferred own-code theorem `signatureContracts_of_contracts` (`Protocols/PQXDH/XEdDSA.lean`)
  and is taken as a hypothesis in fixtures only (never in any security headline).
* *Toy AEAD forgery vacuity (`okAE`).* `okAE` decrypts every ciphertext to `some ()` and accepts
  every forgery, so the all-adversary `INT_CTXT_D` premise of the `ε`-corollaries holds only
  vacuously (`ε = 1`) at `okAE`.
* *Conditional `≤ ε` bounds.* The eight `≤ ε` advantage bounds in clause (3) are explicit
  hypotheses, not evaluated advantages (no lemma in this tree evaluates the code-side UAKE
  reduction advantages, even for `idleA`).
* *Zero-budget `.oneTime` vs. `.lastResort`.* At `Budget.zero`, `mult .oneTime Budget.zero = 0`
  and `collTerm .oneTime Budget.zero εpk = 0` (yielding RHS `≤ 3 / 32`), whereas `.lastResort`
  has `mult = 1` and exercises `δ` plus the five CCA and PRF terms (yielding RHS `≤ 3 / 8`).
  Nonzero `.oneTime` `collTerm` is checked separately in the pure arithmetic control
  `c2_rhs_lt_half_kem`. -/
theorem c2_unified_kem_witness (d : libsignal_core.address.DeviceId)
    (hasOPK : Bool) (kind : PrekeyKind)
    (pqDist : ProbComp PQKeyPair) (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub, (Pr{let y ← (·.public_key) <$> pqDist}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ_le : (δ : ℝ) ≤ 1 / 8)
    (hδ : LibcruxKyberDeltaCorrect (compP okAE pqDist) δ)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (hSignBridge : X25519SecretContract → Sha512PartsTotal → SignatureContracts)
    (ε : ℝ) (hε : ε ≤ 1 / 32) :
    let Pstar := compP okAE pqDist
    let prm := toyPrm d
    let cc := toyCC d
    let A : AKE.UAKE.Adversary (uakeCode Pstar prm () hasOPK kind cc) := idleA
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps Pstar.withCodeKeygen) Pstar.aead prm () hasOPK kind) := dropReplays kind A
    let β := AKE.UAKE.Budget.zero
    let rhs :=
      (sigRed .kem A').advantage.toReal + collTerm kind β εpk
        + (mult kind β : ℝ) *
            ((δ : ℝ)
            + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
            + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
            + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
            + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
            + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
        + AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A')
    -- (1) contracts and adversary/budget bounds on the single record `Pstar`
    (ExtractedContracts Pstar prm (max 1 β.ch.challenges) ∧
      ExtractedKEMContracts Pstar εpk δ ∧
      A.SendsFittingCodeMessages ∧ A.Within β ∧ β.ch.steps + β.po.steps + 1 < 2 ^ 768) ∧
    -- (2) honest completion on the same record `Pstar`
    (1 - (δ : ℝ≥0∞) ≤ rustRuntime.evalDist (completionExp Pstar prm () hasOPK kind cc) {true} ∧
      0 < (rustRuntime.evalDist (completionExp Pstar prm () hasOPK kind cc) {true}).toReal) ∧
    -- (3) exact headline RHS on `Pstar` with all 8 real advantage terms bounded by `ε ≤ 1 / 32`
    ((sigRed .kem A').advantage.toReal ≤ ε →
      genCCAAdvantage keyToSlice (ccaRed₅ A' β) ≤ ε →
      genCCAAdvantage keyToSlice (ccaRed₆ A' β) ≤ ε →
      genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β) ≤ ε →
      genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β) ≤ ε →
      genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β) ≤ ε →
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A') ≤ ε →
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A') ≤ ε →
      rhs ≤ (match kind with | .oneTime => (3 / 32 : ℝ) | .lastResort => 3 / 8) ∧
        rhs < 1 / 2) := by
  intro Pstar prm cc A A' β rhs
  have hExt : ExtractedContracts Pstar prm (max 1 β.ch.challenges) :=
    extractedContracts_buf 160 1 (by decide) okAE pqDist hPQ prm (toyPrm_addrFits d)
      hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hSha H hH hUuid
  have hKem : ExtractedKEMContracts Pstar εpk δ := ⟨hCtRT, hpk, hδ⟩
  have hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768 := by
    have h1 : β.ch.steps + β.po.steps + 1 = 2 ^ 0 := rfl
    have hpow : ∀ k, 0 < k → (2 : ℕ) ^ 0 < (2 : ℕ) ^ k :=
      fun _ hk => Nat.pow_lt_pow_right (Nat.lt_succ_self 1) hk
    rw [h1]
    exact hpow 768 (by decide)
  have hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION := by
    intro h
    have hv := congrArg UScalar.val h
    simp [prm, toyPrm, protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION] at hv
  have hUnif : CoinsDrawsUniform Pstar.withCodeKeygen :=
    coinsDrawsUniform_of_fresh (le_refl 1) (coinsDrawsFresh_buf 1 160 (by decide) okAE pqDist)
  have hδAfter : KyberDeltaCorrectAfterGenerate Pstar.withCodeKeygen (δ : ℝ≥0∞) :=
    MessageCipher.kyberDeltaAfterGenerate_of_libcrux Pstar.withCodeKeygen
      hX hEncL hCtRef hCtRT (fun _ => True) rngTotal_buf (fun _ _ => trivial) hUnif δ
      (libcruxKyberDeltaCorrect_of_pqKeygen_eq Pstar.withCodeKeygen hδ rfl)
  have hLe := codeCompletes pqDist prm hasOPK kind cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL (hSignBridge hX hSha) H hH hUuid (toyPrm_addrFits d) hver hPQ δ hδAfter
  have hPos := codeCompletes_pos pqDist prm hasOPK kind cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL (hSignBridge hX hSha) H hH hUuid (toyPrm_addrFits d) hver hPQ δ hδAfter
    (lt_of_le_of_lt hδ_le (by norm_num))
  refine ⟨⟨hExt, hKem, idleA_fitting, idleA_within, hβF⟩, ⟨hLe, hPos⟩, ?_⟩
  intro h1 h2 h3 h4 h5 h6 h7 h8
  have ho : (β.ch.opens : ℝ) = 0 := by simp [β, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
  have hpo : (β.po.opens : ℝ) = 0 := by simp [β, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
  have hcs : (β.ch.steps : ℝ) = 0 := by simp [β, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
  have hps : (β.po.steps : ℝ) = 0 := by simp [β, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
  dsimp only [rhs]
  rw [hcs, hps]
  cases kind
  · simp only [collTerm, mult]
    rw [ho, hpo]
    simp only [zero_div, add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    constructor <;> linarith
  · simp only [collTerm, mult, Nat.cast_one, one_mul, zero_div, add_zero]
    constructor <;> linarith

/-- Honest completion with strictly positive probability at `compP okAE pqDist` over an abstract
shaped KEM key-generation distribution `pqDist` (`δ = 1 / 8`), directly invoking untouched
`codeCompletes_pos` with explicit `hS` and `hδ` (zero `sorryAx`). -/
theorem c2_honest_completes (d : libsignal_core.address.DeviceId)
    (hasOPK : Bool) (kind : PrekeyKind)
    (pqDist : ProbComp PQKeyPair) (hpq : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (hδ : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen (1 / 8 : ℝ≥0)) :
    0 < (rustRuntime.evalDist
      (completionExp (compP okAE pqDist) (toyPrm d) () hasOPK kind (toyCC d))
      {true}).toReal := by
  have hver : (toyPrm d).version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION := by
    intro h
    have hv := congrArg UScalar.val h
    simp [toyPrm, protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION] at hv
  exact codeCompletes_pos pqDist (toyPrm d) hasOPK kind (toyCC d)
    hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid (toyPrm_addrFits d)
    hver hpq (1 / 8 : ℝ≥0) hδ (by norm_num)

/-- Honest completion over an abstract shaped KEM key-generation distribution `pqDist`,
parameterized by an abstract signature bridge over `Sha512PartsTotal` and discharging
`KyberDeltaCorrectAfterGenerate` directly via proved
`MessageCipher.kyberDeltaAfterGenerate_of_libcrux` from `LibcruxKyberDeltaCorrect` at `δ = 1 / 8`
(zero `sorryAx`). -/
theorem c2_honest_completes_of_abstract_bridges (d : libsignal_core.address.DeviceId)
    (hasOPK : Bool) (kind : PrekeyKind)
    (pqDist : ProbComp PQKeyPair) (hpq : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (hδL : LibcruxKyberDeltaCorrect (compP okAE pqDist) (1 / 8 : ℝ≥0))
    (hSignBridge : X25519SecretContract → Sha512PartsTotal → SignatureContracts) :
    0 < (rustRuntime.evalDist
      (completionExp (compP okAE pqDist) (toyPrm d) () hasOPK kind (toyCC d))
      {true}).toReal := by
  have hUnif : CoinsDrawsUniform (compP okAE pqDist).withCodeKeygen :=
    coinsDrawsUniform_of_fresh (le_refl 1) (coinsDrawsFresh_buf 1 160 (by decide) okAE pqDist)
  have hδAfter : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
    MessageCipher.kyberDeltaAfterGenerate_of_libcrux (compP okAE pqDist).withCodeKeygen
      hX hEncL hCtRef hCtRT (fun _ => True) rngTotal_buf (fun _ _ => trivial) hUnif
      (1 / 8 : ℝ≥0) hδL
  exact c2_honest_completes d hasOPK kind pqDist hpq hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL (hSignBridge hX hSha) H hH hUuid hδAfter

/-- Conditional non-triviality witness for the exact DH-route headline right-hand side on
`Pstar := compP okAE pqDist`, `A := idleA`, `A' := dropReplays kind idleA`, and
`β := AKE.UAKE.Budget.zero` (`0 sorryAx`): keeping all 5 real DH reduction-advantage expressions
(no literal `0` substitutions), if each of the 5 reduction advantages is at most `ε ≤ 1 / 32`,
then the exact DH headline RHS is at most `5 / 32 < 1 / 2`.

As in `c2_unified_kem_witness`, the five `≤ ε` bounds are conditional hypotheses (not evaluated
advantages), and `okAE` accepts every forgery so all-adversary `ε`-corollaries are vacuous at
`okAE`. -/
theorem c2_rhs_lt_half_dh (d : libsignal_core.address.DeviceId)
    (hasOPK : Bool) (kind : PrekeyKind) (pqDist : ProbComp PQKeyPair)
    (ε : ℝ) (hε : ε ≤ 1 / 32) :
    let Pstar := compP okAE pqDist
    let prm := toyPrm d
    let cc := toyCC d
    let A : AKE.UAKE.Adversary (uakeCode Pstar prm () hasOPK kind cc) := idleA
    let A' : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps Pstar.withCodeKeygen) Pstar.aead prm () hasOPK kind) := dropReplays kind A
    let β := AKE.UAKE.Budget.zero
    let rhs :=
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
        + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
        + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
    (sigRed .dh A').advantage.toReal ≤ ε →
    genODHAdvantage codeGood (odhRed₅ A') ≤ ε →
    genODHAdvantage codeGood (odhRed₆ A') ≤ ε →
    AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') ≤ ε →
    AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') ≤ ε →
    rhs ≤ 5 / 32 ∧ rhs < 1 / 2 := by
  intro Pstar prm cc A A' β rhs h1 h2 h3 h4 h5
  have hcs : (β.ch.steps : ℝ) = 0 := by simp [β, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
  dsimp only [rhs]
  rw [hcs, zero_div, add_zero]
  constructor <;> linarith

/-- **Pure arithmetic control** (not an instantiated headline right-hand side at any single
parameter record, because `honestBudget` has `challenges = 2` requiring 320 bytes while honest
completion is proved only at 160 bytes): checks that at `honestBudget` with `εpk = 1 / 8`,
`δ = 1 / 8`, and eight symbolic real advantage parameters each bounded by `ε ≤ 1 / 64`, the
KEM-route right-hand-side arithmetic expression stays strictly below `1 / 2` for every
`kind : PrekeyKind` (exercising the nonzero `.oneTime` collision term `collTerm = 1 / 8` omitted
at `Budget.zero`). -/
theorem c2_rhs_lt_half_kem (kind : PrekeyKind)
    (ε εsig εcca5 εcca6 εprf5 εprf6 εhit εae5 εae6 : ℝ) (hε : ε ≤ 1 / 64)
    (h1 : εsig ≤ ε) (h2 : εcca5 ≤ ε) (h3 : εcca6 ≤ ε) (h4 : εprf5 ≤ ε) (h5 : εprf6 ≤ ε)
    (h6 : εhit ≤ ε) (h7 : εae5 ≤ ε) (h8 : εae6 ≤ ε) :
    εsig + collTerm kind honestBudget (1 / 8)
    + (mult kind honestBudget : ℝ) *
        (((1 / 8 : ℝ≥0) : ℝ) + εcca5 + εcca6 + εprf5 + εprf6 + εhit
        + (honestBudget.ch.steps + honestBudget.po.steps : ℝ) / 2 ^ 768)
    + εae5 + εae6 < 1 / 2 := by
  have hpow : (8 : ℝ) < (2 : ℝ) ^ 768 := by
    have h1' : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h1']
    exact pow_lt_pow_right₀ (by norm_num) (by decide)
  have ht : (1 : ℝ) / (2 : ℝ) ^ 768 < 1 / 8 := by
    rw [one_div_lt_one_div (pow_pos (by norm_num) 768) (by norm_num)]
    exact hpow
  have hnn : (((1 / 8 : ℝ≥0) : ℝ)) = 1 / 8 := by
    norm_num
  cases kind <;>
    simp only [collTerm, mult, honestBudget, AKE.UAKE.PhaseBudget.zero,
      Nat.cast_one, Nat.cast_zero, add_zero, one_mul, one_pow]
  · rw [hnn]
    generalize (1 : ℝ) / (2 : ℝ) ^ 768 = t at ht ⊢
    linarith
  · rw [hnn]
    generalize (1 : ℝ) / (2 : ℝ) ^ 768 = t at ht ⊢
    linarith

/-! ## Clamping audit witness on an unclamped all-zero 32-byte key -/

/-- On the unclamped all-zero 32-byte input `Array.repeat 32#usize 0#u8`, `clamp_integer`
produces a distinct clamped 32-byte array `c` with `2^254 ≤ c.asNat 8 < 2^255`, `8 ∣ c.asNat 8`,
and `clamp_integer c = .ok c`. Because outer `curve::PrivateKey` routes both `public_key` and
`calculate_signature` through `curve25519::PrivateKey::from` (which calls `clamp_integer`),
unclamped inputs are clamped unconditionally. -/
theorem c2_outer_clamps_unclamped :
    ∃ c : Array U8 32#usize,
      _root_.curve25519_dalek.scalar.clamp_integer (Array.repeat 32#usize 0#u8) = .ok c ∧
      _root_.curve25519_dalek.scalar.clamp_integer c = .ok c ∧
      c ≠ Array.repeat 32#usize 0#u8 ∧
      2 ^ 254 ≤ c.asNat 8 ∧ c.asNat 8 < 2 ^ 255 ∧ 8 ∣ c.asNat 8 := by
  obtain ⟨c, hc, hcc⟩ := clampIntegerContract.idem (Array.repeat 32#usize 0#u8)
  have hspec := Curve25519Dalek.scalar.clamp_integer_spec (Array.repeat 32#usize 0#u8)
  change _root_.curve25519_dalek.scalar.clamp_integer (Array.repeat 32#usize 0#u8) ⦃ _ ⦄ at hspec
  rw [hc, WP.spec_ok] at hspec
  have hz : (Array.repeat 32#usize 0#u8).asNat 8 = 0 := by
    rw [Array.asNat_eq_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i < (Array.repeat 32#usize 0#u8).val.length := by
      simpa using hi
    have hget : (Array.repeat 32#usize 0#u8)[i]! = 0#u8 := by
      rw [Array.getElem!_Nat_eq, getElem!_pos (Array.repeat 32#usize 0#u8).val i hi']
      simp only [Array.repeat_val, List.getElem_replicate]
    rw [hget]
    simp
  have hval : c.asNat 8 = 2 ^ 254 := by
    rw [hspec, hz]
    norm_num
  have hne : c ≠ Array.repeat 32#usize 0#u8 := by
    intro heq
    rw [heq, hz] at hval
    norm_num at hval
  refine ⟨c, hc, hcc, hne, ?_, ?_, ?_⟩
  · omega
  · rw [hval]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · rw [hval]
    exact ⟨2 ^ 251, by norm_num⟩

/-! ## Conditional Kyber packaging witness -/

/-- Conditional witness exercising the assumption-free `kemKeyPairGenerate_shape_of_params`
theorem under a concrete return hypothesis for `kem::kyber1024::Parameters::generate` (zero
`sorryAx`). -/
theorem c2_kemKeyPairGenerate_shape {R : Type}
    (rng : rand_1.rng.Rng R) (crng : rand_core_1.CryptoRng R) (r r' : R)
    (pk : kem.KeyMaterial kem.Public) (sk : kem.KeyMaterial kem.Secret)
    (hParam :
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate crng r =
        .ok ((pk, sk), r') ∧
      pk.data.length = 1568 ∧ sk.data.length = 3168) :
    ∃ kp : PQKeyPair,
      kem.KeyPair.generate rng crng .Kyber1024 r = .ok (kp, r') ∧ PQKeyPairShape kp :=
  kemKeyPairGenerate_shape_of_params rng crng r r' pk sk hParam.1 hParam.2.1 hParam.2.2

/-! ## Eight concrete `SessionRecord` promotion fixtures -/

private def mkSessionStruct (ver : U32) (baseKey : alloc.vec.Vec U8)
    (remoteId : alloc.vec.Vec U8 := alloc.vec.Vec.new U8) : proto.storage.SessionStructure where
  session_version := ver
  local_identity_public := alloc.vec.Vec.new U8
  remote_identity_public := remoteId
  root_key := alloc.vec.Vec.new U8
  previous_counter := 0#u32
  sender_chain := none
  receiver_chains := alloc.vec.Vec.new _
  pending_pre_key := none
  pending_kyber_pre_key := none
  remote_registration_id := 0#u32
  local_registration_id := 0#u32
  alice_base_key := baseKey
  pq_ratchet_state := alloc.vec.Vec.new U8

private theorem from_choice_eq (ch : subtle.Choice) (hch : ch.IsValid) :
    Bool.Insts.CoreConvertFromChoice.from ch = .ok (ch != 0#u8) := by
  obtain ⟨r, hr, hreq⟩ := exists_ok_of_spec (Bool.Insts.CoreConvertFromChoice.from_spec ch hch)
  exact hr.trans (congrArg ok hreq)

private theorem ct_eq_self_ok (s : Slice U8) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s s = .ok 1#u8 := by
  rw [Slice.Insts.SubtleConstantTimeEq.ct_eq_u8_slice s s rfl]
  simp only [↓reduceIte]

private theorem from_choice_one :
    Bool.Insts.CoreConvertFromChoice.from 1#u8 = .ok true :=
  (from_choice_eq 1#u8 (Or.inr rfl)).trans rfl

private theorem into_from_choice_one :
    core.convert.IntoFrom.into Bool.Insts.CoreConvertFromChoice 1#u8 = .ok true :=
  from_choice_one

private def mkBaseKeySlice : Slice U8 :=
  Slice.from (5#u8 :: List.replicate 32 7#u8)
    (by simp only [List.length_cons, List.length_replicate]; scalar_tac)

private def mkBaseKeyVec : alloc.vec.Vec U8 :=
  { slice := mkBaseKeySlice }

private def mkOtherKeyVec : alloc.vec.Vec U8 :=
  { slice := Slice.from (5#u8 :: List.replicate 32 9#u8)
      (by simp only [List.length_cons, List.length_replicate]; scalar_tac) }

/-- Fixture 1 (`c2_promote_fresh_false`): promoting on `SessionRecord.new_fresh` returns
`Ok false` with the fresh record unchanged, proved by direct unfolding (zero `sorryAx`). -/
theorem c2_promote_fresh_false (ver : U32) (baseKey : Slice U8) :
    let fresh : state.session.SessionRecord := ⟨none, alloc.vec.Vec.new _⟩
    state.session.SessionRecord.promote_matching_session fresh ver baseKey =
      .ok (.Ok false, fresh) := by
  intro fresh
  unfold state.session.SessionRecord.promote_matching_session
    state.session.SessionRecord.find_previous_session
    state.session.SessionRecord.find_previous_session_loop
  dsimp only [fresh]
  rw [loop]
  unfold state.session.SessionRecord.find_previous_session_loop.body
  have hlt : ¬ (0#usize < alloc.vec.Vec.len (alloc.vec.Vec.new (alloc.vec.Vec U8))) := by
    rw [UScalar.lt_equiv]
    simp [alloc.vec.Vec.len, alloc.vec.Vec.new]
  simp only [hlt, ↓reduceIte, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-- Fixture 2 (`c2_promote_current_true`): when `current_session` matches `(4, baseKey)`,
`promote_matching_session` returns `Ok true` and leaves `sr` unchanged without scanning
`previous_sessions` (zero `sorryAx`). -/
theorem c2_promote_current_true (prev : alloc.vec.Vec (alloc.vec.Vec U8)) :
    let cur : state.session.SessionState := ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩
    let sr : state.session.SessionRecord := ⟨some cur, prev⟩
    state.session.SessionRecord.promote_matching_session sr 4#u32 mkBaseKeySlice =
      .ok (.Ok true, sr) := by
  intro cur sr
  have hsv : state.session.SessionState.session_version cur = .ok (.Ok 4#u32) := rfl
  have hbk : state.session.SessionState.alice_base_key cur = .ok mkBaseKeySlice := rfl
  unfold state.session.SessionRecord.promote_matching_session
  dsimp only [sr]
  simp only [hsv, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, hbk,
    ct_eq_self_ok, into_from_choice_one]

private theorem promote_old_session_eq
    (sr : state.session.SessionRecord) (i : Usize)
    (promoted : state.session.SessionState) (e : alloc.vec.Vec U8)
    (v : alloc.vec.Vec (alloc.vec.Vec U8))
    (hRem : _root_.alloc.vec.Vec.remove alloc.alloc.Global sr.previous_sessions i = .ok (e, v)) :
    state.session.SessionRecord.promote_old_session sr i promoted =
      state.session.SessionRecord.promote_state { sr with previous_sessions := v } promoted := by
  unfold state.session.SessionRecord.promote_old_session
  rw [hRem, bind_ok]
  rfl

private theorem promote_state_eq
    (sr sr1 : state.session.SessionRecord) (b : Bool)
    (new_state : state.session.SessionState)
    (hArch : state.session.SessionRecord.archive_current_state_inner sr = .ok (b, sr1)) :
    state.session.SessionRecord.promote_state sr new_state =
      .ok { sr1 with current_session := some new_state } := by
  unfold state.session.SessionRecord.promote_state
  rw [hArch, bind_ok]
  rfl

private theorem archive_current_state_inner_some
    (cur : state.session.SessionState) (prev : alloc.vec.Vec (alloc.vec.Vec U8)) :
    state.session.SessionRecord.archive_current_state_inner ⟨some cur, prev⟩ =
      Std.bind
        (if alloc.vec.Vec.len prev ≥ consts.ARCHIVED_STATES_MAX_LENGTH then
          Std.bind (alloc.vec.Vec.pop alloc.alloc.Global prev) (fun (_, v1) => ok v1)
        else ok prev)
        (fun v =>
          Std.bind (state.session.SessionState.clear_unacknowledged_pre_key_message cur)
            (fun cur1 =>
              Std.bind (prost.message.Message.encode_to_vec.default
                proto.storage.SessionStructure.Insts.ProstMessageMessage cur1.session)
                (fun encoded =>
                  if alloc.vec.Vec.len v = 0#usize then
                    Std.bind (alloc.vec.Vec.push v encoded)
                      (fun v1 => ok (true, ⟨none, v1⟩))
                  else
                    Std.bind (alloc.vec.Vec.insert v 0#usize encoded)
                      (fun v1 => ok (true, ⟨none, v1⟩))))) := rfl

private theorem promote_matching_from_archive_eq
    (cur promoted : state.session.SessionState) (prev : alloc.vec.Vec (alloc.vec.Vec U8))
    (vcur ver : U32) (baseKey : Slice U8) (idx : Usize) (sr' : state.session.SessionRecord)
    (hsv : state.session.SessionState.session_version cur = .ok (.Ok vcur))
    (hne : ¬ (vcur = ver))
    (hfind : state.session.SessionRecord.find_previous_session ⟨some cur, prev⟩ ver baseKey =
      .ok (.Ok (some (idx, promoted))))
    (hprom : state.session.SessionRecord.promote_old_session ⟨some cur, prev⟩ idx promoted =
      .ok sr') :
    state.session.SessionRecord.promote_matching_session ⟨some cur, prev⟩ ver baseKey =
      .ok (.Ok true, sr') := by
  unfold state.session.SessionRecord.promote_matching_session
  simp only [hsv, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hne, ↓reduceIte, hfind]
  change Std.bind
    (state.session.SessionRecord.promote_old_session ⟨some cur, prev⟩ idx promoted)
    (fun self1 => ok (core.result.Result.Ok true, self1)) = _
  rw [hprom, bind_ok]

private theorem reuse_matching_session_id_none
    (m : protocol.PreKeySignalMessage) (cur : state.session.SessionState)
    (sr sr1 : state.session.SessionRecord) (ver : U32) (bk : Slice U8)
    (hcast : UScalar.cast .U32 m.message_version = ver)
    (hser : libsignal_core.curve.PublicKey.serialize m.base_key = .ok bk)
    (hprom : state.session.SessionRecord.promote_matching_session sr ver bk = .ok (.Ok true, sr1))
    (hcur : sr1.current_session = some cur)
    (hrem : state.session.SessionState.remote_identity_key cur = .ok (.Ok none)) :
    session_core.reuse_matching_session m sr =
      .ok (.Err (.InvalidMessage .PreKey
        "remote identity key not consistent with previously-established session"), sr1) := by
  let fnInst :=
    session_core.reuse_matching_session.closure.Insts.CoreOpsFunctionFnOnceTupleIdentityKeyBool
  let errStr :=
    "remote identity key not consistent with previously-established session"
  have hown : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr errStr) = .ok errStr :=
    Str.Insts.AllocBorrowToOwnedString.to_owned_toStr _ _
  unfold session_core.reuse_matching_session
  simp only [protocol.PreKeySignalMessage.impl.message_version,
    protocol.PreKeySignalMessage.impl.base_key, lift, hcast, hser, hprom, bind_ok]
  change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (E := state.session.InvalidSessionError) (core.result.Result.Ok true))
    (fun cf => match cf with
      | .Continue val =>
        if val then
          Std.bind (state.session.SessionRecord.session_state sr1) (fun o =>
            Std.bind (core.option.Option.expect o (toStr "just promoted a session")) (fun ss =>
              Std.bind (state.session.SessionState.remote_identity_key ss) (fun r1 =>
                Std.bind (core.result.Result.Insts.CoreOpsTry.branch r1) (fun cf1 =>
                  match cf1 with
                  | .Continue val1 =>
                    Std.bind (core.option.Option.is_some_and fnInst val1 m) (fun b =>
                      if b then ok (core.result.Result.Ok true, sr1)
                      else Std.bind (Str.Insts.AllocBorrowToOwnedString.to_owned (toStr errStr))
                        (fun s1 => ok (core.result.Result.Err
                          (error.SignalProtocolError.InvalidMessage
                            protocol.CiphertextMessageType.PreKey s1), sr1)))
                  | .Break residual =>
                    Std.bind
                      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Bool error.SignalProtocolError.Insts.CoreConvertFromInvalidSessionError
                        residual)
                      (fun r2 => ok (r2, sr1))))))
        else ok (core.result.Result.Ok false, sr1)
      | .Break residual =>
        Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool error.SignalProtocolError.Insts.CoreConvertFromInvalidSessionError residual)
          (fun r2 => ok (r2, sr1))) = _
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, bind_ok,
    state.session.SessionRecord.session_state, hcur, core.option.Option.as_ref,
    core.option.Option.expect, ofOption, hrem, core.option.Option.is_some_and,
    Bool.false_eq_true, hown]
  rfl

/-- Fixture 3 (`c2_promote_archive_match`): when `current_session` has a non-matching version and
index `0` of `previous_sessions` decodes to a matching session, `promote_matching_session` promotes
that archived session to `current_session` and archives the old current session (zero `sorryAx`). -/
theorem c2_promote_archive_match
    (archivedBytes encOld : alloc.vec.Vec U8)
    (hDec : _root_.prost.message.Message.decode.external
      (Self := proto.storage.SessionStructure) archivedBytes.slice =
      .ok (.Ok (mkSessionStruct 4#u32 mkBaseKeyVec)))
    (hRem : _root_.alloc.vec.Vec.remove alloc.alloc.Global
      ({ slice := Slice.from [archivedBytes] (by scalar_tac) } :
        alloc.vec.Vec (alloc.vec.Vec U8)) 0#usize =
      .ok (archivedBytes, alloc.vec.Vec.new _))
    (hEnc : _root_.prost.message.Message.encode_to_vec.external
      (mkSessionStruct 3#u32 mkOtherKeyVec) = .ok encOld) :
    let cur : state.session.SessionState := ⟨mkSessionStruct 3#u32 mkOtherKeyVec⟩
    let prev : alloc.vec.Vec (alloc.vec.Vec U8) :=
      { slice := Slice.from [archivedBytes] (by scalar_tac) }
    let sr : state.session.SessionRecord := ⟨some cur, prev⟩
    ∃ sr' : state.session.SessionRecord,
      state.session.SessionRecord.promote_matching_session sr 4#u32 mkBaseKeySlice =
        .ok (.Ok true, sr') ∧
      sr'.current_session = some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ ∧
      sr'.previous_sessions.length = 1 := by
  intro cur prev sr
  have hpush : ∃ v', alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec U8)) encOld = .ok v' ∧
      v'.length = 1 := by
    obtain ⟨v', hv', hval⟩ := exists_ok_of_spec
      (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (alloc.vec.Vec U8)) encOld (by
        have hnil : (alloc.vec.Vec.new (alloc.vec.Vec U8)).val = [] := rfl
        rw [hnil, List.length_nil]
        scalar_tac))
    exact ⟨v', hv', by simp [alloc.vec.Vec.length, hval, alloc.vec.Vec.new]⟩
  obtain ⟨v', hv', hvlen⟩ := hpush
  refine ⟨⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, v'⟩, ?_, rfl, hvlen⟩
  have hsv4 : state.session.SessionState.session_version
      ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ = .ok (.Ok 4#u32) := rfl
  have hbk4 : state.session.SessionState.alice_base_key
      ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ = .ok mkBaseKeySlice := rfl
  have hsv3 : state.session.SessionState.session_version cur = .ok (.Ok 3#u32) := rfl
  have hfind : state.session.SessionRecord.find_previous_session ⟨some cur, prev⟩ 4#u32
      mkBaseKeySlice = .ok (.Ok (some (0#usize, ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩))) := by
    unfold state.session.SessionRecord.find_previous_session
      state.session.SessionRecord.find_previous_session_loop
    rw [loop]
    unfold state.session.SessionRecord.find_previous_session_loop.body
    have hprevLen : prev.val = [archivedBytes] := by
      simp [prev, alloc.vec.Vec.val, Slice.from_val]
    have hlt : 0#usize < alloc.vec.Vec.len prev := by
      rw [UScalar.lt_equiv]
      simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
      change 0 < prev.val.length
      simp [hprevLen]
    have hidx0 : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8))
        prev 0#usize = .ok archivedBytes := by
      obtain ⟨x, hx, hxe⟩ := exists_ok_of_spec
        (alloc.vec.Vec.index_usize_spec prev 0#usize (by
          change 0 < prev.val.length
          simp [hprevLen]))
      have hx' : x = archivedBytes := by simpa [hprevLen] using hxe
      subst hx'
      exact hx
    have hfull : alloc.vec.Vec.index
        (core.slice.index.SliceIndexRangeFullSlice U8) archivedBytes () =
        .ok archivedBytes.slice := rfl
    simp only [hlt, ↓reduceIte, hidx0, hfull, bind_ok,
      prost.message.Message.decode.default, hDec,
      core.convert.IntoFrom.into,
      state.session.SessionState.Insts.CoreConvertFromSessionStructure.from,
      state.session.SessionState.from_session_structure,
      hsv4, core.result.Result.Insts.CoreOpsTry.branch, hbk4,
      ct_eq_self_ok, from_choice_one]
  have harch : state.session.SessionRecord.archive_current_state_inner
      ⟨some cur, alloc.vec.Vec.new _⟩ = .ok (true, ⟨none, v'⟩) := by
    have hge : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (alloc.vec.Vec U8)) ≥
        consts.ARCHIVED_STATES_MAX_LENGTH) := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp [alloc.vec.Vec.len, alloc.vec.Vec.new, consts.ARCHIVED_STATES_MAX_LENGTH]
    have hzero : alloc.vec.Vec.len (alloc.vec.Vec.new (alloc.vec.Vec U8)) = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.len, alloc.vec.Vec.new]
    rw [archive_current_state_inner_some]
    dsimp only [cur, mkSessionStruct] at hEnc ⊢
    simp only [hge, ↓reduceIte, bind_ok]
    simp only [state.session.SessionState.clear_unacknowledged_pre_key_message,
      prost.message.Message.encode_to_vec.default, hEnc, bind_ok, hzero, ↓reduceIte, hv']
  have hprom : state.session.SessionRecord.promote_old_session ⟨some cur, prev⟩ 0#usize
      ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ =
      .ok ⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, v'⟩ := by
    rw [promote_old_session_eq ⟨some cur, prev⟩ 0#usize _ archivedBytes _ hRem]
    exact promote_state_eq ⟨some cur, alloc.vec.Vec.new _⟩ ⟨none, v'⟩ true _ harch
  have hne : ¬ ((3#u32 : U32) = 4#u32) := by
    intro h
    have hv := congrArg UScalar.val h
    simp at hv
  exact promote_matching_from_archive_eq cur ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ prev 3#u32 4#u32
    mkBaseKeySlice 0#usize _ hsv3 hne hfind hprom

/-- Fixture 4 (`c2_promote_archive_evict_cap40`): when `previous_sessions` has 41 entries so
removing index `0` leaves `40 ≥ ARCHIVED_STATES_MAX_LENGTH`, `promote_old_session` invokes
`Vec::pop` once, encodes the displaced current session, inserts it at index `0`, and finishes with
archive length `40`. Proved directly by unfolding (zero `sorryAx`). -/
theorem c2_promote_archive_evict_cap40
    (cur promoted : state.session.SessionState)
    (e0 popped encCur : alloc.vec.Vec U8)
    (prev41 prev40 prev39 : alloc.vec.Vec (alloc.vec.Vec U8))
    (h40 : prev40.length = 40) (h39 : prev39.length = 39)
    (hRem : _root_.alloc.vec.Vec.remove alloc.alloc.Global prev41 0#usize = .ok (e0, prev40))
    (hPop : _root_.alloc.vec.Vec.pop alloc.alloc.Global prev40 = .ok (some popped, prev39))
    (hEnc : _root_.prost.message.Message.encode_to_vec.external
      { cur.session with pending_pre_key := none, pending_kyber_pre_key := none } = .ok encCur) :
    let sr : state.session.SessionRecord := ⟨some cur, prev41⟩
    ∃ sr' : state.session.SessionRecord,
      state.session.SessionRecord.promote_old_session sr 0#usize promoted = .ok sr' ∧
      sr'.current_session = some promoted ∧
      sr'.previous_sessions.length = 40 := by
  intro sr
  have hge : alloc.vec.Vec.len prev40 ≥ consts.ARCHIVED_STATES_MAX_LENGTH := by
    rw [ge_iff_le, UScalar.le_equiv]
    simp only [alloc.vec.Vec.len, consts.ARCHIVED_STATES_MAX_LENGTH, Usize.ofNatCore_val_eq]
    change 40 ≤ prev40.length
    omega
  have hnz : alloc.vec.Vec.len prev39 ≠ 0#usize := by
    intro h
    have hv := congrArg UScalar.val h
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at hv
    change prev39.length = 0 at hv
    omega
  obtain ⟨v1, hv1, hv1val⟩ := exists_ok_of_spec
    (alloc.vec.Vec.insert_spec prev39 0#usize encCur
      (by change 0 < prev39.length; omega)
      (by rw [h39]; scalar_tac))
  refine ⟨⟨some promoted, v1⟩, ?_, rfl, ?_⟩
  · have hpopStep :
        Std.bind (alloc.vec.Vec.pop alloc.alloc.Global prev40) (fun (_, v1) => ok v1) =
          ok prev39 := by
      rw [hPop, bind_ok]
    have harch : state.session.SessionRecord.archive_current_state_inner ⟨some cur, prev40⟩ =
        .ok (true, ⟨none, v1⟩) := by
      rw [archive_current_state_inner_some]
      dsimp only at hEnc
      simp only [hge, ↓reduceIte, hpopStep, bind_ok,
        state.session.SessionState.clear_unacknowledged_pre_key_message,
        prost.message.Message.encode_to_vec.default, hEnc, hnz, hv1]
    rw [promote_old_session_eq sr 0#usize promoted e0 prev40 hRem]
    exact promote_state_eq ⟨some cur, prev40⟩ ⟨none, v1⟩ true promoted harch
  · change v1.val.length = 40
    rw [hv1val]
    have hlen39 : prev39.val.length = 39 := h39
    simp [List.insertIdx, hlen39]

/-- Fixture 5 (`c2_promote_decode_err`): when `current_session = none` and the archived entry fails
protobuf decoding, `promote_matching_session` returns `Err "failed to decode previous session
protobuf"` and preserves `sr` unchanged (zero `sorryAx`). -/
theorem c2_promote_decode_err (badBytes : alloc.vec.Vec U8) (de : prost.error.DecodeError)
    (hDec : _root_.prost.message.Message.decode.external
      (Self := proto.storage.SessionStructure) badBytes.slice = .ok (.Err de)) :
    let prev : alloc.vec.Vec (alloc.vec.Vec U8) :=
      { slice := Slice.from [badBytes] (by scalar_tac) }
    let sr : state.session.SessionRecord := ⟨none, prev⟩
    state.session.SessionRecord.promote_matching_session sr 4#u32 mkBaseKeySlice =
      .ok (.Err (toStr "failed to decode previous session protobuf"), sr) := by
  intro prev sr
  have hprevLen : prev.val = [badBytes] := by
    simp [prev, alloc.vec.Vec.val, Slice.from_val]
  have hlt : 0#usize < alloc.vec.Vec.len prev := by
    rw [UScalar.lt_equiv]
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
    change 0 < prev.val.length
    simp [hprevLen]
  have hidx0 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8))
      prev 0#usize = .ok badBytes := by
    obtain ⟨x, hx, hxe⟩ := exists_ok_of_spec
      (alloc.vec.Vec.index_usize_spec prev 0#usize (by
        change 0 < prev.val.length
        simp [hprevLen]))
    have hx' : x = badBytes := by simpa [hprevLen] using hxe
    subst hx'
    exact hx
  have hfull : alloc.vec.Vec.index
      (core.slice.index.SliceIndexRangeFullSlice U8) badBytes () = .ok badBytes.slice := rfl
  unfold state.session.SessionRecord.promote_matching_session
    state.session.SessionRecord.find_previous_session
    state.session.SessionRecord.find_previous_session_loop
  dsimp only [sr]
  rw [loop]
  unfold state.session.SessionRecord.find_previous_session_loop.body
  simp only [hlt, ↓reduceIte, hidx0, hfull, bind_ok, bind_tc_ok,
    prost.message.Message.decode.default, hDec,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Fixture 6 (`c2_reuse_identity_mismatch`): when a matching session is promoted (here matching
`current_session` with empty `remote_identity_public`, so `remote_identity_key` returns `Ok none`),
`session_core.reuse_matching_session` rejects with `InvalidMessage PreKey` and returns the promoted
record (zero `sorryAx`). -/
theorem c2_reuse_identity_mismatch (sm : protocol.SignalMessage) :
    let basePub : libsignal_core.curve.PublicKey := ⟨.DjbPublicKey (Array.repeat 32#usize 7#u8)⟩
    let idKey : identity_key.IdentityKey := ⟨⟨.DjbPublicKey (Array.repeat 32#usize 1#u8)⟩⟩
    let m : protocol.PreKeySignalMessage :=
      { message_version := 4#u8
        registration_id := 1#u32
        pre_key_id := none
        signed_pre_key_id := 1#u32
        kyber_payload := none
        base_key := basePub
        identity_key := idKey
        message := sm
        serialized := Slice.from [] (by scalar_tac) }
    let cur : state.session.SessionState := ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩
    let sr : state.session.SessionRecord := ⟨some cur, alloc.vec.Vec.new _⟩
    session_core.reuse_matching_session m sr =
      .ok (.Err (.InvalidMessage .PreKey
        "remote identity key not consistent with previously-established session"), sr) := by
  intro basePub idKey m cur sr
  have hser : libsignal_core.curve.PublicKey.serialize basePub = .ok mkBaseKeySlice := by
    obtain ⟨s, hs, hval⟩ :=
      exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec basePub)
    have hval' : s.val = mkBaseKeySlice.val := by
      have h := hval (Array.repeat 32#usize 7#u8) rfl
      simpa [mkBaseKeySlice, Array.repeat, Slice.from_val] using h
    rw [hs, Slice.ext s mkBaseKeySlice hval']
  have hcast : UScalar.cast .U32 4#u8 = 4#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have hprom : state.session.SessionRecord.promote_matching_session sr 4#u32 mkBaseKeySlice =
      .ok (.Ok true, sr) :=
    c2_promote_current_true (alloc.vec.Vec.new _)
  have hrem : state.session.SessionState.remote_identity_key cur = .ok (.Ok none) := by
    unfold state.session.SessionState.remote_identity_key
    simp [cur, mkSessionStruct, alloc.vec.Vec.len, alloc.vec.Vec.new]
  exact reuse_matching_session_id_none m cur sr sr 4#u32 mkBaseKeySlice
    hcast hser hprom rfl hrem

/-- Fixture 7 (`c2_promote_legacy_v3`): both legacy version `3#u32` and stored version `0#u32`
(which `session_version` normalizes to `2#u32`) match directly in `promote_matching_session`
(zero `sorryAx`). -/
theorem c2_promote_legacy_v3 :
    let cur3 : state.session.SessionState := ⟨mkSessionStruct 3#u32 mkBaseKeyVec⟩
    let sr3 : state.session.SessionRecord := ⟨some cur3, alloc.vec.Vec.new _⟩
    let cur0 : state.session.SessionState := ⟨mkSessionStruct 0#u32 mkBaseKeyVec⟩
    let sr0 : state.session.SessionRecord := ⟨some cur0, alloc.vec.Vec.new _⟩
    state.session.SessionRecord.promote_matching_session sr3 3#u32 mkBaseKeySlice =
      .ok (.Ok true, sr3) ∧
    state.session.SessionRecord.promote_matching_session sr0 2#u32 mkBaseKeySlice =
      .ok (.Ok true, sr0) := by
  intro cur3 sr3 cur0 sr0
  have hsv3 : state.session.SessionState.session_version cur3 = .ok (.Ok 3#u32) := rfl
  have hbk3 : state.session.SessionState.alice_base_key cur3 = .ok mkBaseKeySlice := rfl
  have hsv0 : state.session.SessionState.session_version cur0 = .ok (.Ok 2#u32) := rfl
  have hbk0 : state.session.SessionState.alice_base_key cur0 = .ok mkBaseKeySlice := rfl
  constructor
  · unfold state.session.SessionRecord.promote_matching_session
    dsimp only [sr3]
    simp only [hsv3, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, hbk3,
      ct_eq_self_ok, into_from_choice_one]
  · unfold state.session.SessionRecord.promote_matching_session
    dsimp only [sr0]
    simp only [hsv0, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, hbk0,
      ct_eq_self_ok, into_from_choice_one]

/-- Fixture 8 (`c2_promote_archive_interior_match`): interior archive match at index `1` of a
3-entry archive `[b0, b1, b2]` with distinct surviving neighbors `b0` and `b2`, proved directly by
unfolding (zero `sorryAx`). Covers both cases of `PromotedArchive`:
1. `current_session = none`: `promote_matching_session` promotes `b1` and keeps exact surviving
   archive `[b0, b2]` in order (`PromotedArchive srNone 1 srNone'`).
2. `current_session = some cur` with both `pending_pre_key` and `pending_kyber_pre_key` populated:
   `promote_matching_session` promotes `b1`, clears both pending fields before calling
   `encode_to_vec` (`clearedSession cur`), and produces exact surviving archive `[encCur, b0, b2]`
   in order (`PromotedArchive srSome 1 srSome'`). -/
theorem c2_promote_archive_interior_match
    (b0 b1 b2 encCur : alloc.vec.Vec U8)
    (ppk : proto.storage.session_structure.PendingPreKey)
    (pkpk : proto.storage.session_structure.PendingKyberPreKey)
    (hDec0 : _root_.prost.message.Message.decode.external
      (Self := proto.storage.SessionStructure) b0.slice =
      .ok (.Ok (mkSessionStruct 3#u32 mkOtherKeyVec)))
    (hDec1 : _root_.prost.message.Message.decode.external
      (Self := proto.storage.SessionStructure) b1.slice =
      .ok (.Ok (mkSessionStruct 4#u32 mkBaseKeyVec)))
    (hRem : _root_.alloc.vec.Vec.remove alloc.alloc.Global
      ({ slice := Slice.from [b0, b1, b2] (by scalar_tac) } :
        alloc.vec.Vec (alloc.vec.Vec U8)) 1#usize =
      .ok (b1, { slice := Slice.from [b0, b2] (by scalar_tac) }))
    (hEnc : _root_.prost.message.Message.encode_to_vec.external
      (mkSessionStruct 3#u32 mkOtherKeyVec) = .ok encCur) :
    let cur : state.session.SessionState :=
      ⟨{ mkSessionStruct 3#u32 mkOtherKeyVec with
          pending_pre_key := some ppk
          pending_kyber_pre_key := some pkpk }⟩
    let prev : alloc.vec.Vec (alloc.vec.Vec U8) :=
      { slice := Slice.from [b0, b1, b2] (by scalar_tac) }
    let srNone : state.session.SessionRecord := ⟨none, prev⟩
    let srSome : state.session.SessionRecord := ⟨some cur, prev⟩
    (∃ srNone' : state.session.SessionRecord,
      state.session.SessionRecord.promote_matching_session srNone 4#u32 mkBaseKeySlice =
        .ok (.Ok true, srNone') ∧
      srNone'.current_session = some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ ∧
      srNone'.previous_sessions.val = [b0, b2] ∧
      state.session.SessionRecord.PromotedArchive srNone 1 srNone') ∧
    (∃ srSome' : state.session.SessionRecord,
      state.session.SessionRecord.promote_matching_session srSome 4#u32 mkBaseKeySlice =
        .ok (.Ok true, srSome') ∧
      srSome'.current_session = some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ ∧
      srSome'.previous_sessions.val = [encCur, b0, b2] ∧
      state.session.SessionRecord.PromotedArchive srSome 1 srSome') := by
  intro cur prev srNone srSome
  have hprevVal : prev.val = [b0, b1, b2] := by
    simp [prev, alloc.vec.Vec.val, Slice.from_val]
  let remVec : alloc.vec.Vec (alloc.vec.Vec U8) :=
    { slice := Slice.from [b0, b2] (by scalar_tac) }
  have hremVal : remVec.val = [b0, b2] := by
    simp [remVec, alloc.vec.Vec.val, Slice.from_val]
  have hlt0 : 0#usize < alloc.vec.Vec.len prev := by
    rw [UScalar.lt_equiv]
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
    change 0 < prev.val.length
    simp [hprevVal]
  have hlt1 : 1#usize < alloc.vec.Vec.len prev := by
    rw [UScalar.lt_equiv]
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq]
    change 1 < prev.val.length
    simp [hprevVal]
  have hidx0 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8))
      prev 0#usize = .ok b0 := by
    obtain ⟨x, hx, hxe⟩ := exists_ok_of_spec
      (alloc.vec.Vec.index_usize_spec prev 0#usize (by
        change 0 < prev.val.length
        simp [hprevVal]))
    have hx' : x = b0 := by simpa [hprevVal] using hxe
    subst hx'
    exact hx
  have hidx1 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8))
      prev 1#usize = .ok b1 := by
    obtain ⟨x, hx, hxe⟩ := exists_ok_of_spec
      (alloc.vec.Vec.index_usize_spec prev 1#usize (by
        change 1 < prev.val.length
        simp [hprevVal]))
    have hx' : x = b1 := by simpa [hprevVal] using hxe
    subst hx'
    exact hx
  have hadd01 : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec
      (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have hz1 : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    subst hz1
    exact hz
  have hfull0 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexRangeFullSlice U8) b0 () = .ok b0.slice := rfl
  have hfull1 : alloc.vec.Vec.index
      (core.slice.index.SliceIndexRangeFullSlice U8) b1 () = .ok b1.slice := rfl
  have hsv3 : state.session.SessionState.session_version
      ⟨mkSessionStruct 3#u32 mkOtherKeyVec⟩ = .ok (.Ok 3#u32) := rfl
  have hsv4 : state.session.SessionState.session_version
      ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ = .ok (.Ok 4#u32) := rfl
  have hbk4 : state.session.SessionState.alice_base_key
      ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ = .ok mkBaseKeySlice := rfl
  have hne34 : ¬ ((3#u32 : U32) = 4#u32) := by
    intro h
    have hv := congrArg UScalar.val h
    simp at hv
  have hfind : ∀ cs : Option state.session.SessionState,
      state.session.SessionRecord.find_previous_session ⟨cs, prev⟩ 4#u32 mkBaseKeySlice =
        .ok (.Ok (some (1#usize, ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩))) := by
    intro cs
    unfold state.session.SessionRecord.find_previous_session
      state.session.SessionRecord.find_previous_session_loop
    rw [loop]
    unfold state.session.SessionRecord.find_previous_session_loop.body
    simp only [hlt0, ↓reduceIte, hidx0, hfull0, bind_ok,
      prost.message.Message.decode.default, hDec0,
      core.convert.IntoFrom.into,
      state.session.SessionState.Insts.CoreConvertFromSessionStructure.from,
      state.session.SessionState.from_session_structure,
      hsv3, core.result.Result.Insts.CoreOpsTry.branch, hne34, hadd01]
    rw [loop]
    simp only [hlt1, ↓reduceIte, hidx1, hfull1, bind_ok, hDec1, hsv4, hbk4,
      ct_eq_self_ok, from_choice_one]
  constructor
  · refine ⟨⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, remVec⟩, ?_, rfl, hremVal, ?_⟩
    · have hpromNone : state.session.SessionRecord.promote_old_session srNone 1#usize
          ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ =
          .ok ⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, remVec⟩ := by
        rw [promote_old_session_eq srNone 1#usize _ b1 remVec hRem]
        exact promote_state_eq ⟨none, remVec⟩ ⟨none, remVec⟩ false _ rfl
      unfold state.session.SessionRecord.promote_matching_session
      dsimp only [srNone]
      simp only [hfind none, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      change Std.bind (state.session.SessionRecord.promote_old_session srNone 1#usize
          ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩)
        (fun self1 => ok (core.result.Result.Ok true, self1)) = _
      rw [hpromNone, bind_ok]
    · simp [state.session.SessionRecord.PromotedArchive, srNone, hprevVal, hremVal]
  · obtain ⟨insVec, hins, hinsVal⟩ := exists_ok_of_spec
      (alloc.vec.Vec.insert_spec remVec 0#usize encCur
        (by change 0 < remVec.val.length; simp [hremVal])
        (by change remVec.val.length + 1 ≤ Usize.max; rw [hremVal]; scalar_tac))
    have hinsList : insVec.val = [encCur, b0, b2] := by
      simpa [hremVal, List.insertIdx] using hinsVal
    have hge : ¬ (alloc.vec.Vec.len remVec ≥ consts.ARCHIVED_STATES_MAX_LENGTH) := by
      rw [ge_iff_le, UScalar.le_equiv]
      simp only [alloc.vec.Vec.len, consts.ARCHIVED_STATES_MAX_LENGTH, Usize.ofNatCore_val_eq]
      change ¬ (40 ≤ remVec.val.length)
      simp [hremVal]
    have hnz : alloc.vec.Vec.len remVec ≠ 0#usize := by
      intro h
      have hv := congrArg UScalar.val h
      simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at hv
      change remVec.val.length = 0 at hv
      simp [hremVal] at hv
    have hclear : state.session.SessionRecord.clearedSession cur =
        mkSessionStruct 3#u32 mkOtherKeyVec := rfl
    have harch : state.session.SessionRecord.archive_current_state_inner ⟨some cur, remVec⟩ =
        .ok (true, ⟨none, insVec⟩) := by
      rw [archive_current_state_inner_some]
      simp only [hge, ↓reduceIte, bind_ok,
        state.session.SessionState.clear_unacknowledged_pre_key_message,
        prost.message.Message.encode_to_vec.default]
      have hEncCur : _root_.prost.message.Message.encode_to_vec.external
          { cur.session with pending_pre_key := none, pending_kyber_pre_key := none } =
          .ok encCur := hEnc
      rw [hEncCur, bind_ok]
      simp only [hnz, ↓reduceIte, hins, bind_ok]
    have hpromSome : state.session.SessionRecord.promote_old_session srSome 1#usize
        ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ =
        .ok ⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, insVec⟩ := by
      rw [promote_old_session_eq srSome 1#usize _ b1 remVec hRem]
      exact promote_state_eq ⟨some cur, remVec⟩ ⟨none, insVec⟩ true _ harch
    have hsvCur : state.session.SessionState.session_version cur = .ok (.Ok 3#u32) := rfl
    refine ⟨⟨some ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩, insVec⟩, ?_, rfl, hinsList, ?_⟩
    · exact promote_matching_from_archive_eq cur ⟨mkSessionStruct 4#u32 mkBaseKeyVec⟩ prev
        3#u32 4#u32 mkBaseKeySlice 1#usize _ hsvCur hne34 (hfind (some cur)) hpromSome
    · simp only [state.session.SessionRecord.PromotedArchive, srSome, hprevVal, List.eraseIdx,
        List.length_cons, List.length_nil]
      refine ⟨encCur, ?_, ?_⟩
      · simpa [hclear] using hEnc
      · simp [hinsList]

end

end Protocols.PQXDH.C2Fixtures

/-! ## Per-fixture axiom guards (zero `sorryAx` across every C2 fixture) -/

/--
info: 'Protocols.PQXDH.C2Fixtures.LegacyExtractedContracts.toExtracted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.LegacyExtractedContracts.toExtracted

/--
info: 'Protocols.PQXDH.C2Fixtures.ExtractedContracts.toLegacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.ExtractedContracts.toLegacy

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_legacyExtractedContracts_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_legacyExtractedContracts_inhabited

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_derive_old_total_under_sha512_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_derive_old_total_under_sha512_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_derive_old_total_under_sha512_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_derive_old_total_under_sha512_kem

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_derive_old_extracted_under_sha512_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_derive_old_extracted_under_sha512_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_derive_old_extracted_under_sha512_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_derive_old_extracted_under_sha512_kem

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_legacy_total_of_fault_and_noLostMass_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_legacy_total_of_fault_and_noLostMass_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_legacy_total_of_fault_and_noLostMass_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_legacy_total_of_fault_and_noLostMass_kem

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_signatureContracts_of_abstract_xeddsa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve.curve25519.sha512_parts,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_signatureContracts_of_abstract_xeddsa

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_jointSat_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_jointSat_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_jointSat_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_jointSat_kem

/--
info: 'Protocols.PQXDH.C2Fixtures.toyPQDist16_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.toyPQDist16_shape

/--
info: 'Protocols.PQXDH.C2Fixtures.toyPQDist16_pkMaxProb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.toyPQDist16_pkMaxProb

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_unified_kem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_unified_kem_witness

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_honest_completes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_honest_completes

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_honest_completes_of_abstract_bridges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_honest_completes_of_abstract_bridges

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_dh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.curve25519.sha512_parts,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_dh

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_kem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_rhs_lt_half_kem

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_outer_clamps_unclamped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_outer_clamps_unclamped

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_kemKeyPairGenerate_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.generate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_kemKeyPairGenerate_shape

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_fresh_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_fresh_false

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_current_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_current_true

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_archive_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_archive_match

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_archive_evict_cap40' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_archive_evict_cap40

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_decode_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_decode_err

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_reuse_identity_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_reuse_identity_mismatch

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_legacy_v3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_legacy_v3

/--
info: 'Protocols.PQXDH.C2Fixtures.c2_promote_archive_interior_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 RustAx.subtle,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.C2Fixtures.c2_promote_archive_interior_match

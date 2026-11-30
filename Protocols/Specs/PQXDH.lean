/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.CallerRefinement
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Kdf
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.Security
import Protocols.PQXDH.SessionSetup
import Protocols.PQXDH.X25519
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.DistAdvantage

/-!
# Spec summary: the Full realization of PQXDH

This file freezes the headline statements of the Full realization. Each theorem is restated with
`recall`, which checks that the restatement is definitionally equal to the declared statement.
Each theorem and central definition also has a `#guard_msgs` check on the constants it depends
on. The build fails if a statement or its trust changes. A reader can check the statements here,
together with the definitions they mention, without reading the proofs.

The dependencies of a statement are the opaque leaves of the extracted code that its definitions
mention (for example `curve.PrivateKey.calculate_agreement`), and the stub marker when the proof, or
a proof it uses, is a stub. In this file the security statements and `fullExp_noLostMass` carry
the marker, and their corollaries inherit it. `Protocols/LEDGER.md` lists these security
placeholders apart from the admitted hops of the abstract model. The deferred theorems on the
callers' steps and the session set-up carry the marker too. `pqxdh_correct_extracted` inherits it
from its two component theorems.

The fault fixtures are in `ProtocolsTest/PQXDH/FaultFixtures.lean` and
`ProtocolsTest/PQXDH/CallerFaultFixtures.lean`, and carry their own dependency checks. They show
that the events of the correctness statements fail for broken entry points, and that the premises
on the generator can hold. On a trust answer that is an error, they show that the step statements
hold with a returned value and reject a model with another error. They also show that the
conclusion of the derivation statement of the code's instance fails for at least one of two
constant MAC interfaces, that the draw requirement and the Kyber bounds with `δ = 0` of that
instance fail for a generator that does not terminate, and that the set-up experiment can return
`true` only if both start steps returned a session on some bundle, Kyber key pair and view of
Alice. No fixture shows that the contract premises hold, or that an extracted step returns a view.
-/

open Protocols.PQXDH Protocols.Realization

/-! ## Security -/

/-! Each headline bound carries its fault term `Pr[⊥]`. Below it, the file recalls the bound
without that term, with the totality premises that it adds. -/

recall Protocols.PQXDH.uakeInitiator_secure_dh
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC]
    [DecidableEq IdK] (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : libsignal_protocol.crypto.HmacSha256) (hC : PartialContracts H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : AKE.UAKE.Adversary
      (uakeInitiator P EntryPoints.extracted msg hasOPK KyberPrekeyKind.oneTime))
    (q : ℕ) (hq : A.OpensAtMostPerPhase q) (εsig εodh εaead εpk : ℝ)
    (hsig : ∀ (B : JointSigAdversary), (jointSigAdvantage P B).toReal ≤ εsig)
    (hodh : ∀ (D : PqxdhODHAdversary), pqxdhODHAdvantage H P D ≤ εodh)
    (haead : ∀ (B : AEAD.INT_CTXT_D_Adversary P.aead), AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hpk : ∀ (pk : PQPub),
      (Pr{let y ← (fun x => x.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    : fullAdvantage P msg hasOPK KyberPrekeyKind.oneTime A
        ≤ εsig + 2 * ↑q * (εodh + 2 * εaead) + 3 * ↑q ^ 2 * εpk
      + (rustRuntime.prFail (fullExp P msg hasOPK KyberPrekeyKind.oneTime A)).toReal

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_dh' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator_secure_dh

recall Protocols.PQXDH.uakeInitiator_secure_dh_total
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC]
    [DecidableEq IdK] (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : libsignal_protocol.crypto.HmacSha256) (hC : PartialContracts H) (hCt : CoreContracts)
    (hS : SignatureContracts) (hG : GenerateTotal)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : AKE.UAKE.Adversary
      (uakeInitiator P EntryPoints.extracted msg hasOPK KyberPrekeyKind.oneTime))
    (hA : Adversary.SendsFittingMessages A) (q : ℕ) (hq : A.OpensAtMostPerPhase q)
    (εsig εodh εaead εpk : ℝ)
    (hsig : ∀ (B : JointSigAdversary), (jointSigAdvantage P B).toReal ≤ εsig)
    (hodh : ∀ (D : PqxdhODHAdversary), pqxdhODHAdvantage H P D ≤ εodh)
    (haead : ∀ (B : AEAD.INT_CTXT_D_Adversary P.aead), AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hpk : ∀ (pk : PQPub),
      (Pr{let y ← (fun x => x.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    : fullAdvantage P msg hasOPK KyberPrekeyKind.oneTime A
        ≤ εsig + 2 * ↑q * (εodh + 2 * εaead) + 3 * ↑q ^ 2 * εpk

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_dh_total' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator_secure_dh_total

recall Protocols.PQXDH.uakeInitiator_secure_pq
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC]
    [DecidableEq IdK] (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : libsignal_protocol.crypto.HmacSha256) (hC : PartialContracts H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (K : KEMScheme ProbComp Key PQPub PQPriv (Aeneas.Std.Slice Aeneas.Std.U8))
    (hK : KyberBridge P K)
    (A : AKE.UAKE.Adversary
      (uakeInitiator P EntryPoints.extracted msg hasOPK KyberPrekeyKind.oneTime))
    (q : ℕ) (hq : A.OpensAtMostPerPhase q) (εsig εkem εaead εkdf εpk : ℝ)
    (hsig : ∀ (B : JointSigAdversary), (jointSigAdvantage P B).toReal ≤ εsig)
    (hkem : ∀ (B : K.IND_CCA_Adversary),
      (KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp B).toReal ≤ εkem)
    (haead : ∀ (B : AEAD.INT_CTXT_D_Adversary P.aead), AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hkdf : ∀ (D : PRFScheme.PRFAdversary (Key × Key × Key × Option Key) (Key × Key × Key)),
      ((kdfPRF H).prfAdvantage D).toReal ≤ εkdf)
    (hpk : ∀ (pk : PQPub),
      (Pr{let y ← (fun x => x.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    : fullAdvantage P msg hasOPK KyberPrekeyKind.oneTime A
        ≤ εsig + 2 * ↑q * (εkem + εaead + εkdf) + 3 * ↑q ^ 2 * εpk
      + (rustRuntime.prFail (fullExp P msg hasOPK KyberPrekeyKind.oneTime A)).toReal

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_pq' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator_secure_pq

recall Protocols.PQXDH.uakeInitiator_secure_pq_total
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC]
    [DecidableEq IdK] (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : libsignal_protocol.crypto.HmacSha256) (hC : PartialContracts H) (hCt : CoreContracts)
    (hS : SignatureContracts) (hG : GenerateTotal)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (K : KEMScheme ProbComp Key PQPub PQPriv (Aeneas.Std.Slice Aeneas.Std.U8))
    (hK : KyberBridge P K)
    (A : AKE.UAKE.Adversary
      (uakeInitiator P EntryPoints.extracted msg hasOPK KyberPrekeyKind.oneTime))
    (hA : Adversary.SendsFittingMessages A) (q : ℕ) (hq : A.OpensAtMostPerPhase q)
    (εsig εkem εaead εkdf εpk : ℝ)
    (hsig : ∀ (B : JointSigAdversary), (jointSigAdvantage P B).toReal ≤ εsig)
    (hkem : ∀ (B : K.IND_CCA_Adversary),
      (KEMScheme.IND_CCA_Advantage ProbCompRuntime.probComp B).toReal ≤ εkem)
    (haead : ∀ (B : AEAD.INT_CTXT_D_Adversary P.aead), AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hkdf : ∀ (D : PRFScheme.PRFAdversary (Key × Key × Key × Option Key) (Key × Key × Key)),
      ((kdfPRF H).prfAdvantage D).toReal ≤ εkdf)
    (hpk : ∀ (pk : PQPub),
      (Pr{let y ← (fun x => x.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    : fullAdvantage P msg hasOPK KyberPrekeyKind.oneTime A
        ≤ εsig + 2 * ↑q * (εkem + εaead + εkdf) + 3 * ↑q ^ 2 * εpk

/--
info: 'Protocols.PQXDH.uakeInitiator_secure_pq_total' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator_secure_pq_total

recall Protocols.PQXDH.fullExp_noLostMass
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
    (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool) (hC : CoreContracts)
    (hS : SignatureContracts) (hG : GenerateTotal) (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : AKE.UAKE.Adversary
      (uakeInitiator P EntryPoints.extracted msg hasOPK KyberPrekeyKind.oneTime))
    (hA : Adversary.SendsFittingMessages A)
    : rustRuntime.prFail (fullExp P msg hasOPK KyberPrekeyKind.oneTime A) = 0

/--
info: 'Protocols.PQXDH.fullExp_noLostMass' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.fullExp_noLostMass

/-! ## Correctness -/

recall Protocols.PQXDH.coreCompletion_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (hasOPK : Bool) (hC : CoreContracts)
    (H : libsignal_protocol.crypto.HmacSha256) (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom) (hCoins : ∀ r ∈ support P.coins, Dom r)
    : rustRuntime.evalDist (coreCompletionExp P EntryPoints.extracted hasOPK) {true} = 1

/--
info: 'Protocols.PQXDH.coreCompletion_extracted' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.coreCompletion_extracted

recall Protocols.PQXDH.jointKeyAgreement_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (hasOPK : Bool) (hC : CoreContracts)
    (H : libsignal_protocol.crypto.HmacSha256) (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom) (hCoins : ∀ r ∈ support P.coins, Dom r)
    (δ : ENNReal) (hδ : KyberDeltaCorrect P δ)
    : 1 - δ ≤ rustRuntime.evalDist (jointKeyExp P EntryPoints.extracted hasOPK) {true}

/--
info: 'Protocols.PQXDH.jointKeyAgreement_extracted' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.jointKeyAgreement_extracted

recall Protocols.PQXDH.uakeInitiator_agreement_le
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
    (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool) (kind : KyberPrekeyKind)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hAead : AEAD.PerfectlyCorrect P.aead)
    : rustRuntime.evalDist (kyberKemAfterGenerate P).correctnessExperiment {true}
      ≤ rustRuntime.evalDist
      (AKE.UAKE.agreementExp (uakeInitiator P EntryPoints.extracted msg hasOPK kind)) {true}

/--
info: 'Protocols.PQXDH.uakeInitiator_agreement_le' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator_agreement_le

recall Protocols.PQXDH.uakeRecipient_agreement_le
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
    (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool) (kind : KyberPrekeyKind)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hAead : AEAD.PerfectlyCorrect P.aead)
    : rustRuntime.evalDist (kyberKemAfterGenerate P).correctnessExperiment {true}
      ≤ rustRuntime.evalDist
      (AKE.UAKE.agreementExp (uakeRecipient P EntryPoints.extracted msg hasOPK kind)) {true}

/--
info: 'Protocols.PQXDH.uakeRecipient_agreement_le' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeRecipient_agreement_le

recall Protocols.PQXDH.wrapperAgreement_uakeInitiator
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
    (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool) (kind : KyberPrekeyKind)
    (hC : CoreContracts) (hS : SignatureContracts) (hG : GenerateTotal)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hAead : AEAD.PerfectlyCorrect P.aead) (δ : ENNReal)
    (hδ : KyberDeltaCorrectAfterGenerate P δ)
    : 1 - δ
      ≤ rustRuntime.evalDist
      (AKE.UAKE.agreementExp (uakeInitiator P EntryPoints.extracted msg hasOPK kind)) {true}

/--
info: 'Protocols.PQXDH.wrapperAgreement_uakeInitiator' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.wrapperAgreement_uakeInitiator

recall Protocols.PQXDH.wrapperAgreement_uakeRecipient
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq IdC] [DecidableEq IdK]
    (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool) (kind : KyberPrekeyKind)
    (hC : CoreContracts) (hS : SignatureContracts) (hG : GenerateTotal)
    (H : libsignal_protocol.crypto.HmacSha256)
    (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hAead : AEAD.PerfectlyCorrect P.aead) (δ : ENNReal)
    (hδ : KyberDeltaCorrectAfterGenerate P δ)
    : 1 - δ
      ≤ rustRuntime.evalDist
      (AKE.UAKE.agreementExp (uakeRecipient P EntryPoints.extracted msg hasOPK kind)) {true}

/--
info: 'Protocols.PQXDH.wrapperAgreement_uakeRecipient' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.wrapperAgreement_uakeRecipient

/-! ## Entry-point branches

The branch equations of the extracted `pqxdh_accept` and `pqxdh_initiate`, one for every way that a
call can end, and the summaries that follow from them. The equations use no contract, so their
dependencies are the opaque leaves that the entry points call. `initiate_err_rng_eq` also takes
`KyberPartial` as a premise. -/

section EntryPointBranches

open Aeneas Aeneas.Std Result
open libsignal_protocol

recall Protocols.PQXDH.accept_noncanonical_eq
    (rp : pqxdh.RecipientParameters)
    (hc : acceptCanonical rp = .ok false) :
    pqxdh.pqxdh_accept rp = (do
      let s ← Str.Insts.AllocBorrowToOwnedString.to_owned
        (toStr "incoming base key is invalid")
      .ok (.Err (.InvalidMessage protocol.CiphertextMessageType.PreKey s)))

/--
info: 'Protocols.PQXDH.accept_noncanonical_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_noncanonical_eq

recall Protocols.PQXDH.accept_dh1_err_eq
    (rp : pqxdh.RecipientParameters) (e : libsignal_core.curve.CurveError)
    (hc : acceptCanonical rp = .ok true) (h1 : acceptDh1 rp = .ok (.Err e)) :
    pqxdh.pqxdh_accept rp = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v))

/--
info: 'Protocols.PQXDH.accept_dh1_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_dh1_err_eq

recall Protocols.PQXDH.accept_dh2_err_eq
    (rp : pqxdh.RecipientParameters) (d1 : Slice U8)
    (e : libsignal_core.curve.CurveError)
    (hc : acceptCanonical rp = .ok true) (h1 : acceptDh1 rp = .ok (.Ok d1))
    (hl : (kdfPrefixBytes [d1]).length ≤ Usize.max) (h2 : acceptDh2 rp = .ok (.Err e)) :
    pqxdh.pqxdh_accept rp = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v))

/--
info: 'Protocols.PQXDH.accept_dh2_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_dh2_err_eq

recall Protocols.PQXDH.accept_dh3_err_eq
    (rp : pqxdh.RecipientParameters) (d1 d2 : Slice U8)
    (e : libsignal_core.curve.CurveError)
    (hc : acceptCanonical rp = .ok true) (h1 : acceptDh1 rp = .ok (.Ok d1))
    (h2 : acceptDh2 rp = .ok (.Ok d2)) (hl : (kdfPrefixBytes [d1, d2]).length ≤ Usize.max)
    (h3 : acceptDh3 rp = .ok (.Err e)) :
    pqxdh.pqxdh_accept rp = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v))

/--
info: 'Protocols.PQXDH.accept_dh3_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_dh3_err_eq

recall Protocols.PQXDH.accept_dh4_err_eq
    (rp : pqxdh.RecipientParameters) (opk : libsignal_core.curve.KeyPair)
    (d1 d2 d3 : Slice U8) (e : libsignal_core.curve.CurveError)
    (hc : acceptCanonical rp = .ok true) (hopk : rp.our_one_time_pre_key_pair = some opk)
    (h1 : acceptDh1 rp = .ok (.Ok d1)) (h2 : acceptDh2 rp = .ok (.Ok d2))
    (h3 : acceptDh3 rp = .ok (.Ok d3)) (hl : (kdfPrefixBytes [d1, d2, d3]).length ≤ Usize.max)
    (h4 : acceptDh4 rp opk = .ok (.Err e)) :
    pqxdh.pqxdh_accept rp = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v))

/--
info: 'Protocols.PQXDH.accept_dh4_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_dh4_err_eq

recall Protocols.PQXDH.accept_decaps_err_eq
    (rp : pqxdh.RecipientParameters) (d1 d2 d3 : Slice U8)
    (d4 : Option (Slice U8)) (e : error.SignalProtocolError)
    (hc : acceptCanonical rp = .ok true) (hag : AcceptAgreements rp d1 d2 d3 d4)
    (hl : (kdfPrefixBytes (d1 :: d2 :: d3 :: d4.toList)).length ≤ Usize.max)
    (hd : acceptDecaps rp = .ok (.Err e)) :
    pqxdh.pqxdh_accept rp = .ok (.Err e)

/--
info: 'Protocols.PQXDH.accept_decaps_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_decaps_err_eq

recall Protocols.PQXDH.accept_ok_eq
    (rp : pqxdh.RecipientParameters) (d1 d2 d3 ss km : Slice U8)
    (d4 : Option (Slice U8)) (hk : pqxdh.HandshakeKeys)
    (hc : acceptCanonical rp = .ok true) (hag : AcceptAgreements rp d1 d2 d3 d4)
    (hd : acceptDecaps rp = .ok (.Ok ss)) (hkm : kdfInput d1 d2 d3 d4 ss = .ok km)
    (hder : pqxdh.HandshakeKeys.derive km = .ok hk) :
    pqxdh.pqxdh_accept rp = .ok (.Ok hk)

/--
info: 'Protocols.PQXDH.accept_ok_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_ok_eq

recall Protocols.PQXDH.accept_cases
    (rp : pqxdh.RecipientParameters)
    (res : core.result.Result pqxdh.HandshakeKeys error.SignalProtocolError)
    (h : pqxdh.pqxdh_accept rp = .ok res) :
    (acceptCanonical rp = .ok false ∧
      ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned
          (toStr "incoming base key is invalid") = .ok s ∧
        res = .Err (.InvalidMessage protocol.CiphertextMessageType.PreKey s)) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ e v, acceptDh1 rp = .ok (.Err e) ∧
        error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
        res = .Err v) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ d1 e v, acceptDh1 rp = .ok (.Ok d1) ∧ (kdfPrefixBytes [d1]).length ≤ Usize.max ∧
        acceptDh2 rp = .ok (.Err e) ∧
        error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
        res = .Err v) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ d1 d2 e v, acceptDh1 rp = .ok (.Ok d1) ∧ acceptDh2 rp = .ok (.Ok d2) ∧
        (kdfPrefixBytes [d1, d2]).length ≤ Usize.max ∧ acceptDh3 rp = .ok (.Err e) ∧
        error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
        res = .Err v) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ opk d1 d2 d3 e v, rp.our_one_time_pre_key_pair = some opk ∧
        acceptDh1 rp = .ok (.Ok d1) ∧ acceptDh2 rp = .ok (.Ok d2) ∧
        acceptDh3 rp = .ok (.Ok d3) ∧ (kdfPrefixBytes [d1, d2, d3]).length ≤ Usize.max ∧
        acceptDh4 rp opk = .ok (.Err e) ∧
        error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
        res = .Err v) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ d1 d2 d3 d4 e, AcceptAgreements rp d1 d2 d3 d4 ∧
        (kdfPrefixBytes (d1 :: d2 :: d3 :: d4.toList)).length ≤ Usize.max ∧
        acceptDecaps rp = .ok (.Err e) ∧ res = .Err e) ∨
    (acceptCanonical rp = .ok true ∧
      ∃ d1 d2 d3 d4 ss km hk, AcceptAgreements rp d1 d2 d3 d4 ∧
        acceptDecaps rp = .ok (.Ok ss) ∧ kdfInput d1 d2 d3 d4 ss = .ok km ∧
        pqxdh.HandshakeKeys.derive km = .ok hk ∧ res = .Ok hk)

/--
info: 'Protocols.PQXDH.accept_cases' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_cases

recall Protocols.PQXDH.initiate_dh1_err_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r : Rand) (e : libsignal_core.curve.CurveError)
    (h1 : initiateDh1 ip = .ok (.Err e)) :
    pqxdh.pqxdh_initiate rng crng ip r = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v, r))

/--
info: 'Protocols.PQXDH.initiate_dh1_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_dh1_err_eq

recall Protocols.PQXDH.initiate_dh2_err_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r : Rand) (d1 : Slice U8)
    (e : libsignal_core.curve.CurveError) (h1 : initiateDh1 ip = .ok (.Ok d1))
    (hl : (kdfPrefixBytes [d1]).length ≤ Usize.max) (h2 : initiateDh2 ip = .ok (.Err e)) :
    pqxdh.pqxdh_initiate rng crng ip r = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v, r))

/--
info: 'Protocols.PQXDH.initiate_dh2_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_dh2_err_eq

recall Protocols.PQXDH.initiate_dh3_err_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r : Rand) (d1 d2 : Slice U8)
    (e : libsignal_core.curve.CurveError) (h1 : initiateDh1 ip = .ok (.Ok d1))
    (h2 : initiateDh2 ip = .ok (.Ok d2)) (hl : (kdfPrefixBytes [d1, d2]).length ≤ Usize.max)
    (h3 : initiateDh3 ip = .ok (.Err e)) :
    pqxdh.pqxdh_initiate rng crng ip r = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v, r))

/--
info: 'Protocols.PQXDH.initiate_dh3_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_dh3_err_eq

recall Protocols.PQXDH.initiate_dh4_err_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r : Rand) (opk : libsignal_core.curve.PublicKey)
    (d1 d2 d3 : Slice U8) (e : libsignal_core.curve.CurveError)
    (hopk : ip.their_one_time_pre_key = some opk) (h1 : initiateDh1 ip = .ok (.Ok d1))
    (h2 : initiateDh2 ip = .ok (.Ok d2)) (h3 : initiateDh3 ip = .ok (.Ok d3))
    (hl : (kdfPrefixBytes [d1, d2, d3]).length ≤ Usize.max)
    (h4 : initiateDh4 ip opk = .ok (.Err e)) :
    pqxdh.pqxdh_initiate rng crng ip r = (do
      let v ← error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e
      .ok (.Err v, r))

/--
info: 'Protocols.PQXDH.initiate_dh4_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_dh4_err_eq

recall Protocols.PQXDH.initiate_encaps_err_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r r' : Rand) (d1 d2 d3 : Slice U8)
    (d4 : Option (Slice U8)) (e : error.SignalProtocolError)
    (hag : InitiateAgreements ip d1 d2 d3 d4)
    (hl : (kdfPrefixBytes (d1 :: d2 :: d3 :: d4.toList)).length ≤ Usize.max)
    (he : initiateEncaps crng ip r = .ok (.Err e, r')) :
    pqxdh.pqxdh_initiate rng crng ip r = .ok (.Err e, r')

/--
info: 'Protocols.PQXDH.initiate_encaps_err_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_encaps_err_eq

recall Protocols.PQXDH.initiate_ok_eq
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r r' : Rand) (d1 d2 d3 ss ct km : Slice U8)
    (d4 : Option (Slice U8)) (hk : pqxdh.HandshakeKeys)
    (hag : InitiateAgreements ip d1 d2 d3 d4)
    (he : initiateEncaps crng ip r = .ok (.Ok (ss, ct), r'))
    (hkm : kdfInput d1 d2 d3 d4 ss = .ok km) (hder : pqxdh.HandshakeKeys.derive km = .ok hk) :
    pqxdh.pqxdh_initiate rng crng ip r =
      .ok (.Ok { keys := hk, kyber_ciphertext := ct }, r')

/--
info: 'Protocols.PQXDH.initiate_ok_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_ok_eq

recall Protocols.PQXDH.initiate_cases
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : pqxdh.InitiatorParameters) (r r' : Rand)
    (res : core.result.Result pqxdh.InitiatorAgreement error.SignalProtocolError)
    (h : pqxdh.pqxdh_initiate rng crng ip r = .ok (res, r')) :
    (∃ e v, initiateDh1 ip = .ok (.Err e) ∧
      error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
      res = .Err v ∧ r' = r) ∨
    (∃ d1 e v, initiateDh1 ip = .ok (.Ok d1) ∧ (kdfPrefixBytes [d1]).length ≤ Usize.max ∧
      initiateDh2 ip = .ok (.Err e) ∧
      error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
      res = .Err v ∧ r' = r) ∨
    (∃ d1 d2 e v, initiateDh1 ip = .ok (.Ok d1) ∧ initiateDh2 ip = .ok (.Ok d2) ∧
      (kdfPrefixBytes [d1, d2]).length ≤ Usize.max ∧ initiateDh3 ip = .ok (.Err e) ∧
      error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
      res = .Err v ∧ r' = r) ∨
    (∃ opk d1 d2 d3 e v, ip.their_one_time_pre_key = some opk ∧
      initiateDh1 ip = .ok (.Ok d1) ∧ initiateDh2 ip = .ok (.Ok d2) ∧
      initiateDh3 ip = .ok (.Ok d3) ∧ (kdfPrefixBytes [d1, d2, d3]).length ≤ Usize.max ∧
      initiateDh4 ip opk = .ok (.Err e) ∧
      error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok v ∧
      res = .Err v ∧ r' = r) ∨
    (∃ d1 d2 d3 d4 e, InitiateAgreements ip d1 d2 d3 d4 ∧
      (kdfPrefixBytes (d1 :: d2 :: d3 :: d4.toList)).length ≤ Usize.max ∧
      initiateEncaps crng ip r = .ok (.Err e, r') ∧ res = .Err e) ∨
    (∃ d1 d2 d3 d4 ss ct km hk, InitiateAgreements ip d1 d2 d3 d4 ∧
      initiateEncaps crng ip r = .ok (.Ok (ss, ct), r') ∧ kdfInput d1 d2 d3 d4 ss = .ok km ∧
      pqxdh.HandshakeKeys.derive km = .ok hk ∧
      res = .Ok { keys := hk, kyber_ciphertext := ct })

/--
info: 'Protocols.PQXDH.initiate_cases' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_cases

recall Protocols.PQXDH.encaps_err_state
    {Rand : Type} (hK : KyberPartial) (crng : rand_core_1.CryptoRng Rand)
    (key : kem.Key kem.Public) (r r' : Rand) (e : error.SignalProtocolError)
    (h : kem.KeyPublic.encapsulate crng key r = .ok (.Err e, r')) : r' = r

/--
info: 'Protocols.PQXDH.encaps_err_state' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.encaps_err_state

recall Protocols.PQXDH.initiate_err_rng_eq
    {Rand : Type} (hK : KyberPartial) (crng : rand_core_1.CryptoRng Rand)
    (rng : rand.rng.Rng Rand) (ip : pqxdh.InitiatorParameters) (r r' : Rand)
    (e : error.SignalProtocolError)
    (h : pqxdh.pqxdh_initiate rng crng ip r = .ok (.Err e, r')) : r' = r

/--
info: 'Protocols.PQXDH.initiate_err_rng_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_err_rng_eq


end EntryPointBranches

/-! ## Entry-point definitions -/

/--
info: 'Protocols.PQXDH.kdfPrefixBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfPrefixBytes

/--
info: 'Protocols.PQXDH.acceptCanonical' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.is_torsion_free]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptCanonical

/--
info: 'Protocols.PQXDH.acceptDh1' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh1

/--
info: 'Protocols.PQXDH.acceptDh2' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh2

/--
info: 'Protocols.PQXDH.acceptDh3' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh3

/--
info: 'Protocols.PQXDH.acceptDh4' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh4

/--
info: 'Protocols.PQXDH.acceptDecaps' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDecaps

/--
info: 'Protocols.PQXDH.AcceptAgreements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AcceptAgreements

/--
info: 'Protocols.PQXDH.initiateDh1' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh1

/--
info: 'Protocols.PQXDH.initiateDh2' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh2

/--
info: 'Protocols.PQXDH.initiateDh3' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh3

/--
info: 'Protocols.PQXDH.initiateDh4' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh4

/--
info: 'Protocols.PQXDH.initiateEncaps' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateEncaps

/--
info: 'Protocols.PQXDH.InitiateAgreements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.InitiateAgreements

/-! ## Witness -/

recall Protocols.PQXDH.initiate_kdfInput_witness
    {Rand : Type} (crng : rand_core_1.CryptoRng Rand) (rng : rand.rng.Rng Rand)
    (ip : libsignal_protocol.pqxdh.InitiatorParameters) (r r' : Rand) (ag : InitiatorAgreement)
    (h : libsignal_protocol.pqxdh.pqxdh_initiate rng crng ip r = Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Ok ag, r'))
    : ∃ km, InitiateKdfInput crng ip r km ∧ libsignal_protocol.pqxdh.HandshakeKeys.derive km
      = Aeneas.Std.Result.ok ag.keys

/--
info: 'Protocols.PQXDH.initiate_kdfInput_witness' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiate_kdfInput_witness

recall Protocols.PQXDH.accept_kdfInput_witness
    (rp : libsignal_protocol.pqxdh.RecipientParameters) (hk : HandshakeKeys)
    (h : libsignal_protocol.pqxdh.pqxdh_accept rp = Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Ok hk))
    : ∃ km, AcceptKdfInput rp km ∧ libsignal_protocol.pqxdh.HandshakeKeys.derive km
      = Aeneas.Std.Result.ok hk

/--
info: 'Protocols.PQXDH.accept_kdfInput_witness' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.accept_kdfInput_witness

/-! ## Honest run

What the wrappers around the Kyber backend return under the backend contracts, the agreement of
valid key pairs, the key derivation on 32-byte inputs, and one honest run of the two entry points.
The correctness proofs of the Full realization use them. -/

section HonestRun

open Aeneas Aeneas.Std Result
open libsignal_protocol

recall Protocols.PQXDH.encapsulate_ok
    (hE : KyberEncapsBackend) {R : Type} (crng : rand_core_1.CryptoRng R)
    (Dom : R → Prop) (hRng : RngTotal crng.RngCoreInst Dom) (pk : PQPub) (r : R)
    (hpk : pk.key_data.data.length = 1568) (hr : Dom r) :
    ∃ (ss ct0 ct : Slice U8) (r' : R),
      kem.KeyPublic.encapsulate crng pk r = .ok (.Ok (ss, ct), r') ∧ ss.length = 32 ∧
        ct0.length = 1568 ∧ ct.val = 8#u8 :: ct0.val

/--
info: 'Protocols.PQXDH.encapsulate_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.encapsulate_ok

recall Protocols.PQXDH.decapsulate_serialized_ok
    (hD : KyberDecaps) (sk : PQPriv) (ct ct0 : Slice U8)
    (hsk : sk.key_data.data.length = 3168) (hct : ct.val = 8#u8 :: ct0.val)
    (hct0 : ct0.length = 1568) :
    ∃ ss : Slice U8, kem.KeySecret.decapsulate sk ct = .ok (.Ok ss) ∧ ss.length = 32

/--
info: 'Protocols.PQXDH.decapsulate_serialized_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.decapsulate_serialized_ok

recall Protocols.PQXDH.agreement_of_valid
    (hA : AgreementDerived) {kp₁ kp₂ : ECKeyPair}
    (h₁ : ECKeyPairValid kp₁) (h₂ : ECKeyPairValid kp₂) :
    ∃ s : Slice U8, s.length = 32 ∧
      curve.PrivateKey.calculate_agreement kp₁.private_key kp₂.public_key = .ok (.Ok s) ∧
      curve.PrivateKey.calculate_agreement kp₂.private_key kp₁.public_key = .ok (.Ok s)

/--
info: 'Protocols.PQXDH.agreement_of_valid' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.agreement_of_valid

recall Protocols.PQXDH.kdfInput_derive_ok
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (d1 d2 d3 ss : Slice U8) (d4 : Option (Slice U8)) (h1 : d1.length = 32)
    (h2 : d2.length = 32) (h3 : d3.length = 32) (h4 : ∀ d ∈ d4, d.length = 32)
    (hss : ss.length = 32) :
    ∃ (km : Slice U8) (hk : HandshakeKeys), kdfInput d1 d2 d3 d4 ss = .ok km ∧
      pqxdh.HandshakeKeys.derive km = .ok hk ∧ hk.chain_key.index = 0#u32

/--
info: 'Protocols.PQXDH.kdfInput_derive_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfInput_derive_ok

recall Protocols.PQXDH.honest_run_ok
    (hC : CoreContracts) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) {Rand : Type} (rng : rand.rng.Rng Rand)
    (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (ikA ikB spkB ekA : ECKeyPair)
    (opkB : Option ECKeyPair) (pqpkB : PQKeyPair) (r : Rand)
    (hikA : ECKeyPairValid ikA) (hikB : ECKeyPairValid ikB) (hspkB : ECKeyPairValid spkB)
    (hekA : ECKeyPairValid ekA) (hopkB : ∀ kp ∈ opkB, ECKeyPairValid kp)
    (hpq : PQKeyPairShape pqpkB) (hr : Dom r) :
    ∃ (ss ct ss' : Slice U8) (r' : Rand) (hkA hkB : HandshakeKeys),
      kem.KeyPublic.encapsulate crng pqpkB.public_key r = .ok (.Ok (ss, ct), r') ∧
      kem.KeySecret.decapsulate pqpkB.secret_key ct = .ok (.Ok ss') ∧
      pqxdh.pqxdh_initiate rng crng
          { our_identity_key_pair := identityKeyPairOf ikA
            our_ephemeral_key_pair := ekA
            their_identity_key := identityKeyOf ikB
            their_signed_pre_key := spkB.public_key
            their_one_time_pre_key := opkB.map (·.public_key)
            their_ratchet_key := spkB.public_key
            their_kyber_pre_key := pqpkB.public_key
            self_session := false } r =
        .ok (.Ok { keys := hkA, kyber_ciphertext := ct }, r') ∧
      pqxdh.pqxdh_accept
          { our_identity_key_pair := identityKeyPairOf ikB
            our_signed_pre_key_pair := spkB
            our_one_time_pre_key_pair := opkB
            our_kyber_pre_key_pair := pqpkB
            their_identity_key := identityKeyOf ikA
            their_ephemeral_key := ekA.public_key
            their_kyber_ciphertext := ct
            self_session := false } = .ok (.Ok hkB) ∧
      hkB.chain_key.index = 0#u32 ∧ (ss' = ss → hkA = hkB)

/--
info: 'Protocols.PQXDH.honest_run_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.honest_run_ok


end HonestRun

/-! ## Runtime and KEM correctness -/

recall Protocols.Realization.rustRuntime_coherent
    : AKE.UAKE.RuntimeCoherent rustRuntime

/--
info: 'Protocols.Realization.rustRuntime_coherent' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.rustRuntime_coherent

recall Protocols.Realization.liftResult_bind
    {ι : Type} {O : OracleSpec ι} {α β : Type} (x : Aeneas.Std.Result α)
    (f : α → Aeneas.Std.Result β)
    : liftResult (x >>= f) = liftResult x >>= fun a => liftResult (f a)

/--
info: 'Protocols.Realization.liftResult_bind' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.liftResult_bind

recall Protocols.Realization.liftResult_eq_pure_of_spec
    {ι : Type} {O : OracleSpec ι} {α : Type} {x : Aeneas.Std.Result α} {a : α}
    (h : Aeneas.Std.WP.spec x fun x => x = a)
    : liftResult x = pure a

/--
info: 'Protocols.Realization.liftResult_eq_pure_of_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.liftResult_eq_pure_of_spec

recall Protocols.Realization.prEvent_liftM_bind_liftM_swap
    {α β γ : Type} (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → RustOracleComp unifSpec γ) (q : γ → Prop)
    : Pr{let y ← ((liftM mx : RustOracleComp unifSpec α) >>= fun a =>
        (liftM my : RustOracleComp unifSpec β) >>= fun b => f a b)}[q y] =
      Pr{let y ← ((liftM my : RustOracleComp unifSpec β) >>= fun b =>
        (liftM mx : RustOracleComp unifSpec α) >>= fun a => f a b)}[q y]

/--
info: 'Protocols.Realization.prEvent_liftM_bind_liftM_swap' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.prEvent_liftM_bind_liftM_swap

recall Protocols.Realization.probOutput_rustRuntime
    {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (mx : RustOracleComp unifSpec α) (a : α)
    : rustRuntime.evalDist mx {a} = Pr{let r ← ExceptT.run mx}[r = Except.ok a]

/--
info: 'Protocols.Realization.probOutput_rustRuntime' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.probOutput_rustRuntime

recall Protocols.Realization.probFailure_rustRuntime
    {α : Type} [MeasurableSpace α] (mx : RustOracleComp unifSpec α)
    : rustRuntime.prFail mx = Pr{let r ← ExceptT.run mx}[r.toBool = false]

/--
info: 'Protocols.Realization.probFailure_rustRuntime' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.probFailure_rustRuntime

recall Protocols.Realization.noError_pure
    {α : Type} (a : α)
    : ∀ e, Except.error e ∉ support (pure a : RustOracleComp unifSpec α).run

/--
info: 'Protocols.Realization.noError_pure' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.noError_pure

recall Protocols.Realization.noError_liftResult
    {α : Type} (x : Aeneas.Std.Result α) (a : α) (h : x = .ok a)
    : ∀ e, Except.error e ∉ support (liftResult x : RustOracleComp unifSpec α).run

/--
info: 'Protocols.Realization.noError_liftResult' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.noError_liftResult

recall Protocols.Realization.noError_liftM
    {α : Type} (p : ProbComp α)
    : ∀ e, Except.error e ∉ support (liftM p : RustOracleComp unifSpec α).run

/--
info: 'Protocols.Realization.noError_liftM' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.noError_liftM

recall Protocols.Realization.noError_bind
    {α β : Type} (x : RustOracleComp unifSpec α) (f : α → RustOracleComp unifSpec β)
    (hx : ∀ e, Except.error e ∉ support x.run)
    (hf : ∀ a ∈ support x, ∀ e, Except.error e ∉ support (f a).run)
    : ∀ e, Except.error e ∉ support (x >>= f).run

/--
info: 'Protocols.Realization.noError_bind' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.noError_bind

recall Protocols.Realization.prFail_eq_zero_of_noError
    {α : Type} [MeasurableSpace α] (mx : RustOracleComp unifSpec α)
    (h : ∀ e, Except.error e ∉ support mx.run)
    : rustRuntime.prFail mx = 0

/--
info: 'Protocols.Realization.prFail_eq_zero_of_noError' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.prFail_eq_zero_of_noError

recall KEMScheme.correctnessError_eq_zero_iff_perfectlyCorrect
    {m : Type → Type} [Monad m] {K PK SK C : Type} [DecidableEq K] (kem : KEMScheme m K PK SK C)
    (runtime : ProbCompRuntime m)
    : kem.correctnessError runtime = 0 ↔ kem.PerfectlyCorrect runtime

/--
info: 'KEMScheme.correctnessError_eq_zero_iff_perfectlyCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KEMScheme.correctnessError_eq_zero_iff_perfectlyCorrect

recall KEMScheme.one_sub_le_probOutput_of_deltaCorrect
    {m : Type → Type} [Monad m] {K PK SK C : Type} [DecidableEq K] {kem : KEMScheme m K PK SK C}
    {runtime : ProbCompRuntime m} {δ : ENNReal} (h : kem.deltaCorrect runtime δ)
    : 1 - δ ≤ runtime.evalDist kem.correctnessExperiment {true}

/--
info: 'KEMScheme.one_sub_le_probOutput_of_deltaCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KEMScheme.one_sub_le_probOutput_of_deltaCorrect

recall Protocols.PQXDH.kyberKem_correctExp_sound
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (h : true ∈ support (kyberKem P).correctnessExperiment)
    : ∃ kp ∈ support P.pqKeygen, ∃ r ∈ support P.coins, ∃ ss ct r',
      libsignal_protocol.kem.KeyPublic.encapsulate P.cryptoRngInst kp.public_key r
      = Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (ss, ct), r')
      ∧ libsignal_protocol.kem.KeySecret.decapsulate kp.secret_key ct = Aeneas.Std.Result.ok
      (Aeneas.Std.core.result.Result.Ok ss)

/--
info: 'Protocols.PQXDH.kyberKem_correctExp_sound' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberKem_correctExp_sound

recall Protocols.PQXDH.initiator_output_eq
    {Rand Msg C IdC IdK : Type} [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (st : InitiatorState Rand Msg)
    : (initiator P E).output st = pure (Option.map (fun j => some j.root) st.jointKeys) ∧
      (initiatorNoConfirm P E).output st = pure (Option.map (fun j => some j.root) st.jointKeys)

/--
info: 'Protocols.PQXDH.initiator_output_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiator_output_eq

recall Protocols.PQXDH.recipient_output_eq
    {Rand Msg C IdC IdK : Type} [DecidableEq IdC] [DecidableEq IdK] (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (hasOPK : Bool) (kind : KyberPrekeyKind) (st : RecipientState Msg)
    : (recipient P E hasOPK kind).output st =
        pure (Option.map (fun j => some j.root) st.jointKeys) ∧
      (recipientNoConfirm P E hasOPK kind).output st = pure
      (Option.map (fun j => some j.root) st.jointKeys)

/--
info: 'Protocols.PQXDH.recipient_output_eq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.recipient_output_eq

/-! ## Definitions -/

/--
info: 'Protocols.Realization.rustRuntime' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.rustRuntime

/--
info: 'Protocols.Realization.liftResult' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.liftResult

/--
info: 'Protocols.PQXDH.kyberKem' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberKem

/--
info: 'Protocols.PQXDH.KyberDeltaCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberDeltaCorrect

/--
info: 'Protocols.PQXDH.kyberKemAfterGenerate' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberKemAfterGenerate

/--
info: 'Protocols.PQXDH.KyberDeltaCorrectAfterGenerate' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberDeltaCorrectAfterGenerate

/-- info: 'Protocols.PQXDH.KyberPrekeyKind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberPrekeyKind

/--
info: 'Protocols.PQXDH.GenerateTotal' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.GenerateTotal

/--
info: 'Protocols.PQXDH.uakeInitiator' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeInitiator

/--
info: 'Protocols.PQXDH.uakeRecipient' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.uakeRecipient

/--
info: 'Protocols.PQXDH.fullPartnering' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.fullPartnering

/--
info: 'Protocols.PQXDH.fullExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.fullExp

/--
info: 'Protocols.PQXDH.fullAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.fullAdvantage

/--
info: 'Protocols.PQXDH.CoreContracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 x25519_dalek.x25519.PublicKey.as_bytes,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CoreContracts

/--
info: 'Protocols.PQXDH.SignatureContracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.SignatureContracts

/--
info: 'Protocols.PQXDH.PartialContracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.PartialContracts

/--
info: 'Protocols.PQXDH.KyberBridge' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberBridge

/--
info: 'Protocols.PQXDH.jointSigAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.jointSigAdvantage

/--
info: 'Protocols.PQXDH.pqxdhODHAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_agreement]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.pqxdhODHAdvantage

/--
info: 'Protocols.PQXDH.kdfPRF' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfPRF

/--
info: 'Protocols.PQXDH.coreCompletionExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.coreCompletionExp

/--
info: 'Protocols.PQXDH.jointKeyExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.jointKeyExp

/--
info: 'AKE.UAKE.agreementExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.agreementExp

/--
info: 'Protocols.PQXDH.Adversary.SendsFittingMessages' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Adversary.SendsFittingMessages

/-! ## Core's `KeyPair::generate` on `P.coins` -/

recall Protocols.PQXDH.generate_coins_evalDistEq
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) :
    ((do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (curve.KeyPair.generate P.rngInst P.cryptoRngInst r)) :
      RustOracleComp unifSpec (ECKeyPair × Rand)) =ᵈ
    ((do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (libsignal_core.curve.KeyPair.readClampDerive P.cryptoRngInst r)) :
      RustOracleComp unifSpec (ECKeyPair × Rand))

/--
info: 'Protocols.PQXDH.generate_coins_evalDistEq' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.generate_coins_evalDistEq

/-! ## Contracts on curve25519-dalek and x25519-dalek, and `GenerateTotal` -/

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.ClampIntegerContract : Prop :=
  ∀ b : Array U8 32#usize, ∃ c, curve25519_dalek.scalar.clamp_integer b = .ok c ∧
    curve25519_dalek.scalar.clamp_integer c = .ok c

/--
info: 'Protocols.PQXDH.ClampIntegerContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ClampIntegerContract

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.X25519SecretContract : Prop :=
  (∀ x : Array U8 32#usize, ∃ s,
    x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from x = .ok s ∧
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x) ∧
  ∀ s : x25519_dalek.x25519.StaticSecret, ∃ pk a,
    x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
    x25519_dalek.x25519.PublicKey.as_bytes pk = .ok a

/--
info: 'Protocols.PQXDH.X25519SecretContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.X25519SecretContract

recall Protocols.PQXDH.generateTotal_of_contracts (hClamp : ClampIntegerContract)
    (hX : X25519SecretContract) : GenerateTotal

/--
info: 'Protocols.PQXDH.generateTotal_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.generateTotal_of_contracts

/-! ## The fault-or-value form of the HKDF contract -/

recall Protocols.PQXDH.hkdfSha256Partial_of_contract {H : libsignal_protocol.crypto.HmacSha256}
    (h : libsignal_protocol.crypto.HkdfSha256Contract H) : HkdfSha256Partial H

/--
info: 'Protocols.PQXDH.hkdfSha256Partial_of_contract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.hkdfSha256Partial_of_contract

/-! ## Key-derivation mirror

The Lean mirror of the key derivation in `Protocols/PQXDH/Kdf.lean` and the byte types and
projections of `Protocols/PQXDH/Defs.lean` that it uses. -/

recall Protocols.PQXDH.deriveKeysTotal (H : libsignal_protocol.crypto.HmacSha256)
    (h_hkdf : libsignal_protocol.crypto.HkdfSha256Contract H) : DeriveKeysTotal

/--
info: 'Protocols.PQXDH.deriveKeysTotal' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.deriveKeysTotal

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.kdfInput_spec (dh1 dh2 dh3 : Slice U8) (dh4 : Option (Slice U8))
    (ss : Slice U8) (h_len : (kdfInputSliceBytes dh1 dh2 dh3 dh4 ss).length ≤ Usize.max) :
    kdfInput dh1 dh2 dh3 dh4 ss ⦃ inp => inp.val = kdfInputSliceBytes dh1 dh2 dh3 dh4 ss ⦄

/--
info: 'Protocols.PQXDH.kdfInput_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfInput_spec

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.kdfInput_fixed_spec (dh1 dh2 dh3 : Array U8 32#usize)
    (dh4 : Option (Array U8 32#usize)) (ss : Array U8 32#usize) :
    kdfInput dh1.to_slice dh2.to_slice dh3.to_slice (dh4.map (·.to_slice)) ss.to_slice
      ⦃ inp =>
        inp.val = kdfInputSliceBytes dh1.to_slice dh2.to_slice dh3.to_slice
          (dh4.map (·.to_slice)) ss.to_slice ∧
        inp.length = if dh4.isSome then 192 else 160 ⦄

/--
info: 'Protocols.PQXDH.kdfInput_fixed_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfInput_fixed_spec

/--
info: 'Protocols.PQXDH.kdfInputSliceBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfInputSliceBytes

/--
info: 'Protocols.PQXDH.deriveHK' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.deriveHK

/--
info: 'Protocols.PQXDH.deriveKeys' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.deriveKeys

/--
info: 'Protocols.PQXDH.DeriveKeysTotal' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.DeriveKeysTotal

/--
info: 'Protocols.PQXDH.kdfInput' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kdfInput

/--
info: 'Protocols.PQXDH.pubSlice' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.pubSlice

/--
info: 'Protocols.PQXDH.sliceOfKey' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.sliceOfKey

/--
info: 'Protocols.PQXDH.pubBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.pubBytes

/--
info: 'Protocols.PQXDH.ECPub' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ECPub

/--
info: 'Protocols.PQXDH.Key' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Key

/--
info: 'Protocols.PQXDH.HandshakeKeys' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.HandshakeKeys

/--
info: 'Protocols.PQXDH.rootKeyBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.rootKeyBytes

/--
info: 'Protocols.PQXDH.chainKeyBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.chainKeyBytes

/--
info: 'Protocols.PQXDH.pqrKeyBytes' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.pqrKeyBytes

/-- info: 'Protocols.PQXDH.Bytes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.Bytes

/-! ## X25519 facts

Facts about RFC 7748 `X25519` and clamping, stated with the definitions of the curve25519-dalek fork
that `Protocols/PQXDH/X25519.lean` imports. -/

open curve25519 in
recall Protocols.PQXDH.x25519_basepoint_comm (a b : Vector UInt8 32) :
    X25519 a (X25519 b (encodeUCoordinate 9)) = X25519 b (X25519 a (encodeUCoordinate 9))

/--
info: 'Protocols.PQXDH.x25519_basepoint_comm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.x25519_basepoint_comm

open curve25519 in
recall Protocols.PQXDH.L_not_dvd_clamp (k : ℕ) : ¬ L ∣ clamp k

/--
info: 'Protocols.PQXDH.L_not_dvd_clamp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.L_not_dvd_clamp

open curve25519 in
recall Protocols.PQXDH.x25519_basepoint_ne_zero (a b : Vector UInt8 32) :
    X25519 a (X25519 b (encodeUCoordinate 9)) ≠ encodeUCoordinate 0

/--
info: 'Protocols.PQXDH.x25519_basepoint_ne_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.x25519_basepoint_ne_zero

open curve25519 in
recall Protocols.PQXDH.clamp_clamp (k : ℕ) : clamp (clamp k) = clamp k

/--
info: 'Protocols.PQXDH.clamp_clamp' depends on axioms:
 [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.clamp_clamp

/-! ## The callers' steps and the session set-up

The one-run statement on the steps of the two callers (`callerSteps_joint_ok`), the extracted code
as an instance of the model with fallible primitives (`code_requirements`, `code_derive_spec`,
`code_same_delta`), the lift that relates a computation of extracted code that may fault to a
model (`refines_step`, `refines_draw`, `refines_bind`, `refines_event`), the refinement of the
model's steps and honest run by the code's (`aliceStep_refines` to
`callerJointKeyAgreement_extracted`), and the session set-up that follows the handshake
(`callerSteps_setup_eq` to `sessionSetup_completion`). `InitialStateContract` is the assumption on
`spqr::initial_state` that `sessionSetup_completion` takes as a hypothesis. The proofs of
`callerSteps_joint_ok`, `callerRun_noFault`, `aliceStep_refines`, `aliceStep_refines_dist`,
`bobStep_refines`, `callerCompletion_extracted`, `callerJointKeyAgreement_extracted`,
`code_requirements`, `code_derive_spec`, `code_same_delta`, `refines_step`, `refines_draw`,
`refines_bind` and `refines_event` are complete. The proofs of the other theorems listed above are
deferred. The proofs of `callerCompletion_extracted` and `callerJointKeyAgreement_extracted` use
`callerRun_refines`, so their closures, and the closure of the headline theorem
`pqxdh_correct_extracted`, which combines them, also carry the stub marker. -/

section CallerSteps

open OracleSpec OracleComp
open Aeneas Aeneas.Std
open libsignal_protocol
open scoped ENNReal

recall Protocols.PQXDH.CallerM.run_bind_ok {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (a : α) (hx : (ExceptT.run x) s = .ok (.ok a, s₁)) :
    (ExceptT.run (x >>= f)) s = (ExceptT.run (f a)) s₁

/--
info: 'Protocols.PQXDH.CallerM.run_bind_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_bind_ok

recall Protocols.PQXDH.CallerM.run_liftM {σ α : Type} (x : Result α) (a : α) (hx : x = .ok a)
    (s : σ) :
    (ExceptT.run (liftM x : CallerM σ α)) s = .ok (.ok a, s)

/--
info: 'Protocols.PQXDH.CallerM.run_liftM' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_liftM

recall Protocols.PQXDH.CallerM.run_liftExcept_ok {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run
        (liftExcept (Except.ok a : Except error.SignalProtocolError α) : CallerM σ α)) s =
      .ok (.ok a, s)

/--
info: 'Protocols.PQXDH.CallerM.run_liftExcept_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_liftExcept_ok

recall Protocols.PQXDH.CallerM.run_updateFromCall {σ α : Type}
    (f : σ → Result (Answer α × σ)) (s s' : σ) (a : α) (h : f s = .ok (.Ok a, s')) :
    (ExceptT.run (updateFromCall f)) s = .ok (.ok a, s')

/--
info: 'Protocols.PQXDH.CallerM.run_updateFromCall' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_updateFromCall

recall Protocols.PQXDH.CallerM.run_get {σ : Type} (s : σ) :
    (ExceptT.run (get : CallerM σ σ)) s = .ok (.ok s, s)

/--
info: 'Protocols.PQXDH.CallerM.run_get' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_get

recall Protocols.PQXDH.CallerM.run_pure {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run (pure a : CallerM σ α)) s = .ok (.ok a, s)

/--
info: 'Protocols.PQXDH.CallerM.run_pure' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.CallerM.run_pure

recall Protocols.PQXDH.aliceStep_ok {Rand : Type} (E : EntryPoints Rand)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress)
    (ikp : IdKeyPair) (B : state.bundle.PreKeyBundle) (R r₁ r' : Rand) (ekA : ECKeyPair)
    (b : Bool) (ag : InitiatorAgreement)
    (hver : session_core.verify_bundle_signatures B.identity_key B = .ok (.Ok ()))
    (hgen : curve.KeyPair.generate rng crng R = .ok (ekA, r₁))
    (hacct : identity_key.IdentityKey.is_same_account ikp.identity_key addrA B.identity_key
      addrB = .ok b)
    (hinit : E.initiate rng crng
      { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
        their_identity_key := B.identity_key
        their_signed_pre_key := B.ec_signed_pre_key.public_key
        their_one_time_pre_key := B.pre_key_public
        their_ratchet_key := B.ec_signed_pre_key.public_key
        their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b } r₁ =
      .ok (.Ok ag, r')) :
    aliceStep E rng crng addrA addrB (.Ok true) (.Ok ikp) (.Ok none) B R =
      .ok (.ok ⟨ekA, r₁,
        { our_identity_key_pair := ikp, our_ephemeral_key_pair := ekA
          their_identity_key := B.identity_key
          their_signed_pre_key := B.ec_signed_pre_key.public_key
          their_one_time_pre_key := B.pre_key_public
          their_ratchet_key := B.ec_signed_pre_key.public_key
          their_kyber_pre_key := B.kyber_pre_key.public_key, self_session := b },
        ag, r'⟩, r')

/--
info: 'Protocols.PQXDH.aliceStep_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_ok

recall Protocols.PQXDH.bobStep_ok {Rand : Type} (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (ikp : IdKeyPair) (spk : ECKeyPair) (kp : PQKeyPair) (opk : Option ECKeyPair)
    (payload : protocol.KyberPayload) (b : Bool) (hk : HandshakeKeys)
    (hreuse : session_core.reuse_matching_session m record = .ok (.Ok false, record))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hspk : S.signedPreKey m.signed_pre_key_id = .Ok spk)
    (hpay : m.kyber_payload = some payload)
    (hkp : S.kyberPreKey payload.pre_key_id = .Ok kp)
    (hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s)
    (hopk : m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opk)
    (hik : S.identityKeyPair = .Ok ikp)
    (hacct : identity_key.IdentityKey.is_same_account ikp.identity_key addrB m.identity_key
      addrA = .ok b)
    (hacc : E.accept
      { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
        our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
        their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
        their_kyber_ciphertext := payload.ciphertext, self_session := b } = .ok (.Ok hk)) :
    bobStep E addrA addrB (.Ok true) S m record =
      .ok (.ok (some ⟨
        { our_identity_key_pair := ikp, our_signed_pre_key_pair := spk
          our_one_time_pre_key_pair := opk, our_kyber_pre_key_pair := kp
          their_identity_key := m.identity_key, their_ephemeral_key := m.base_key
          their_kyber_ciphertext := payload.ciphertext, self_session := b }, hk⟩), record)

/--
info: 'Protocols.PQXDH.bobStep_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bobStep_ok

recall Protocols.PQXDH.callerSteps_joint_ok
    {Rand : Type} (hC : CoreContracts) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (hSigRng : RngTotal rng.rand_core_1RngCoreInst Dom)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hpq : PQKeyPairShape pqpkB)
    (hσ₁ : ∃ (s : Slice U8) (r r' : Rand),
      libsignal_core.curve.PublicKey.serialize c.spkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : Rand),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pqpkB.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature crng rng c.ikB.private_key s r = .ok (.Ok σ₂, r'))
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION) (hR : Dom R)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    ∃ (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
      (ss ss' : Slice U8),
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a) ∧
      curve.KeyPair.generate rng crng R = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate crng pqpkB.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pqpkB.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      state.session.SessionRecord.new_fresh = .ok fresh ∧
      bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
          (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
          (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
          fresh = .ok (some b) ∧
      b.keys.chain_key.index = 0#u32 ∧
      (ss' = ss →
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys)

/--
info: 'Protocols.PQXDH.callerSteps_joint_ok' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerSteps_joint_ok

recall Protocols.PQXDH.code_requirements
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    let o := codeOps P
    Protocols.Models.PQXDHGen.PqKeysShape o (fun k => PQKeyPairShape ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AliceDrawValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) ∧
    Protocols.Models.PQXDHGen.SignValid o (fun k => ECKeyPairValid ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.AgreeSymm o (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.PubCanonical o (fun k => ECKeyPairValid ⟨k.1, k.2⟩) ∧
    Protocols.Models.PQXDHGen.DecapsReturns o (fun k => PQKeyPairShape ⟨k.1, k.2⟩)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val)
      (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.DeriveReturns o (fun s => s.length = 32) ∧
    Protocols.Models.PQXDHGen.FreshNoReuse o

/--
info: 'Protocols.PQXDH.code_requirements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.code_requirements

recall Protocols.PQXDH.code_derive_spec
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    Protocols.Models.PQXDHGen.DeriveSpec (codeOps P) (κ := Key)
      (fun k => Aeneas.Std.Array.to_slice k) (kdfSpec H)

/--
info: 'Protocols.PQXDH.code_derive_spec' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.code_derive_spec

recall Protocols.PQXDH.code_same_delta
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (δ : ℝ≥0∞)
    (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    Protocols.Models.PQXDHGen.KemDeltaCorrect (codeOps P) δ

/--
info: 'Protocols.PQXDH.code_same_delta' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.code_same_delta

recall Protocols.Realization.refines_step {α β : Type} (x : Result α) (R : α → β → Prop) (b : β)
    (h : FaultsOr x R b) : Refines (liftResult x) R (pure b)

/--
info: 'Protocols.Realization.refines_step' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.refines_step

recall Protocols.Realization.refines_draw {α β : Type} (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => b = f a) (f <$> x)

/--
info: 'Protocols.Realization.refines_draw' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.refines_draw

recall Protocols.Realization.refines_bind {α β γ η : Type} (x : RustOracleComp unifSpec α)
    (R : α → β → Prop) (y : ProbComp β) (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop)
    (l : β → ProbComp η) (hx : Refines x R y)
    (hk : ∀ a b, R a b → Refines (k a) S (l b)) :
    Refines (x >>= k) S (y >>= l)

/--
info: 'Protocols.Realization.refines_bind' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.refines_bind

recall Protocols.Realization.refines_event {α β : Type} (x : RustOracleComp unifSpec α)
    (R : α → β → Prop) (y : ProbComp β) (h : Refines x R y) (p : α → Prop) (q : β → Prop)
    (hpq : ∀ a b, R a b → (p a ↔ q b)) :
    letI : MeasurableSpace α := ⊤
    (Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b]) ∧
    (Pr{let b ← y}[q b] ≤ Pr{let a ← x}[p a] + rustRuntime.prFail x)

/--
info: 'Protocols.Realization.refines_event' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.Realization.refines_event

recall Protocols.PQXDH.aliceStep_refines
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) :
    let x := aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
      addrA addrB trusted ikpA stored B R
    let pk := B.kyber_pre_key.public_key
    let z := codeAliceDraw P pk R
    FaultsOr x (ExitRel aliceRep (stateAt P pk R))
      (Protocols.Models.PQXDHGen.aliceStep (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B) z.1 z.2) ∧
    ∀ a s, x = .ok (.ok a, s) →
      a.ekA = a.params.our_ephemeral_key_pair ∧
      a.r₁ = stateAt P pk R .generated ∧ a.r' = s

/--
info: 'Protocols.PQXDH.aliceStep_refines' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_refines

recall Protocols.PQXDH.aliceStep_refines_dist
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) :
    Refines
      (do
        let r ← (liftM P.coins : RustOracleComp unifSpec Rand)
        liftResult (aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst
          addrA addrB trusted ikpA stored B r))
      (fun v w => v.1.map aliceRep = w)
      (Protocols.Models.PQXDHGen.aliceStepDraw (codeOps P) addrA addrB (answerExcept trusted)
        ((answerExcept ikpA).map idRep) (answerExcept stored) (bundleRep B))

/--
info: 'Protocols.PQXDH.aliceStep_refines_dist' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.aliceStep_refines_dist

recall Protocols.PQXDH.bobStep_refines
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord) :
    FaultsOr (bobStep (EntryPoints.extracted : EntryPoints Rand)
        addrA addrB trusted S m record)
      (fun v w => (v.1.map (Option.map bobRep), v.2) = w)
      (Protocols.Models.PQXDHGen.bobStep (codeOps P) addrA addrB (answerExcept trusted)
        (storesRep S) (wireRep m) record)

/--
info: 'Protocols.PQXDH.bobStep_refines' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bobStep_refines

recall Protocols.PQXDH.callerRun_refines
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs) :
    Refines (callerRun P EntryPoints.extracted c)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c))

/--
info: 'Protocols.PQXDH.callerRun_refines' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerRun_refines

recall Protocols.PQXDH.callerRun_noFault
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    rustRuntime.prFail (callerRun P EntryPoints.extracted c) = 0

/--
info: 'Protocols.PQXDH.callerRun_noFault' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerRun_noFault

recall Protocols.PQXDH.callerCompletion_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.extracted c) {true} = 1

/--
info: 'Protocols.PQXDH.callerCompletion_extracted' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerCompletion_extracted

recall Protocols.PQXDH.callerJointKeyAgreement_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c) {true}

/--
info: 'Protocols.PQXDH.callerJointKeyAgreement_extracted' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerJointKeyAgreement_extracted

/-! ### Correctness of PQXDH on the extracted callers' steps -/

recall Protocols.PQXDH.pqxdh_correct_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist (callerCompletionExp P EntryPoints.extracted c) {true} = 1 ∧
      1 - δ ≤ rustRuntime.evalDist (callerJointKeyExp P EntryPoints.extracted c) {true}

/--
info: 'Protocols.PQXDH.pqxdh_correct_extracted' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.pqxdh_correct_extracted

recall Protocols.PQXDH.callerSteps_setup_eq
    {Rand : Type} (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
    (ha : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R = .ok (some a))
    (hf : state.session.SessionRecord.new_fresh = .ok fresh)
    (hb : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) pqpkB)
      (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
      fresh = .ok (some b)) :
    session_core.start_initiator_session rng crng c.addrA c.addrB (identityKeyOf c.ikB)
        (identityKeyPairOf c.ikA) a.ekA c.spkB.public_key pqpkB.public_key
        (honestBundle c pqpkB σ₁ σ₂) a.r₁ =
      ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
        a.agreement.keys.chain_key a.agreement.keys.pqr_key a.agreement.kyber_ciphertext a.r' ∧
    session_core.start_responder_session
        (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
        c.addrA c.addrB (identityKeyPairOf c.ikB) c.spkB c.opkB pqpkB a.agreement.kyber_ciphertext =
      ratchet.initialize_recipient_session b.params c.spkB b.keys.root_key b.keys.chain_key
        b.keys.pqr_key

/--
info: 'Protocols.PQXDH.callerSteps_setup_eq' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerSteps_setup_eq

recall Protocols.PQXDH.callerSteps_setup_eq_all
    {Rand : Type} :
    (∀ (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
      (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
      (B : state.bundle.PreKeyBundle) (R : Rand) (a : AliceView Rand) (s : Rand),
      aliceStep EntryPoints.extracted rng crng addrA addrB trusted ikpA stored B R =
        .ok (.ok a, s) →
      ∃ ik, ikpA = .Ok ik ∧
        session_core.start_initiator_session rng crng addrA addrB B.identity_key ik a.ekA
            B.ec_signed_pre_key.public_key B.kyber_pre_key.public_key B a.r₁ =
          ratchet.initialize_initiator_session rng crng a.params a.agreement.keys.root_key
            a.agreement.keys.chain_key a.agreement.keys.pqr_key
            a.agreement.kyber_ciphertext a.r') ∧
    (∀ (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
      (S : BobStores) (m : protocol.PreKeySignalMessage)
      (record : state.session.SessionRecord) (b : BobView) (rec' : state.session.SessionRecord),
      bobStep (EntryPoints.extracted : EntryPoints Rand) addrA addrB trusted S m record =
        .ok (.ok (some b), rec') →
      ∃ ik sp op kp payload,
        S.identityKeyPair = .Ok ik ∧ S.signedPreKey m.signed_pre_key_id = .Ok sp ∧
        m.kyber_payload = some payload ∧ S.kyberPreKey payload.pre_key_id = .Ok kp ∧
        m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok op ∧
        session_core.start_responder_session m addrA addrB ik sp op kp payload.ciphertext =
          ratchet.initialize_recipient_session b.params sp b.keys.root_key b.keys.chain_key
            b.keys.pqr_key)

/--
info: 'Protocols.PQXDH.callerSteps_setup_eq_all' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 curve.PrivateKey.calculate_agreement,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.callerSteps_setup_eq_all

recall Protocols.PQXDH.InitialStateContract : Prop :=
  ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
    ∃ v : alloc.vec.Vec U8, spqr.initial_state p = .ok (.Ok v)

/--
info: 'Protocols.PQXDH.InitialStateContract' depends on axioms:
 [propext,
 Quot.sound,
 spqr.initial_state]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.InitialStateContract

recall Protocols.PQXDH.createChain_returns (hA : AgreementDerived) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (root : ratchet.keys.RootKey) (x y : ECKeyPair)
    (hx : ECKeyPairValid x) (hy : ECKeyPairValid y) :
    ∃ rk ck, ratchet.keys.RootKey.create_chain root y.public_key x.private_key =
      .ok (.Ok (rk, ck))

/--
info: 'Protocols.PQXDH.createChain_returns' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_agreement,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.createChain_returns

recall Protocols.PQXDH.sessionSetup_completion
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (hC : CoreContracts) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c) {true} = 1

/--
info: 'Protocols.PQXDH.sessionSetup_completion' depends on axioms:
 [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 spqr.initial_state,
 alloc.fmt.format,
 core.hint.must_use,
 curve.PrivateKey.calculate_agreement,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.is_torsion_free,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 prost.encoding.DecodeContext,
 prost.error.DecodeError,
 prost.error.EncodeError,
 uuid.error.Error,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 I32.Insts.SubtleConstantTimeEq.ct_eq,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.advance,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.chunk,
 Shared0SliceU8.Insts.BytesBufBuf_implBuf.remaining,
 Str.Insts.AllocBorrowToOwnedString.to_owned,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 core.result.Result.ok,
 core.slice.Slice.split_first,
 core.slice.Slice.split_first_chunk,
 core.str.Str.as_bytes,
 core.str.Str.len,
 core.str.Str.split_at,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 kem.Public.Insts.Libsignal_protocolKemKeyKind.key_length,
 kem.Secret.Insts.Libsignal_protocolKemKeyKind.key_length,
 prost.message.Message.decode.external,
 prost.message.Message.encode.external,
 prost.message.Message.encode_to_vec.external,
 spqr.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate,
 kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.clear,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encode_raw,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.encoded_len,
 proto.storage.SessionStructure.Insts.ProstMessageMessage.merge_field,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.sessionSetup_completion

end CallerSteps

/-! ## Score convention

Under the `ProbComp` runtime, the guess-form UAKE advantage is half the real-versus-random
advantage. No statement above uses `distAdvantage`. -/

recall AKE.UAKE.advantage_eq_distAdvantage_div_two {K UK TK W : Type} [SampleableType K]
    [DecidableEq W] {proto : AKE.UAKE.Scheme ProbComp K UK TK W} (A : AKE.UAKE.Adversary proto) :
    AKE.UAKE.advantage ProbCompRuntime.probComp A =
      AKE.UAKE.distAdvantage ProbCompRuntime.probComp A / 2

/--
info: 'AKE.UAKE.advantage_eq_distAdvantage_div_two' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AKE.UAKE.advantage_eq_distAdvantage_div_two

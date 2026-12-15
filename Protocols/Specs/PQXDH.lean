/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Agreement
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Correctness.Full
import Protocols.PQXDH.Correctness.Refinement
import Protocols.PQXDH.Kdf
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.Security
import Protocols.PQXDH.Torsion
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.X25519
import Protocols.Specs.AxiomSets
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.DistAdvantage

/-!
# Spec summary: the Full realization of PQXDH

This file freezes the headline statements of the Full realization. Each theorem is restated with
`recall`, which checks that the restatement is definitionally equal to the declared statement.
Each theorem and central definition also has a check on the constants it depends on, a
`#guard_msgs` check on `#print axioms` or a `guard_axioms` check against a named set of
`Protocols/Specs/AxiomSets.lean`. The build fails if a statement or its trust changes. A reader can
check the statements here, together with the definitions they mention, without reading the proofs.

The dependencies of a statement are the opaque leaves of the extracted code that its definitions
mention (for example `curve.PrivateKey.calculate_signature`), and the stub marker when the proof, or
a proof it uses, is a stub. In this file the security statements and `fullExp_noLostMass` carry
the marker, and their corollaries inherit it. `Protocols/LEDGER.md` lists these security
placeholders apart from the admitted hops of the abstract model.
`pqxdh_keyAgreement_correct_extracted` and its two component theorems do not carry it.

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

The callers' steps and the honest run take Bob's stores as prekey records, which his step decodes
with the extracted `key_pair`. The section "The callers' steps and the session set-up" recalls their
statements, and the section "Prekey records in Bob's stores" recalls the two clamping invariants
`generate_clamped` and `deserialize_clamped`, the records of Bob's stores, the experiments that run
on them and the witness of the records that the honest run builds. Their closures carry no stub
marker. The fixtures of these steps are in `ProtocolsTest/PQXDH/RecordFixtures.lean`.

The section "The first message on the extracted callers' steps" recalls
`callerFirstMessageSent_extracted`, on the sender's run of the first message, and `callerRun_ad`,
on the associated data of the honest run with prekey records in Bob's stores. Their closures carry
no stub marker. The helpers `honest_initiate_ok`, `callerAliceSteps_ok` and
`code_alice_requirements`, which the sender's proof takes from Alice's path, are recalled with the
honest run, the callers' steps and the requirements of the instance. The fixtures of the two runs
of the first message are in `ProtocolsTest/PQXDH/FirstMessageFixtures.lean`.

The section "The Kyber1024 wrappers and the account check from contracts on their dependencies"
recalls the proofs of `KyberEncapsBadLength`, `KyberEncapsBackend` and `KyberDecaps` from the
contracts on `libcrux-ml-kem`, the invariant rule `encapsulate_loop_inv` of the randomness loop of
encapsulation, `decapsulate_of_exported` and `isSameAccount_returns`.
`pqxdh_keyAgreement_correct_extracted` and `sessionSetup_returnsSessions` take those contracts,
`UuidTryParseTotal` and `AddressFitsInMemory` for both addresses, where the statements of the
callers' steps take `KyberEncapsBackend`, `KyberDecaps` and the return of the account check. In
the same way they take the four contracts on curve25519-dalek and x25519-dalek
(`ClampIntegerContract`, `X25519SecretContract`, `X25519AgreementContract`,
`EdwardsTorsionContract`), where the callers' steps take `AgreementDerived`, `DerivedCanonical` and
`GenerateTotal`. The sections "Contracts on curve25519-dalek and x25519-dalek, and `GenerateTotal`",
"Key agreement from the contracts on x25519-dalek" and "The torsion check and canonical keys from
the contracts on curve25519-dalek" recall the three proofs. The RFC 7748 test vectors on the
extracted curve25519 code are in `ProtocolsTest/PQXDH/X25519Vectors.lean`, and the four checks of
`montgomeryToEdwards` are in `Protocols/PQXDH/EdwardsMap.lean`.
`ProtocolsTest/PQXDH/PremiseFixtures.lean` checks `str::to_owned`, the premise
`AddressFitsInMemory` and the extracted Kyber wrappers.

`pqxdh_correct_extracted`, on the delivery of the first message after that honest run, is in
`Protocols/Specs/PQXDH/Correctness.lean`, with its delivery run `callerFirstMessageRun`, its event
`callerFirstMessageExp` and a list of its hypotheses.
-/

open Protocols.PQXDH Protocols.Realization
open Protocols.AxiomSets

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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
#print axioms Protocols.PQXDH.fullExp_noLostMass

/-! ## Correctness -/

recall Protocols.PQXDH.coreReturnsKeys_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (hasOPK : Bool) (hC : CoreContracts)
    (H : libsignal_protocol.crypto.HmacSha256) (hH : libsignal_protocol.crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) (Dom : Rand → Prop)
    (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom) (hCoins : ∀ r ∈ support P.coins, Dom r)
    : rustRuntime.evalDist (coreReturnsKeysExp P EntryPoints.extracted hasOPK) {true} = 1

/--
info: 'Protocols.PQXDH.coreReturnsKeys_extracted' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.coreReturnsKeys_extracted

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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptCanonical

/--
info: 'Protocols.PQXDH.acceptDh1' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh1

/--
info: 'Protocols.PQXDH.acceptDh2' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh2

/--
info: 'Protocols.PQXDH.acceptDh3' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh3

/--
info: 'Protocols.PQXDH.acceptDh4' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDh4

/--
info: 'Protocols.PQXDH.acceptDecaps' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.acceptDecaps

/--
info: 'Protocols.PQXDH.AcceptAgreements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.AcceptAgreements

/--
info: 'Protocols.PQXDH.initiateDh1' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh1

/--
info: 'Protocols.PQXDH.initiateDh2' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh2

/--
info: 'Protocols.PQXDH.initiateDh3' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh3

/--
info: 'Protocols.PQXDH.initiateDh4' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateDh4

/--
info: 'Protocols.PQXDH.initiateEncaps' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.initiateEncaps

/--
info: 'Protocols.PQXDH.InitiateAgreements' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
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
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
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
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hEncB : KyberEncapsBackend) (hDecB : KyberDecaps) (H : crypto.HmacSha256)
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
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.honest_run_ok

recall Protocols.PQXDH.honest_initiate_ok
    (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H) {Rand : Type}
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (ikA ikB spkB ekA : ECKeyPair)
    (opkB : Option ECKeyPair) (pqpkB : PQKeyPair) (r : Rand)
    (hikA : ECKeyPairValid ikA) (hikB : ECKeyPairValid ikB) (hspkB : ECKeyPairValid spkB)
    (hekA : ECKeyPairValid ekA) (hopkB : ∀ kp ∈ opkB, ECKeyPairValid kp)
    (hpq : PQKeyPairShape pqpkB) (hr : Dom r) :
    ∃ (ss ct : Slice U8) (r' : Rand) (hkA : HandshakeKeys),
      kem.KeyPublic.encapsulate crng pqpkB.public_key r = .ok (.Ok (ss, ct), r') ∧
      pqxdh.pqxdh_initiate rng crng
          { our_identity_key_pair := identityKeyPairOf ikA
            our_ephemeral_key_pair := ekA
            their_identity_key := identityKeyOf ikB
            their_signed_pre_key := spkB.public_key
            their_one_time_pre_key := opkB.map (·.public_key)
            their_ratchet_key := spkB.public_key
            their_kyber_pre_key := pqpkB.public_key
            self_session := false } r =
        .ok (.Ok { keys := hkA, kyber_ciphertext := ct }, r')

guard_axioms Protocols.PQXDH.honest_initiate_ok = honestInitiateAxioms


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

guard_axioms Protocols.Realization.noError_pure = propextQuotSound

recall Protocols.Realization.noError_liftResult
    {α : Type} (x : Aeneas.Std.Result α) (a : α) (h : x = .ok a)
    : ∀ e, Except.error e ∉ support (liftResult x : RustOracleComp unifSpec α).run

guard_axioms Protocols.Realization.noError_liftResult = standardAxioms

recall Protocols.Realization.noError_liftM
    {α : Type} (p : ProbComp α)
    : ∀ e, Except.error e ∉ support (liftM p : RustOracleComp unifSpec α).run

guard_axioms Protocols.Realization.noError_liftM = propextQuotSound

recall Protocols.Realization.noError_bind
    {α β : Type} (x : RustOracleComp unifSpec α) (f : α → RustOracleComp unifSpec β)
    (hx : ∀ e, Except.error e ∉ support x.run)
    (hf : ∀ a ∈ support x, ∀ e, Except.error e ∉ support (f a).run)
    : ∀ e, Except.error e ∉ support (x >>= f).run

guard_axioms Protocols.Realization.noError_bind = propextQuotSound

recall Protocols.Realization.prFail_eq_zero_of_noError
    {α : Type} [MeasurableSpace α] (mx : RustOracleComp unifSpec α)
    (h : ∀ e, Except.error e ∉ support mx.run)
    : rustRuntime.prFail mx = 0

guard_axioms Protocols.Realization.prFail_eq_zero_of_noError = standardAxioms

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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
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
 core.num.nonzero.NonZero]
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberKem

/--
info: 'Protocols.PQXDH.KyberDeltaCorrect' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberDeltaCorrect

/--
info: 'Protocols.PQXDH.kyberKemAfterGenerate' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
#print axioms Protocols.PQXDH.fullPartnering

/--
info: 'Protocols.PQXDH.fullExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
#print axioms Protocols.PQXDH.fullExp

/--
info: 'Protocols.PQXDH.fullAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 crypto.hkdf_sha256,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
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
#print axioms Protocols.PQXDH.fullAdvantage

/--
info: 'Protocols.PQXDH.CoreContracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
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
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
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
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.KyberBridge

/--
info: 'Protocols.PQXDH.jointSigAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve.PrivateKey.calculate_signature,
 curve.PublicKey.verify_signature_for_multipart_message,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.jointSigAdvantage

/--
info: 'Protocols.PQXDH.pqxdhODHAdvantage' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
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
info: 'Protocols.PQXDH.coreReturnsKeysExp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.coreReturnsKeysExp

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

/-! ## Contracts on curve25519-dalek and x25519-dalek, and `GenerateTotal`

The contracts read and write the 32-byte arrays of the extracted code as byte strings of the fork's
`Curve25519` library with `bytes32` and `ofBytes32`, byte `i` to byte `i`, and state the
conversion of curve25519-dalek's `to_edwards` with `montgomeryToEdwards`. -/

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.bytes32 (a : Array U8 32#usize) : Vector UInt8 32 :=
  Vector.ofFn fun i => UInt8.ofNat (a.val[i.val]'(by simp)).val

/--
info: 'Protocols.PQXDH.bytes32' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bytes32

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.ofBytes32 (v : Vector UInt8 32) : Array U8 32#usize :=
  Array.from (List.ofFn fun i : Fin 32 => (⟨BitVec.ofNat 8 (v[i]).toNat⟩ : U8)) (by simp)

/--
info: 'Protocols.PQXDH.ofBytes32' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ofBytes32

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.bytes32_get (a : Array U8 32#usize) (i : Fin 32) :
    ((bytes32 a)[i]).toNat = (a.val[i.val]'(by simp)).val

/--
info: 'Protocols.PQXDH.bytes32_get' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bytes32_get

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.ofBytes32_get (v : Vector UInt8 32) (i : Fin 32) :
    ((ofBytes32 v).val[i.val]'(by simp)).val = (v[i]).toNat

/--
info: 'Protocols.PQXDH.ofBytes32_get' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ofBytes32_get

recall Protocols.PQXDH.bytes32_ofBytes32 (v : Vector UInt8 32) : bytes32 (ofBytes32 v) = v

/--
info: 'Protocols.PQXDH.bytes32_ofBytes32' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.bytes32_ofBytes32

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.ofBytes32_bytes32 (a : Array U8 32#usize) : ofBytes32 (bytes32 a) = a

/--
info: 'Protocols.PQXDH.ofBytes32_bytes32' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ofBytes32_bytes32

recall Protocols.PQXDH.ofBytes32_injective : Function.Injective ofBytes32

/--
info: 'Protocols.PQXDH.ofBytes32_injective' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ofBytes32_injective

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.ofBytes32_encodeUCoordinate_zero :
    ofBytes32 (curve25519.encodeUCoordinate 0) = Array.repeat 32#usize 0#u8

/--
info: 'Protocols.PQXDH.ofBytes32_encodeUCoordinate_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ofBytes32_encodeUCoordinate_zero

open Aeneas Aeneas.Std in
recall Protocols.PQXDH.decodeLittleEndian_bytes32 (k : Array U8 32#usize) :
    curve25519.decodeLittleEndian (bytes32 k) =
      ∑ i : Fin 32, (k.val[i.val]'(by simp)).val * 256 ^ i.val

/--
info: 'Protocols.PQXDH.decodeLittleEndian_bytes32' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.decodeLittleEndian_bytes32

recall Protocols.PQXDH.montgomeryToEdwards (u : Vector UInt8 32) (sign : ℕ) :
    Option curve25519.edwards.Point :=
  let x := curve25519.decodeUCoordinate u
  if x = -1 then none
  else curve25519.decodeLenientNat (curve25519.encodeU ((x - 1) / (x + 1)) + 2 ^ 255 * (sign % 2))

/--
info: 'Protocols.PQXDH.montgomeryToEdwards' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards


open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.ClampIntegerContract : Prop :=
  ∀ b : Array U8 32#usize, curve25519_dalek.scalar.clamp_integer b =
    .ok (ofBytes32 (curve25519.encodeLittleEndian 32 (curve25519.decodeScalar25519 (bytes32 b))))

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
  ∀ s : x25519_dalek.x25519.StaticSecret, ∃ x pk,
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x ∧
    x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
    x25519_dalek.x25519.PublicKey.as_bytes pk =
      .ok (ofBytes32 (curve25519.X25519 (bytes32 x) (curve25519.encodeUCoordinate 9)))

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

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.X25519AgreementContract : Prop :=
  (∀ b : Array U8 32#usize, ∃ pk,
    x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from b = .ok pk ∧
    x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b) ∧
  ∀ (s : x25519_dalek.x25519.StaticSecret) (pk : x25519_dalek.x25519.PublicKey)
    (x b : Array U8 32#usize),
    x25519_dalek.x25519.StaticSecret.to_bytes s = .ok x →
    x25519_dalek.x25519.PublicKey.as_bytes pk = .ok b →
    ∃ ss, x25519_dalek.x25519.StaticSecret.diffie_hellman s pk = .ok ss ∧
      x25519_dalek.x25519.SharedSecret.as_bytes ss =
        .ok (ofBytes32 (curve25519.X25519 (bytes32 x) (bytes32 b)))

/--
info: 'Protocols.PQXDH.X25519AgreementContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.X25519AgreementContract

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.EdwardsTorsionContract : Prop :=
  ∃ σ : curve25519_dalek.edwards.EdwardsPoint → curve25519.edwards.Point,
    (∀ (m : libsignal_core.curve25519_dalek.montgomery.MontgomeryPoint) (sign : U8), ∃ o,
      curve25519_dalek.montgomery.MontgomeryPoint.to_edwards m sign = .ok o ∧
      o.map σ = montgomeryToEdwards (bytes32 m) sign.val) ∧
    ∀ P, ∃ b, curve25519_dalek.edwards.EdwardsPoint.is_torsion_free P = .ok b ∧
      (b = true ↔ curve25519.L • σ P = 0)

/--
info: 'Protocols.PQXDH.EdwardsTorsionContract' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.EdwardsTorsionContract

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.ClampIntegerContract.idem (h : ClampIntegerContract)
    (b : Array U8 32#usize) :
    ∃ c, curve25519_dalek.scalar.clamp_integer b = .ok c ∧
      curve25519_dalek.scalar.clamp_integer c = .ok c

/--
info: 'Protocols.PQXDH.ClampIntegerContract.idem' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.ClampIntegerContract.idem

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.X25519SecretContract.derive_total (h : X25519SecretContract)
    (s : x25519_dalek.x25519.StaticSecret) : ∃ pk a,
      x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from s = .ok pk ∧
      x25519_dalek.x25519.PublicKey.as_bytes pk = .ok a

/--
info: 'Protocols.PQXDH.X25519SecretContract.derive_total' depends on axioms:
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
#print axioms Protocols.PQXDH.X25519SecretContract.derive_total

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

/-! ## The Kyber1024 wrappers and the account check from contracts on their dependencies

The extracted `encapsulate` and `decapsulate` of `kem::kyber1024::Parameters` satisfy the wrapper
statements `KyberEncapsBadLength`, `KyberEncapsBackend` and `KyberDecaps` under the contracts on
`libcrux-ml-kem` of `Protocols/PQXDH/Contracts.lean`, and `IdentityKey::is_same_account` returns
under `UuidTryParseTotal` on addresses that satisfy `AddressFitsInMemory`. The correctness theorems
`pqxdh_keyAgreement_correct_extracted`, `pqxdh_correct_extracted` and
`sessionSetup_returnsSessions` use these four results. `decapsulate_of_exported` takes the round
trip `LibcruxCiphertextRoundTrip`, which no correctness theorem takes. -/

section KyberWrappers

open Aeneas Aeneas.Std Result libsignal_protocol

recall Protocols.PQXDH.kyberEncapsBadLength_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom) :
    KyberEncapsBadLength

/--
info: 'Protocols.PQXDH.kyberEncapsBadLength_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberEncapsBadLength_of_libcrux

recall Protocols.PQXDH.encapsulate_loop_inv {R : Type} (crng : rand_core_1.CryptoRng R)
    (e : Usize) (he : e.val ≤ 32) (I : Nat → R → Array U8 32#usize → Prop)
    (hstep : ∀ (i : Usize) (r : R) (a : Array U8 32#usize), i.val < e.val → I i.val r a →
      crng.RngCoreInst.next_u32 r ⦃ x r' => I (i.val + 1) r' (a.set i (UScalar.cast .U8 x)) ⦄)
    (s : Usize) (r : R) (a : Array U8 32#usize) (hs : s.val ≤ e.val) (hI : I s.val r a) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop crng
      { start := s, «end» := e } r a ⦃ r' a' => I e.val r' a' ⦄

guard_axioms Protocols.PQXDH.encapsulate_loop_inv = standardAxioms

recall Protocols.PQXDH.kyberEncapsBackend_of_libcrux (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEnc : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef) : KyberEncapsBackend

/--
info: 'Protocols.PQXDH.kyberEncapsBackend_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberEncapsBackend_of_libcrux

recall Protocols.PQXDH.kyberDecaps_of_libcrux (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hDec : LibcruxKyberDecapsTotal) : KyberDecaps

/--
info: 'Protocols.PQXDH.kyberDecaps_of_libcrux' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.kyberDecaps_of_libcrux

open libcrux_ml_kem.types in
recall Protocols.PQXDH.decapsulate_of_exported (hRT : LibcruxCiphertextRoundTrip)
    (sk : kem.KeyMaterial kem.Secret) (skv : MlKemPrivateKey 3168#usize)
    (hsk : MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
      3168#usize sk.data = .ok (.Ok skv))
    (ctv : MlKemCiphertext 1568#usize) (s : Slice U8)
    (hs : MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref ctv = .ok s)
    (ss : Array U8 32#usize)
    (hdec : libcrux_ml_kem.mlkem1024.kyber.decapsulate skv ctv = .ok ss) :
    ∃ out : Slice U8,
      kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.decapsulate sk s =
        .ok (.Ok out) ∧ out.val = ss.val

/--
info: 'Protocols.PQXDH.decapsulate_of_exported' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.decapsulate_of_exported

recall Protocols.PQXDH.isSameAccount_returns (hUuid : UuidTryParseTotal)
    (ik : identity_key.IdentityKey) (addr : libsignal_core.address.ProtocolAddress)
    (otherIk : identity_key.IdentityKey) (otherAddr : libsignal_core.address.ProtocolAddress)
    (hAddr : AddressFitsInMemory addr) (hOtherAddr : AddressFitsInMemory otherAddr) :
    ∃ b, identity_key.IdentityKey.is_same_account ik addr otherIk otherAddr = .ok b

/--
info: 'Protocols.PQXDH.isSameAccount_returns' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 uuid.error.Error,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 uuid.parser.Uuid.try_parse]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.isSameAccount_returns

end KyberWrappers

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

/-! ## Key agreement from the contracts on x25519-dalek

`AgreementDerived` and `AgreementTotal` proved from the contracts on curve25519-dalek's
`clamp_integer` and on x25519-dalek's `StaticSecret`, `PublicKey` and Diffie-Hellman agreement. The
dependencies are those calls; the torsion check is not among them. -/

recall Protocols.PQXDH.agreementDerived_of_contracts (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) : AgreementDerived

/--
info: 'Protocols.PQXDH.agreementDerived_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.agreementDerived_of_contracts

recall Protocols.PQXDH.agreementTotal_of_contracts (hClamp : ClampIntegerContract)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract) : AgreementTotal

/--
info: 'Protocols.PQXDH.agreementTotal_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.SharedSecret,
 x25519_dalek.x25519.StaticSecret,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.agreementTotal_of_contracts

/-! ## The torsion check and canonical keys from the contracts on curve25519-dalek

`montgomeryToEdwards` on an X25519 public key, four checks of it against published values, the range
check on bytes below `p`, and `TorsionFreeTotal` and `DerivedCanonical` proved from the contracts.
The `montgomeryToEdwards` facts and the range check depend on no call outside libsignal. -/

recall Protocols.PQXDH.u_ne_neg_one_of_ne_zero (Q : curve25519.montgomery.Point) (hQ : Q ≠ 0) :
    Q.u ≠ -1

/--
info: 'Protocols.PQXDH.u_ne_neg_one_of_ne_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.u_ne_neg_one_of_ne_zero

recall Protocols.PQXDH.montgomeryToEdwards_X25519_basepoint (k : Vector UInt8 32) :
    ∃ P, montgomeryToEdwards (curve25519.X25519 k (curve25519.encodeUCoordinate 9)) 0 = some P ∧
      curve25519.L • P = 0

/--
info: 'Protocols.PQXDH.montgomeryToEdwards_X25519_basepoint' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards_X25519_basepoint

recall Protocols.PQXDH.montgomeryToEdwards_nine :
    montgomeryToEdwards (curve25519.encodeUCoordinate 9) 0 = some curve25519.basepoint

/--
info: 'Protocols.PQXDH.montgomeryToEdwards_nine' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards_nine

recall Protocols.PQXDH.montgomeryToEdwards_zero :
    ∃ P, montgomeryToEdwards (curve25519.encodeUCoordinate 0) 0 = some P ∧ P.x = 0 ∧ P.y = -1 ∧
      curve25519.L • P ≠ 0

/--
info: 'Protocols.PQXDH.montgomeryToEdwards_zero' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards_zero

recall Protocols.PQXDH.montgomeryToEdwards_nine_sign_one :
    montgomeryToEdwards (curve25519.encodeUCoordinate 9) 1 = some (-curve25519.basepoint)

/--
info: 'Protocols.PQXDH.montgomeryToEdwards_nine_sign_one' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards_nine_sign_one

recall Protocols.PQXDH.montgomeryToEdwards_zero_sign_one :
    montgomeryToEdwards (curve25519.encodeUCoordinate 0) 1 =
      montgomeryToEdwards (curve25519.encodeUCoordinate 0) 0

/--
info: 'Protocols.PQXDH.montgomeryToEdwards_zero_sign_one' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.montgomeryToEdwards_zero_sign_one

open Aeneas Aeneas.Std Result in
recall Protocols.PQXDH.scalar_is_in_range_of_lt (k : Array U8 32#usize)
    (hk : curve25519.decodeLittleEndian (bytes32 k) < curve25519.p) :
    libsignal_core.curve.PublicKey.scalar_is_in_range { key := .DjbPublicKey k } = ok true

/--
info: 'Protocols.PQXDH.scalar_is_in_range_of_lt' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.scalar_is_in_range_of_lt

recall Protocols.PQXDH.derivedCanonical_of_contracts (hX : X25519SecretContract)
    (hT : EdwardsTorsionContract) : DerivedCanonical

/--
info: 'Protocols.PQXDH.derivedCanonical_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.scalar.clamp_integer,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.derivedCanonical_of_contracts

recall Protocols.PQXDH.torsionFreeTotal_of_contracts (hT : EdwardsTorsionContract) :
    TorsionFreeTotal

/--
info: 'Protocols.PQXDH.torsionFreeTotal_of_contracts' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.edwards.EdwardsPoint,
 curve25519_dalek.edwards.EdwardsPoint.is_torsion_free,
 curve25519_dalek.montgomery.MontgomeryPoint.to_edwards]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.torsionFreeTotal_of_contracts


/-! ## The callers' steps and the session set-up

The one-run statement on the steps of the two callers (`callerSteps_joint_ok`), the extracted code
as an instance of the model with fallible primitives (`code_requirements`, `code_derive_spec`,
`code_same_delta`), the lift that relates a computation of extracted code that may fault to a
model (`refines_step`, `refines_draw`, `refines_bind`, `refines_event`), the refinement of the
model's steps and honest run by the code's (`aliceStep_refines` to
`callerJointKeyAgreement_extracted`), and the session set-up that follows the handshake
(`callerSteps_setup_eq` to `sessionSetup_returnsSessions`). `InitialStateContract` is the assumption
on `spqr::initial_state` that `sessionSetup_returnsSessions` takes as a hypothesis. The proofs of
all the theorems listed above are complete. Bob's stores return prekey records, which his step
decodes with the extracted `key_pair`. The statements on the honest run take the timestamps `tsS`
and `tsK` of the signed and the Kyber prekey record, and the premises `hspkC` and `hopkC` that the
private keys of Bob's signed and one-time prekeys are clamped. The headline theorem
`pqxdh_keyAgreement_correct_extracted` combines `callerReturnsKeys_extracted` and
`callerJointKeyAgreement_extracted`, and its closure carries no stub marker. -/

section CallerSteps

open OracleSpec OracleComp
open Aeneas Aeneas.Std
open libsignal_protocol
open libsignal_protocol.state
open scoped ENNReal

recall Protocols.PQXDH.CallerM.run_bind_ok {σ α β : Type} (x : CallerM σ α) (f : α → CallerM σ β)
    (s s₁ : σ) (a : α) (hx : (ExceptT.run x) s = .ok (.ok a, s₁)) :
    (ExceptT.run (x >>= f)) s = (ExceptT.run (f a)) s₁

guard_axioms Protocols.PQXDH.CallerM.run_bind_ok = standardNonZeroAxioms

recall Protocols.PQXDH.CallerM.run_liftM {σ α : Type} (x : Result α) (a : α) (hx : x = .ok a)
    (s : σ) :
    (ExceptT.run (liftM x : CallerM σ α)) s = .ok (.ok a, s)

guard_axioms Protocols.PQXDH.CallerM.run_liftM = standardNonZeroAxioms

recall Protocols.PQXDH.CallerM.run_liftExcept_ok {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run
        (liftExcept (Except.ok a : Except error.SignalProtocolError α) : CallerM σ α)) s =
      .ok (.ok a, s)

guard_axioms Protocols.PQXDH.CallerM.run_liftExcept_ok = standardNonZeroAxioms

recall Protocols.PQXDH.CallerM.run_updateFromCall {σ α : Type}
    (f : σ → Result (Answer α × σ)) (s s' : σ) (a : α) (h : f s = .ok (.Ok a, s')) :
    (ExceptT.run (updateFromCall f)) s = .ok (.ok a, s')

guard_axioms Protocols.PQXDH.CallerM.run_updateFromCall = standardNonZeroAxioms

recall Protocols.PQXDH.CallerM.run_get {σ : Type} (s : σ) :
    (ExceptT.run (get : CallerM σ σ)) s = .ok (.ok s, s)

guard_axioms Protocols.PQXDH.CallerM.run_get = standardNonZeroAxioms

recall Protocols.PQXDH.CallerM.run_pure {σ α : Type} (a : α) (s : σ) :
    (ExceptT.run (pure a : CallerM σ α)) s = .ok (.ok a, s)

guard_axioms Protocols.PQXDH.CallerM.run_pure = standardNonZeroAxioms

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

guard_axioms Protocols.PQXDH.aliceStep_ok = aliceStepAxioms

recall Protocols.PQXDH.bobStep_ok
    {Rand : Type} (E : EntryPoints Rand) (addrA addrB : libsignal_core.address.ProtocolAddress)
    (S : BobStores) (m : protocol.PreKeySignalMessage)
    (record : state.session.SessionRecord)
    (ikp : IdKeyPair) (spk : ECKeyPair) (kp : PQKeyPair) (opk : Option ECKeyPair)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (payload : protocol.KyberPayload) (b : Bool) (hk : HandshakeKeys)
    (hreuse : session_core.reuse_matching_session m record = .ok (.Ok false, record))
    (hv : m.message_version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hspk : S.signedPreKey m.signed_pre_key_id = .Ok spr)
    (hdsp : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok spk))
    (hpay : m.kyber_payload = some payload)
    (hkp : S.kyberPreKey payload.pre_key_id = .Ok kpr)
    (hdkp : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok kp))
    (hs : ∃ s, Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "missing pq ciphertext") = .ok s)
    (hopk : m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opr)
    (hdop : (match (generalizing := false) opr, opk with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False))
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

guard_axioms Protocols.PQXDH.bobStep_ok = recordBobStepAxioms

recall Protocols.PQXDH.callerSteps_joint_ok
    {Rand : Type} (hAgree : AgreementDerived) (hCanon : DerivedCanonical)
    (hEncB : KyberEncapsBackend) (hDecB : KyberDecaps) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand) (Dom : Rand → Prop)
    (hRng : RngTotal crng.RngCoreInst Dom) (hSigRng : RngTotal rng.rand_core_1RngCoreInst Dom)
    (c : CallerInputs) (tsS tsK : timestamp.Timestamp) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (R : Rand)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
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
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord),
      state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
        c.signedPreKeyId tsS c.spkB σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
        c.kyberPreKeyId tsK pqpkB σ₂ = .ok kpr ∧
      (c.opkB.mapM fun k => state.prekey.PreKeyRecord.new c.preKeyId k) = .ok opr ∧
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a) ∧
      curve.KeyPair.generate rng crng R = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate crng pqpkB.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pqpkB.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      state.session.SessionRecord.new_fresh = .ok fresh ∧
      bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
          (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
          (honestMessage c (honestBundle c pqpkB σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext)
          fresh = .ok (some b) ∧
      b.keys.chain_key.index = 0#u32 ∧
      (ss' = ss →
        JointKeys.ofHandshakeKeys a.agreement.keys = JointKeys.ofHandshakeKeys b.keys)

guard_axioms Protocols.PQXDH.callerSteps_joint_ok = recordCallerStepsAxioms

recall Protocols.PQXDH.callerAliceSteps_ok
    {Rand : Type} (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hSV : SignVerify) (hG : GenerateTotal)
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
    (hR : Dom R)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b) :
    ∃ a : AliceView Rand,
      aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
          (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R =
        .ok (some a)

guard_axioms Protocols.PQXDH.callerAliceSteps_ok = callerAliceStepsAxioms

recall Protocols.PQXDH.code_requirements
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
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

guard_axioms Protocols.PQXDH.code_requirements = callerStepsAxioms

recall Protocols.PQXDH.code_alice_requirements
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (hAgree : AgreementDerived) (hEnc : KyberEncapsBackend)
    (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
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
    Protocols.Models.PQXDHGen.DeriveReturns o (fun s => s.length = 32)

guard_axioms Protocols.PQXDH.code_alice_requirements = callerStepsAxioms

recall Protocols.PQXDH.code_derive_spec
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    Protocols.Models.PQXDHGen.DeriveSpec (codeOps P) (κ := Key)
      (fun k => Aeneas.Std.Array.to_slice k) (kdfSpec H)

guard_axioms Protocols.PQXDH.code_derive_spec = callerStepsAxioms

recall Protocols.PQXDH.code_same_delta
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (δ : ℝ≥0∞)
    (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    Protocols.Models.PQXDHGen.KemDeltaCorrect (codeOps P) δ

guard_axioms Protocols.PQXDH.code_same_delta = callerStepsAxioms

recall Protocols.Realization.refines_step {α β : Type} (x : Result α) (R : α → β → Prop) (b : β)
    (h : FaultsOr x R b) : Refines (liftResult x) R (pure b)

guard_axioms Protocols.Realization.refines_step = standardAxioms

recall Protocols.Realization.refines_draw {α β : Type} (x : ProbComp α) (f : α → β) :
    Refines (liftM x) (fun a b => b = f a) (f <$> x)

guard_axioms Protocols.Realization.refines_draw = standardAxioms

recall Protocols.Realization.refines_bind {α β γ η : Type} (x : RustOracleComp unifSpec α)
    (R : α → β → Prop) (y : ProbComp β) (k : α → RustOracleComp unifSpec γ) (S : γ → η → Prop)
    (l : β → ProbComp η) (hx : Refines x R y)
    (hk : ∀ a b, R a b → Refines (k a) S (l b)) :
    Refines (x >>= k) S (y >>= l)

guard_axioms Protocols.Realization.refines_bind = standardAxioms

recall Protocols.Realization.refines_event {α β : Type} (x : RustOracleComp unifSpec α)
    (R : α → β → Prop) (y : ProbComp β) (h : Refines x R y) (p : α → Prop) (q : β → Prop)
    (hpq : ∀ a b, R a b → (p a ↔ q b)) :
    letI : MeasurableSpace α := ⊤
    (Pr{let a ← x}[p a] ≤ Pr{let b ← y}[q b]) ∧
    (Pr{let b ← y}[q b] ≤ Pr{let a ← x}[p a] + rustRuntime.prFail x)

guard_axioms Protocols.Realization.refines_event = standardAxioms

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

guard_axioms Protocols.PQXDH.aliceStep_refines = callerStepsAxioms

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

guard_axioms Protocols.PQXDH.aliceStep_refines_dist = callerStepsAxioms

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

guard_axioms Protocols.PQXDH.bobStep_refines = recordCallerStepsAxioms

recall Protocols.PQXDH.callerRun_refines
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp) :
    Refines (callerRun P EntryPoints.extracted c tsS tsK)
      (fun v w => v.map (fun ab => (aliceRep ab.1, bobRep ab.2)) = w)
      (Protocols.Models.PQXDHGen.honestRun (codeOps P) (inputsRep c))

guard_axioms Protocols.PQXDH.callerRun_refines = recordCallerStepsAxioms

recall Protocols.PQXDH.callerRun_noFault
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    letI : MeasurableSpace (Option (AliceView Rand × BobView)) := ⊤
    rustRuntime.prFail (callerRun P EntryPoints.extracted c tsS tsK) = 0

guard_axioms Protocols.PQXDH.callerRun_noFault = recordCallerStepsAxioms

recall Protocols.PQXDH.callerReturnsKeys_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b) :
    rustRuntime.evalDist
      (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1

guard_axioms Protocols.PQXDH.callerReturnsKeys_extracted = recordCallerStepsAxioms

recall Protocols.PQXDH.callerJointKeyAgreement_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hAgree : AgreementDerived) (hCanon : DerivedCanonical) (hEncB : KyberEncapsBackend)
    (hDecB : KyberDecaps) (hST : SignTotal) (hSV : SignVerify) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b)
    (hAcctB : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikB) c.addrB
      (identityKeyOf c.ikA) c.addrA = .ok b)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    1 - δ ≤
      rustRuntime.evalDist
        (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true}

guard_axioms Protocols.PQXDH.callerJointKeyAgreement_extracted = recordCallerStepsAxioms

/-! ### Key agreement of PQXDH on the extracted callers' steps -/

recall Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hClamp : ClampIntegerContract) (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) (hT : EdwardsTorsionContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (δ : ℝ≥0∞) (hδ : KyberDeltaCorrectAfterGenerate P δ) :
    rustRuntime.evalDist
      (callerReturnsKeysExp P EntryPoints.extracted c tsS tsK) {true} = 1 ∧
      1 - δ ≤
        rustRuntime.evalDist
          (callerJointKeyExp P EntryPoints.extracted c tsS tsK) {true}

guard_axioms Protocols.PQXDH.pqxdh_keyAgreement_correct_extracted = recordCallerStepsAxioms

recall Protocols.PQXDH.callerSteps_setup_eq
    {Rand : Type} (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (c : CallerInputs) (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8) (R : Rand)
    (a : AliceView Rand) (fresh : state.session.SessionRecord) (b : BobView)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord)
    (hds : state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
      .ok (.Ok c.spkB))
    (hdk : state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
      .ok (.Ok pqpkB))
    (hdo : (match (generalizing := false) opr, c.opkB with
      | none, none => True
      | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
      | _, _ => False))
    (ha : aliceSteps EntryPoints.extracted rng crng c.addrA c.addrB (.Ok true)
      (.Ok (identityKeyPairOf c.ikA)) (.Ok none) (honestBundle c pqpkB σ₁ σ₂) R = .ok (some a))
    (hf : state.session.SessionRecord.new_fresh = .ok fresh)
    (hb : bobSteps (EntryPoints.extracted : EntryPoints Rand) c.addrA c.addrB (.Ok true)
      (honestBobStores c (honestBundle c pqpkB σ₁ σ₂) spr kpr opr)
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

guard_axioms Protocols.PQXDH.callerSteps_setup_eq = recordSetupEqAxioms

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
      ∃ ik sp op kp payload spr kpr opr,
        S.identityKeyPair = .Ok ik ∧ S.signedPreKey m.signed_pre_key_id = .Ok spr ∧
        m.kyber_payload = some payload ∧ S.kyberPreKey payload.pre_key_id = .Ok kpr ∧
        m.pre_key_id.mapM (fun i => answerExcept (S.preKey i)) = .ok opr ∧
        state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
          .ok (.Ok sp) ∧
        state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
          .ok (.Ok kp) ∧
        (match (generalizing := false) opr, op with
          | none, none => True
          | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
          | _, _ => False) ∧
        session_core.start_responder_session m addrA addrB ik sp op kp payload.ciphertext =
          ratchet.initialize_recipient_session b.params sp b.keys.root_key b.keys.chain_key
            b.keys.pqr_key)

guard_axioms Protocols.PQXDH.callerSteps_setup_eq_all = recordSetupEqAxioms

recall Protocols.PQXDH.InitialStateContract : Prop :=
  ∀ p : spqr.Params, p.version = .V1 → p.auth_key.length + 32 ≤ Usize.max →
    ∃ v : alloc.vec.Vec U8, spqr.initial_state p = .ok (.Ok v)

guard_axioms Protocols.PQXDH.InitialStateContract = initialStateContractAxioms

recall Protocols.PQXDH.createChain_returns (hA : AgreementDerived) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256RfcContract H)
    (root : ratchet.keys.RootKey) (x y : ECKeyPair)
    (hx : ECKeyPairValid x) (hy : ECKeyPairValid y) :
    ∃ rk ck, ratchet.keys.RootKey.create_chain root y.public_key x.private_key =
      .ok (.Ok (rk, ck))

guard_axioms Protocols.PQXDH.createChain_returns = createChainAxioms

recall Protocols.PQXDH.sessionSetup_returnsSessions
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (hClamp : ClampIntegerContract) (hX : X25519SecretContract)
    (hXA : X25519AgreementContract) (hT : EdwardsTorsionContract)
    (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256RfcContract H)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEnc : LibcruxKyberEncapsTotal) (hDec : LibcruxKyberDecapsTotal)
    (hUuid : UuidTryParseTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hv : c.messageVersion ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hAddrA : AddressFitsInMemory c.addrA) (hAddrB : AddressFitsInMemory c.addrB)
    (hInit : InitialStateContract) :
    rustRuntime.evalDist (sessionSetupExp P EntryPoints.extracted c tsS tsK) {true} = 1

guard_axioms Protocols.PQXDH.sessionSetup_returnsSessions = recordSessionSetupAxioms

end CallerSteps

/-! ## Prekey records in Bob's stores

The clamping invariants of Core's `KeyPair::generate` and `PrivateKey::deserialize`, and the typed
API of the callers' steps with Bob's stores returning prekey records, which Bob's step decodes with
the extracted `key_pair`. `BobStores` holds the answer of his identity store and, for each ID, the
answer of the signed prekey, Kyber prekey and one-time prekey store, each a record. `storesRep`
gives the model's stores for them. `honestRecordWitness` says that, for clamped signed and one-time
prekeys and a Kyber key pair of the Kyber1024 shape, the extracted constructors return the three
records of the honest run and `key_pair` decodes each of them to the pair that built it. The
closures of the statements of this section carry no stub marker; the closures of `storesRep` and of
`honestRecordWitness` hold, besides the standard axioms, only the leaves that the extracted decoders
and dictionaries of the prekey records reach. -/

section PrekeyRecords

open OracleSpec OracleComp
open Aeneas Aeneas.Std Result
open libsignal_protocol
open libsignal_protocol.state
open scoped ENNReal

recall Protocols.PQXDH.generate_clamped (hClamp : ClampIntegerContract)
    (hX : X25519SecretContract)
    {R : Type} (rng : rand.rng.Rng R) (crng : rand_core_1.CryptoRng R)
    (r r' : R) (kp : ECKeyPair)
    (h : curve.KeyPair.generate rng crng r = .ok (kp, r')) :
    ECKeyPairClamped kp

guard_axioms Protocols.PQXDH.generate_clamped = generateClampedAxioms

recall Protocols.PQXDH.deserialize_clamped (hClamp : ClampIntegerContract)
    (s : Slice U8) (k : ECPriv)
    (h : libsignal_core.curve.PrivateKey.deserialize s = .ok (.Ok k)) :
    ∃ b, k.key = .DjbPrivateKey b ∧ curve25519_dalek.scalar.clamp_integer b = .ok b

guard_axioms Protocols.PQXDH.deserialize_clamped = deserializeClampedAxioms

recall Protocols.PQXDH.BobStores : Type

guard_axioms Protocols.PQXDH.BobStores = standardNonZeroAxioms

recall Protocols.PQXDH.BobStores.mk (identityKeyPair : Answer IdKeyPair)
    (signedPreKey : state.signed_prekey.SignedPreKeyId →
      Answer state.signed_prekey.SignedPreKeyRecord)
    (kyberPreKey : state.kyber_prekey.KyberPreKeyId →
      Answer state.kyber_prekey.KyberPreKeyRecord)
    (preKey : state.prekey.PreKeyId → Answer state.prekey.PreKeyRecord) : BobStores

guard_axioms Protocols.PQXDH.BobStores.mk = standardNonZeroAxioms

recall Protocols.PQXDH.BobStores.identityKeyPair (self : BobStores) : Answer IdKeyPair

guard_axioms Protocols.PQXDH.BobStores.identityKeyPair = standardNonZeroAxioms

recall Protocols.PQXDH.BobStores.signedPreKey (self : BobStores) :
    state.signed_prekey.SignedPreKeyId → Answer state.signed_prekey.SignedPreKeyRecord

guard_axioms Protocols.PQXDH.BobStores.signedPreKey = standardNonZeroAxioms

recall Protocols.PQXDH.BobStores.kyberPreKey (self : BobStores) :
    state.kyber_prekey.KyberPreKeyId → Answer state.kyber_prekey.KyberPreKeyRecord

guard_axioms Protocols.PQXDH.BobStores.kyberPreKey = standardNonZeroAxioms

recall Protocols.PQXDH.BobStores.preKey (self : BobStores) :
    state.prekey.PreKeyId → Answer state.prekey.PreKeyRecord

guard_axioms Protocols.PQXDH.BobStores.preKey = standardNonZeroAxioms

recall Protocols.PQXDH.honestBobStores (c : CallerInputs) (B : state.bundle.PreKeyBundle)
    (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
    (opr : Option state.prekey.PreKeyRecord) : BobStores

guard_axioms Protocols.PQXDH.honestBobStores = standardNonZeroAxioms

recall Protocols.PQXDH.storesRep (s : BobStores) : Protocols.Models.PQXDHGen.Stores codeTypes

/--
info: 'Protocols.PQXDH.storesRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.storesRep

recall Protocols.PQXDH.bobStep {Rand : Type} (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord) :
    Result (Except error.SignalProtocolError (Option BobView) × state.session.SessionRecord)

guard_axioms Protocols.PQXDH.bobStep = recordBobStepAxioms

recall Protocols.PQXDH.bobSteps {Rand : Type} (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord) :
    Result (Option BobView)

guard_axioms Protocols.PQXDH.bobSteps = recordBobStepAxioms

recall Protocols.PQXDH.callerRunWith {Rand Msg C IdC IdK : Type} {α : Type}
    (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp)
    (finish : state.bundle.PreKeyBundle → PQKeyPair → AliceView Rand → BobView →
      RustOracleComp unifSpec (Option α)) : RustOracleComp unifSpec (Option α)

guard_axioms Protocols.PQXDH.callerRunWith = recordCallerRunAxioms

recall Protocols.PQXDH.callerRun {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (E : EntryPoints Rand) (c : CallerInputs) (tsS tsK : timestamp.Timestamp) :
    RustOracleComp unifSpec (Option (AliceView Rand × BobView))

guard_axioms Protocols.PQXDH.callerRun = recordCallerRunAxioms

recall Protocols.PQXDH.callerReturnsKeysExp {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) : RustOracleComp unifSpec Bool

guard_axioms Protocols.PQXDH.callerReturnsKeysExp = recordCallerRunAxioms

recall Protocols.PQXDH.callerJointKeyExp {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (E : EntryPoints Rand) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) : RustOracleComp unifSpec Bool

guard_axioms Protocols.PQXDH.callerJointKeyExp = recordCallerRunAxioms

recall Protocols.PQXDH.honestRecordWitness (c : CallerInputs) (tsS tsK : timestamp.Timestamp)
    (pqpkB : PQKeyPair) (σ₁ σ₂ : Slice U8)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    (hpq : PQKeyPairShape pqpkB) :
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord) (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord),
      state.signed_prekey.GenericSignedPreKey.new.default signedRecordInst
        c.signedPreKeyId tsS c.spkB σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default kyberRecordInst
        c.kyberPreKeyId tsK pqpkB σ₂ = .ok kpr ∧
      (c.opkB.mapM fun k => state.prekey.PreKeyRecord.new c.preKeyId k) = .ok opr ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default signedRecordInst spr =
        .ok (.Ok c.spkB) ∧
      state.signed_prekey.GenericSignedPreKey.key_pair.default kyberRecordInst kpr =
        .ok (.Ok pqpkB) ∧
      (match (generalizing := false) opr, c.opkB with
        | none, none => True
        | some rec, some pair => state.prekey.PreKeyRecord.key_pair rec = .ok (.Ok pair)
        | _, _ => False)

/--
info: 'Protocols.PQXDH.honestRecordWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 curve25519_dalek.scalar.clamp_integer,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 prost.message.Message.encode_to_vec.external,
 state.signed_prekey.GenericSignedPreKey.deserialize.external]
-/
#guard_msgs (whitespace := lax) in
#print axioms Protocols.PQXDH.honestRecordWitness

end PrekeyRecords

/-! ## The first message on the extracted callers' steps

Two statements on the first message that Alice encrypts with `P.aead` after the handshake.
`callerFirstMessageSent_extracted` is on the sender's run `callerFirstMessageSendRun`, which runs
the honest run up to Alice's view and encrypts the plaintext; it takes the hypotheses of Alice's
path only. `callerRun_ad` says that the associated data of Alice and of Bob in the honest run with
prekey records in Bob's stores are one triple, on every pair of views that the honest run returns.
The closures of the two statements carry no stub marker. `pqxdh_correct_extracted`, on the
delivery run `callerFirstMessageRun`, which runs that honest run, encrypts the plaintext and has
Bob decrypt it, is in `Protocols/Specs/PQXDH/Correctness.lean` with the run and its event
`callerFirstMessageExp`. -/

section FirstMessage

open OracleSpec OracleComp
open Aeneas Aeneas.Std Result
open libsignal_protocol
open libsignal_protocol.state
open scoped ENNReal

recall Protocols.PQXDH.callerFirstMessageSent_extracted
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (c : CallerInputs) (m : Msg)
    (hClamp : ClampIntegerContract) (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hEnc : KyberEncapsBackend) (hST : SignTotal) (hSV : SignVerify)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hikA : ECKeyPairValid c.ikA) (hikB : ECKeyPairValid c.ikB)
    (hspkB : ECKeyPairValid c.spkB) (hopkB : ∀ kp ∈ c.opkB, ECKeyPairValid kp)
    (hAcctA : ∃ b, identity_key.IdentityKey.is_same_account (identityKeyOf c.ikA) c.addrA
      (identityKeyOf c.ikB) c.addrB = .ok b) :
    rustRuntime.evalDist (callerFirstMessageSentExp P EntryPoints.extracted c m) {true} = 1

guard_axioms Protocols.PQXDH.callerFirstMessageSent_extracted = callerStepsAxioms

recall Protocols.PQXDH.callerRun_ad
    {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK) (c : CallerInputs)
    (tsS tsK : timestamp.Timestamp) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hspkC : ECKeyPairClamped c.spkB) (hopkC : ∀ kp ∈ c.opkB, ECKeyPairClamped kp)
    {a : AliceView Rand} {b : BobView}
    (h : Except.ok (some (a, b)) ∈
      support (callerRun P EntryPoints.extracted c tsS tsK).run) :
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      (b.params.their_identity_key.public_key,
        b.params.our_identity_key_pair.identity_key.public_key,
        b.params.our_kyber_pre_key_pair.public_key) ∧
    (a.params.our_identity_key_pair.identity_key.public_key,
        a.params.their_identity_key.public_key, a.params.their_kyber_pre_key) =
      ((identityKeyOf c.ikA).public_key, (identityKeyOf c.ikB).public_key,
        a.params.their_kyber_pre_key)

guard_axioms Protocols.PQXDH.callerRun_ad = recordCallerStepsAxioms

end FirstMessage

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

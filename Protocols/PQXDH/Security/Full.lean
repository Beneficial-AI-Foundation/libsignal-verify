/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Defs

/-!
# Security of the Full realization: the statements with the fault term and their corollaries

This file holds the statements from which the two headline theorems of
`Protocols/PQXDH/Security.lean` follow, on the Full experiment `fullExp` and its advantage
`fullAdvantage`:

* `uakeInitiator_secure_dh` and `uakeInitiator_secure_pq` bound the advantage by the primitive
  terms plus the probability `Pr[⊥]` that the experiment faults, under the fault-or-value
  contracts (`PartialContracts`);
* `fullExp_noLostMass` states that `Pr[⊥] = 0` under the total contracts;
* the corollaries `uakeInitiator_secure_dh_total` and `uakeInitiator_secure_pq_total` drop the
  term. `pqxdh_secure_dh_extracted` and `pqxdh_secure_pq_extracted` restate them.

The proofs of `uakeInitiator_secure_dh`, `uakeInitiator_secure_pq` and `fullExp_noLostMass` are
stubs. The module docstring of `Protocols/PQXDH/Security.lean` states the limits of all of these
statements.
-/

open OracleSpec OracleComp AKE AKE.UAKE ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

noncomputable section

variable {Rand Msg C IdC IdK : Type}
  [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC] [DecidableEq IdK]

/-- The Full experiment against the adversary `A`: the partnered UAKE experiment of
`uakeInitiator` on the extracted entry points, with Bob's sessions using Kyber prekeys of the kind
`kind`, under the runtime of `RustOracleComp`. -/
abbrev fullExp (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (kind : KyberPrekeyKind)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK kind)) :
    RustOracleComp unifSpec Bool :=
  PartneredExp rustRuntime.toProbCompLift
    (fullPartnering P EntryPoints.extracted msg hasOPK kind) A

/-- The advantage of `A` against the Full realization, with Bob's sessions using Kyber prekeys of
the kind `kind`. -/
abbrev fullAdvantage (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (kind : KyberPrekeyKind)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK kind)) : ℝ :=
  partneredAdvantage rustRuntime (fullPartnering P EntryPoints.extracted msg hasOPK kind) A

/-- Security of the Full realization in the classical setting: for every adversary that opens at
most `q` sessions of Bob in each stage, its advantage is at most
`εsig + 2q (εodh + 2 εaead) + 3 q² εpk` plus the probability that the experiment faults.

The premises are the fault-or-value contracts for the HMAC interface `H`, valid curve25519 pairs
and Kyber1024-shaped pairs from the ideal generators, joint unforgeability of the identity key
(`εsig`), the PQXDH oracle Diffie-Hellman assumption on the extracted X25519 and the key
derivation (`εodh`), AEAD integrity (`εaead`) and Kyber public-key guessing (`εpk`).

The oracle Diffie-Hellman premise adapts the mmPRF-ODH notion of Brendel, Fischlin, Günther and
Janson, and the statement assumes it separately. Their random-oracle proof under ClawStDH and
GapDH does not cover this adaptation, and no reduction for it is established here (see
`pqxdhODHAdvantage`). Like every premise here, the oracle Diffie-Hellman premise ranges over
adversaries without a resource bound. The statement covers one-time Kyber prekeys only and is
pending restatement (see the module docstring of `Protocols/PQXDH/Security.lean`). The proof is a
stub. -/
theorem uakeInitiator_secure_dh (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : crypto.HmacSha256) (hC : PartialContracts H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK .oneTime)) (q : ℕ)
    (hq : A.OpensAtMostPerPhase q)
    (εsig εodh εaead εpk : ℝ)
    (hsig : ∀ B : JointSigAdversary, (jointSigAdvantage P B).toReal ≤ εsig)
    (hodh : ∀ D : PqxdhODHAdversary, pqxdhODHAdvantage H P D ≤ εodh)
    (haead : ∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) :
    fullAdvantage P msg hasOPK .oneTime A ≤
      εsig + 2 * q * (εodh + 2 * εaead) + 3 * (q : ℝ) ^ 2 * εpk +
        (rustRuntime.prFail (fullExp P msg hasOPK .oneTime A)).toReal := by
  sorry

/-- KEM-based security of the Full realization against classical adversaries: for every adversary
that opens at most `q` sessions of Bob in each stage, its advantage is at most
`εsig + 2q (εkem + εaead + εkdf) + 3 q² εpk` plus the probability that the experiment faults.

The premises are those of `uakeInitiator_secure_dh` without the Diffie-Hellman assumption,
together with IND-CCA security of an abstract KEM `K` (`εkem`) that the Kyber bridge contract
ties to the extracted Kyber calls, and the key derivation as a pseudorandom function keyed by the
Kyber secret (`εkdf`). The premises say nothing about Kyber's correctness. They also leave
unbounded the runs in which Alice accepts without an original-key partner after a Kyber mismatch,
and the proof must bound these runs (see the limits in the module docstring of
`Protocols/PQXDH/Security.lean`). The statement covers one-time Kyber prekeys only and is pending
restatement. The proof is a stub. -/
theorem uakeInitiator_secure_pq (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : crypto.HmacSha256) (hC : PartialContracts H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (K : KEMScheme ProbComp Key PQPub PQPriv (Slice U8)) (hK : KyberBridge P K)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK .oneTime)) (q : ℕ)
    (hq : A.OpensAtMostPerPhase q)
    (εsig εkem εaead εkdf εpk : ℝ)
    (hsig : ∀ B : JointSigAdversary, (jointSigAdvantage P B).toReal ≤ εsig)
    (hkem : ∀ B : K.IND_CCA_Adversary,
      (K.IND_CCA_Advantage ProbCompRuntime.probComp B).toReal ≤ εkem)
    (haead : ∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hkdf : ∀ D, ((kdfPRF H).prfAdvantage D).toReal ≤ εkdf)
    (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) :
    fullAdvantage P msg hasOPK .oneTime A ≤
      εsig + 2 * q * (εkem + εaead + εkdf) + 3 * (q : ℝ) ^ 2 * εpk +
        (rustRuntime.prFail (fullExp P msg hasOPK .oneTime A)).toReal := by
  sorry

omit [DecidableEq C] in
/-- The Full experiment loses no mass. Under the total contracts on every opaque leaf and on Core's
extracted `generate` (`CoreContracts`, `SignatureContracts`, `GenerateTotal`,
`HkdfSha256Contract H`), with Kyber1024-shaped pairs from `P.pqKeygen` (Bob serializes his own
Kyber keys), with both views of the generator total on a domain that contains every state drawn
from `P.coins`, and against an adversary that sends only messages fitting in memory, the experiment
faults with probability `0`.
The statement covers one-time Kyber prekeys only and is pending restatement (see the module
docstring of `Protocols/PQXDH/Security.lean`). The proof is a stub. -/
theorem fullExp_noLostMass (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (hC : CoreContracts) (hS : SignatureContracts) (hG : GenerateTotal)
    (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK .oneTime))
    (hA : Adversary.SendsFittingMessages A) :
    rustRuntime.prFail (fullExp P msg hasOPK .oneTime A) = 0 := by
  sorry

/-- Classical security without the fault term: the bound of `uakeInitiator_secure_dh` holds
without `Pr[⊥]` when the premises of `fullExp_noLostMass` also hold. `pqxdh_secure_dh_extracted`
in `Protocols/PQXDH/Security.lean` restates it. -/
theorem uakeInitiator_secure_dh_total (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : crypto.HmacSha256) (hC : PartialContracts H)
    (hCt : CoreContracts) (hS : SignatureContracts) (hG : GenerateTotal)
    (hH : crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK .oneTime))
    (hA : Adversary.SendsFittingMessages A) (q : ℕ) (hq : A.OpensAtMostPerPhase q)
    (εsig εodh εaead εpk : ℝ)
    (hsig : ∀ B : JointSigAdversary, (jointSigAdvantage P B).toReal ≤ εsig)
    (hodh : ∀ D : PqxdhODHAdversary, pqxdhODHAdvantage H P D ≤ εodh)
    (haead : ∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) :
    fullAdvantage P msg hasOPK .oneTime A ≤
      εsig + 2 * q * (εodh + 2 * εaead) + 3 * (q : ℝ) ^ 2 * εpk := by
  have h := uakeInitiator_secure_dh P msg hasOPK H hC hEC hPQ A q hq εsig εodh εaead εpk
    hsig hodh haead hpk
  rwa [fullExp_noLostMass P msg hasOPK hCt hS hG H hH hPQ Dom hRng hSigRng hCoins A hA,
    ENNReal.toReal_zero, add_zero] at h

/-- KEM-based security against classical adversaries without the fault term: the bound of
`uakeInitiator_secure_pq` holds without `Pr[⊥]` when the premises of `fullExp_noLostMass` also
hold. `pqxdh_secure_pq_extracted` in `Protocols/PQXDH/Security.lean` restates it. -/
theorem uakeInitiator_secure_pq_total (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
    (H : crypto.HmacSha256) (hC : PartialContracts H)
    (hCt : CoreContracts) (hS : SignatureContracts) (hG : GenerateTotal)
    (hH : crypto.HkdfSha256Contract H)
    (hEC : ∀ kp ∈ support P.ecKeygen, ECKeyPairValid kp)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (K : KEMScheme ProbComp Key PQPub PQPriv (Slice U8)) (hK : KyberBridge P K)
    (A : UAKE.Adversary (uakeInitiator P EntryPoints.extracted msg hasOPK .oneTime))
    (hA : Adversary.SendsFittingMessages A) (q : ℕ) (hq : A.OpensAtMostPerPhase q)
    (εsig εkem εaead εkdf εpk : ℝ)
    (hsig : ∀ B : JointSigAdversary, (jointSigAdvantage P B).toReal ≤ εsig)
    (hkem : ∀ B : K.IND_CCA_Adversary,
      (K.IND_CCA_Advantage ProbCompRuntime.probComp B).toReal ≤ εkem)
    (haead : ∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage P.aead B ≤ εaead)
    (hkdf : ∀ D, ((kdfPRF H).prfAdvantage D).toReal ≤ εkdf)
    (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) :
    fullAdvantage P msg hasOPK .oneTime A ≤
      εsig + 2 * q * (εkem + εaead + εkdf) + 3 * (q : ℝ) ^ 2 * εpk := by
  have h := uakeInitiator_secure_pq P msg hasOPK H hC hEC hPQ K hK A q hq εsig εkem εaead εkdf
    εpk hsig hkem haead hkdf hpk
  rwa [fullExp_noLostMass P msg hasOPK hCt hS hG H hH hPQ Dom hRng hSigRng hCoins A hA,
    ENNReal.toReal_zero, add_zero] at h

end

end Protocols.PQXDH

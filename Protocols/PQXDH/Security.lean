/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin, Alessandro D'Angelo
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.PQXDH.Security.Full

/-!
# Security of the Full realization

Two headline theorems bound the advantage of every adversary against `uakeInitiator`, the Full
realization in which Bob is the authenticated party. `pqxdh_secure_dh_extracted` covers the
classical setting, from an oracle Diffie-Hellman premise on the protocol's own Diffie-Hellman
values and key derivation. `pqxdh_secure_pq_extracted` is a KEM-based bound against classical
adversaries, from the security of Kyber and with no Diffie-Hellman premise; it keeps the joint
signature premise. Leaving out the Diffie-Hellman premise is not the same as an experiment that
gives the adversary a Diffie-Hellman break: the statement does not model an adversary that
breaks Diffie-Hellman, and it makes no claim about quantum adversaries. `Security/Defs.lean`
defines the premise games.

The experiment `fullExp` is the UAKE experiment of Dodis and Fiore over original-key partnering
(`PartneredExp` with `fullPartnering`, see `Security/Witness.lean`). The adversary runs sessions of
Bob through oracles and plays Alice's challenge session. It can open at most `q` sessions of Bob in
each of its two stages (`OpensAtMostPerPhase`).

A panic or a non-terminating call of extracted code is missing probability mass.
`Security/Full.lean` holds the statements from which the two headlines follow:

* `uakeInitiator_secure_dh` and `uakeInitiator_secure_pq` bound the advantage by the primitive
  terms plus the probability `Pr[⊥]` that the experiment faults. A fault that no contract excludes
  only enlarges `Pr[⊥]`, so their premises are the fault-or-value contracts (`PartialContracts`).
* `fullExp_noLostMass` states that `Pr[⊥] = 0` under the total contracts.
* The corollaries `uakeInitiator_secure_dh_total` and `uakeInitiator_secure_pq_total` drop the
  term under the premises of both.

The two headlines restate the two corollaries: their bounds have no `Pr[⊥]` term, and they take
the total contracts as well as the fault-or-value ones.

## Pending restatement

These statements are placeholders pending restatement. They cover Bob's sessions with one-time Kyber
prekeys only (`KyberPrekeyKind.oneTime`).

Until then, the statements differ from production in three ways:

* A retry reuses the ephemeral key. A bundle can pass the identity pin and both signature checks
  and still make the entry point return an error. On a reading of the Rust code that no proof
  checks, the adversary can choose an unsigned one-time prekey of small order, for which the
  agreement in DH4 returns `InvalidKeyAgreement`. Then the step rejects and carries no state, so
  Alice keeps `R`. The next bundle runs `generate` on `R` and draws the same ephemeral key.
  Production has advanced its generator and draws a fresh key.
* The premises do not describe Alice's ephemeral draw. `hEC` and the key `a` of `pqxdhODHExp` are
  stated for `P.ecKeygen`. `KyberBridge` ties her encapsulation to a state drawn from `P.coins`.
  The wrapper draws her key with `generate` and encapsulates on the state that `generate` returns,
  and the statements assume no distribution that relates the two.
* `PartialContracts` has no fault-or-value form of `generate`. `fullExp_noLostMass`, the two
  `_total` corollaries and the two headlines take the total form, `GenerateTotal`.

## Limits

* The premises range over all adversaries, with no resource bound. Unbounded adversaries force
  the ε of each hardness premise (`εsig`, `εodh`, `εkem`, `εkdf`) close to 1, so each bound exceeds
  1/2 and holds trivially. The bounds become meaningful only once the premises carry resource
  bounds.
* The PQ statement is a KEM-based bound against classical adversaries: UAKE security without the
  Diffie-Hellman premise. It keeps the signature premise, and joint unforgeability with an
  agreement oracle implies that discrete logarithms are hard for the identity key. This limitation
  is inherited from PQXDH-model. Here the same key also performs agreement.
* A Kyber decapsulation mismatch changes the key-derivation input `km` of Bob's session, so his
  session is not Alice's partner. If the two inputs still give the same keys, Alice accepts and
  `PartneredExp` counts a win. No premise of the PQ statement bounds that run: `kdfPRF` is a
  pseudorandom function under one key, and AEAD integrity counts only fresh ciphertexts. The proof
  of the PQ statement must bound accepted runs without an original-key partner, either with a
  binding or collision premise on the key derivation or with a mismatch event that has its own
  proved bound. By the first limit, the statement is not false today.
* The wrapper (bundle as a message from Bob, synthetic AEAD, Bob's confirmation) is not extracted
  code (see `Construction.lean`).

The proofs of `uakeInitiator_secure_dh`, `uakeInitiator_secure_pq` and `fullExp_noLostMass` are
stubs, so the two headlines depend on `sorryAx`. `Protocols/LEDGER.md` lists the stubs as security
placeholders, apart from the admitted hops.
-/

open OracleSpec OracleComp AKE AKE.UAKE ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization

namespace Protocols.PQXDH

variable {Rand Msg C IdC IdK : Type}
  [DecidableEq Msg] [DecidableEq C] [DecidableEq IdC] [DecidableEq IdK]

/-- Security of the Full realization in the classical setting, without the fault term: for every
adversary that opens at most `q` sessions of Bob in each stage and sends only messages that fit in
memory, its advantage is at most `εsig + 2q (εodh + 2 εaead) + 3 q² εpk`.

The premises are the fault-or-value contracts for the HMAC interface `H` and the total contracts
(`CoreContracts`, `SignatureContracts`, `GenerateTotal`, `HkdfSha256Contract H`), valid curve25519
pairs and Kyber1024-shaped pairs from the ideal generators, both views of the generator total on a
domain that contains every state drawn from `P.coins`, joint unforgeability of the identity key
(`εsig`), the PQXDH oracle Diffie-Hellman assumption on the extracted X25519 and the key
derivation (`εodh`), AEAD integrity (`εaead`) and Kyber public-key guessing (`εpk`). The oracle
Diffie-Hellman premise adapts the mmPRF-ODH notion of Brendel, Fischlin, Günther and Janson and is
assumed separately (see `pqxdhODHAdvantage`).

This restates `uakeInitiator_secure_dh_total` of `Security/Full.lean`. It covers one-time Kyber
prekeys only, is pending restatement, and depends on stubs (see the module docstring). -/
theorem pqxdh_secure_dh_extracted (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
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
      εsig + 2 * q * (εodh + 2 * εaead) + 3 * (q : ℝ) ^ 2 * εpk :=
  uakeInitiator_secure_dh_total P msg hasOPK H hC hCt hS hG hH hEC hPQ Dom hRng hSigRng hCoins
    A hA q hq εsig εodh εaead εpk hsig hodh haead hpk

/-- KEM-based security of the Full realization against classical adversaries, without the fault
term: for every adversary that opens at most `q` sessions of Bob in each stage and sends only
messages that fit in memory, its advantage is at most `εsig + 2q (εkem + εaead + εkdf) + 3 q² εpk`.

The premises are those of `pqxdh_secure_dh_extracted` without the Diffie-Hellman assumption,
together with IND-CCA security of an abstract KEM `K` (`εkem`) that the Kyber bridge contract
ties to the extracted Kyber calls, and the key derivation as a pseudorandom function keyed by the
Kyber secret (`εkdf`). The premises say nothing about Kyber's correctness, and they leave
unbounded the runs in which Alice accepts without an original-key partner after a Kyber mismatch
(see the limits in the module docstring).

This restates `uakeInitiator_secure_pq_total` of `Security/Full.lean`. It covers one-time Kyber
prekeys only, is pending restatement, and depends on stubs (see the module docstring). -/
theorem pqxdh_secure_pq_extracted (P : Params Rand Msg C IdC IdK) (msg : Msg) (hasOPK : Bool)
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
      εsig + 2 * q * (εkem + εaead + εkdf) + 3 * (q : ℝ) ^ 2 * εpk :=
  uakeInitiator_secure_pq_total P msg hasOPK H hC hCt hS hG hH hEC hPQ Dom hRng hSigRng hCoins
    K hK A hA q hq εsig εkem εaead εkdf εpk hsig hkem haead hkdf hpk

end Protocols.PQXDH

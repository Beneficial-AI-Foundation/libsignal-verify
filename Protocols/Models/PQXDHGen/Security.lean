/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Bounds

/-!
# UAKE security of the PQXDH model with fallible primitives

The two theorems bound the advantage of every adversary within a budget `β` in the partnered
experiment `PartneredExp`, over original-key partnering, for the scheme `uakeInitiator`. Each
bound is a sum of terms of two kinds:
- statistical terms of the primitives;
- advantages of named reductions in the games `GenODH`, `GenINDCCA`, `GenPRF`, joint
  unforgeability, and INT-CTXT with a decryption oracle.

The three-message UAKE wrapper and the splitting of each bound into hops follow the UAKE model
of PQXDH by Galois Inc. (Ben Hamlin) in `Protocols/Models/PQXDH/UAKE/`.

The scheme `uakeInitiator` is defined in `Construction.lean`. The two theorems restate
`UAKE.uakeInitiator_secure_dh` and `UAKE.uakeInitiator_secure_kem` of `Security/Bounds.lean` over
`UakeSetting`, `UakeDHAssumptions`, `UakeKemSpace`, `UakeKemAssumptions`, dotted budget helpers on
`AKE.UAKE.Budget`, and named bound terms on `UakeSetting`. The games, premises, reductions, query
bounds and hops that their proofs use, and the proofs, are in `Security/`.

No hypothesis bounds the advantage of every adversary in a game. `pqxdh_secure_dh` assumes no
security property of the KEM. Its requirement `DecapsGood` concerns only the format of the KEM's
outputs. `pqxdh_secure_kem` assumes no hardness of Diffie-Hellman; it bounds classical adversaries
only, because the signature reduction `sigRed` is classical.

**Limits of both theorems:**
- **Partnering.** Original-key partnering suffices here because the experiment has no corruption
  and no randomness reveal. Both bounds also require that the associated data in the partnering
  identifier match the associated data authenticated by the wrapper cipher, under the chain key for
  Alice's message and under the post-quantum ratchet key for Bob's confirmation. If the
  authenticated data differed from the identifier, the bounds would not apply.
- **Adversary capabilities.** The adversary receives Alice's long-term input, including her
  identity key pair. It can reveal the root key of a completed session of Bob. It cannot corrupt
  any secret of Bob or reveal randomness. The theorems make no forward-secrecy claim, and they do
  not distinguish the forward-secrecy properties of one-time and last-resort Kyber prekeys.
- **Wrapper.** The tested key is the root key. The chain key and the post-quantum ratchet key are
  spent by the wrapper: Alice's encrypted plaintext and Bob's confirmation. Production has no
  confirmation message, and production's Alice accepts when she sends.
- **Prekey kinds.** Each theorem fixes `kind`. Runs that mix one-time and last-resort Kyber
  prekeys are not modelled.
- **Efficiency.** Both inequalities quantify over the adversaries that satisfy the budget, under
  the listed requirements. The statements give no efficiency guarantee: they do not say that a
  named reduction is efficient when the adversary is.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen

open Protocols.Models.PQXDHGen.UAKE

/-- Partnered UAKE advantage bound (`|Pr[PartneredExp = true] - 1/2|`) on the Diffie–Hellman
route in the abstract model (classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + q_step · ε_dhAgree`
          `+ Adv_odh,auth + Adv_intctxt,auth + Adv_odh,ind + Adv_intctxt,ind`
Here `q_step = β.ch.steps` (challenge-stage responder steps), `ε_dhAgree` bounds ephemeral DH
agreement hits, and `h` bundles the DH model requirements (no KEM hardness assumed). Unpartnered
accept wins directly; revealed partner scores by fair coin. Each `Adv_*` is an explicit reduction
(no running-time claim); one tested session, fixed `S.kind` (`.oneTime` or `.lastResort`), no
corruption, no `RevealRand`, synthetic confirmation wrapper (see the module docstring). -/
theorem pqxdh_secure_dh
    (S : UakeSetting) {ε_dhAgree : ℝ} (h : UakeDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A + S.advIntCtxt_auth_dh A
      + S.advODH_indist A + S.advIntCtxt_indist_dh A :=
  uakeInitiator_secure_dh S h A β hβ

/-- Partnered UAKE advantage bound (`|Pr[PartneredExp = true] - 1/2|`) on the KEM route in the
abstract model (classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_prf,auth) + Adv_intctxt,auth`
          `+ N_KEM·(Adv_cca,ind + Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,ind`
For `.oneTime`, `N_KEM = β.ch.opens` and `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub` (KEM
public-key collision; `ch`/`po` = challenge/post stages); for `.lastResort`, `N_KEM = 1` and
`coll_KEM = 0`. `δ_kem < ∞` by `h` upper-bounds KEM error, `Adv_prf,hit` tests fresh-input PRF
hits, and `p_key = (β.ch.steps + β.po.steps) / |S.t.Key|³` (3-key output). Unpartnered accept
wins; revealed partner scores by fair coin. No runtime claim; one tested session, fixed `S.kind`,
no corruption, no `RevealRand`, classical `sigRed`, synthetic wrapper (see module docstring). -/
theorem pqxdh_secure_kem
    (S : UakeSetting) (K : UakeKemSpace S) (β : AKE.UAKE.Budget) {ε_kemPub : ℝ} {δ_kem : ℝ≥0∞}
    (h : UakeKemAssumptions S K β ε_kemPub δ_kem) (A : S.Adversary) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_kem A + β.kemCollisionTerm S.kind ε_kemPub
      + (β.numKemKeys S.kind : ℝ) * δ_kem.toReal
      + (β.numKemKeys S.kind : ℝ) * (S.advIndCCA_auth K A β + S.advPRF_auth K A β)
      + S.advIntCtxt_auth_kem A
      + (β.numKemKeys S.kind : ℝ) *
          (S.advIndCCA_indist K A β + S.advPRF_indist K A β
           + S.advPRF_hit K A β + S.sessionKeyHitBound K β)
      + S.advIntCtxt_indist_kem A :=
  uakeInitiator_secure_kem S K β h A hβ

@[deprecated pqxdh_secure_kem (since := "2026-12-29")]
alias pqxdh_secure_pq := pqxdh_secure_kem

end Protocols.Models.PQXDHGen

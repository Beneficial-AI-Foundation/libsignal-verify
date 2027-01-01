/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Hops
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Indist
import Protocols.Models.PQXDHGen.Security.Proofs.PQ.Indist

/-!
# The two UAKE bounds of the PQXDH model with fallible primitives

This file defines `UakeSetting`, `UakeDHAssumptions`, `UakeKemSpace`, `UakeKemAssumptions`, and
their named bound terms, and proves the two bounds of the UAKE experiment of `uakeInitiator`, from
the hops of `Hops.lean` and the proofs in `Proofs/`. `Protocols/Models/PQXDHGen/Security.lean`
restates them as `pqxdh_secure_dh` and `pqxdh_secure_kem`, and its module docstring states their
limits.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

noncomputable section

/-- Model-side setting of the fixed-kind UAKE bounds: carrier types, plaintext and ciphertext
types of the synthetic wrapper, decidability and sampling instances, primitive operations,
synthetic AEAD, two-party protocol parameters, initiator plaintext, OPK flag, fixed Kyber prekey
kind, and primitive domain predicates. -/
structure UakeSetting where
  /-- Carrier types of the PQXDH model. -/
  t : Types
  /-- Plaintext type of the synthetic confirmation wrapper. -/
  Msg : Type
  /-- Ciphertext type of the synthetic confirmation wrapper. -/
  C : Type
  [decPub : DecidableEq t.Pub]
  [decPK : DecidableEq t.PK]
  [decCT : DecidableEq t.CT]
  [decBytes : DecidableEq t.Bytes]
  [decMsg : DecidableEq Msg]
  [decC : DecidableEq C]
  [sampleKey : SampleableType t.Key]
  /-- Fallible primitive operations. -/
  ops : Ops t
  /-- Synthetic AEAD used by the three-message confirmation wrapper. -/
  aead : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C
  /-- Two-party protocol parameters. -/
  params : UParams t
  /-- Fixed initiator plaintext sent inside the synthetic wrapper. -/
  msg : Msg
  /-- Whether Bob includes a one-time EC prekey. -/
  hasOPK : Bool
  /-- Fixed Kyber prekey kind (`.oneTime` or `.lastResort`). -/
  kind : PrekeyKind
  /-- Validity predicate on Curve25519 key pairs. -/
  validEC : EC t → Prop
  /-- Shape predicate on KEM key pairs. -/
  validPQ : PQ t → Prop
  /-- Well-formedness predicate on byte strings passed to key derivation. -/
  goodBytes : t.Bytes → Prop
  /-- Shape predicate on KEM ciphertexts. -/
  validCT : t.CT → Prop

/-- Adversary type of a `UakeSetting`. -/
abbrev UakeSetting.Adversary (S : UakeSetting) :=
  AKE.UAKE.Adversary (@uakeInitiator S.t S.Msg S.C S.decPub S.decMsg
    S.ops S.aead S.params S.msg S.hasOPK S.kind)

/-- Diffie–Hellman assumptions of the UAKE model: shared model requirements, `DecapsGood`, and
agreement unpredictability `ε_dhAgree` (`DHReqs`). -/
abbrev UakeDHAssumptions (S : UakeSetting) (ε_dhAgree : ℝ) : Prop :=
  DHReqs S.ops S.validEC S.validPQ S.goodBytes S.validCT ε_dhAgree

/-- Extra KEM-route parameters on a `UakeSetting`: finite key type, raw shared-secret space and
encoding, and fresh-input selector for KDF PRF collision detection. -/
structure UakeKemSpace (S : UakeSetting) where
  [fintypeKey : Fintype S.t.Key]
  /-- Raw KEM shared-secret space (`κ`). -/
  KeySpace : Type
  [sampleKeySpace : SampleableType KeySpace]
  /-- Encoding of raw KEM shared secrets as byte strings. -/
  encodeSS : KeySpace → S.t.Bytes
  /-- Fresh-input selector for KDF PRF collision detection. -/
  freshIn : List (GIn S.t) → GIn S.t

/-- KEM-route assumptions of the UAKE model under budget `β`: `KEMReqs` with KEM public-key
point-mass upper bound `ε_kemPub`, finite decapsulation-error upper bound `δ_kem`, good encoding,
and valid fresh-input selector `K.freshIn`. -/
abbrev UakeKemAssumptions (S : UakeSetting) (K : UakeKemSpace S) (β : AKE.UAKE.Budget)
    (ε_kemPub : ℝ) (δ_kem : ℝ≥0∞) : Prop :=
  KEMReqs S.ops K.encodeSS S.validEC S.validPQ S.goodBytes S.validCT
    ε_kemPub δ_kem β K.freshIn

section BoundTerms

attribute [local instance] UakeSetting.decPub UakeSetting.decPK UakeSetting.decCT
  UakeSetting.decBytes UakeSetting.decMsg UakeSetting.decC UakeSetting.sampleKey

/-- Partnered UAKE experiment advantage `|Pr[PartneredExp = true] - 1/2|`: an early
authentication win outputs `true` directly; otherwise the key-distinguishing stage scores the
guess against the challenge bit, or uses a fair coin if a partner session was revealed. -/
def UakeSetting.advantage (S : UakeSetting) (A : S.Adversary) : ℝ :=
  AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
    (genPartnering S.ops S.aead S.params S.msg S.hasOPK S.kind) A

/-- Joint signature unforgeability advantage of the Diffie–Hellman route (`Adv_sig`). -/
def UakeSetting.advSig_dh (S : UakeSetting) (A : S.Adversary) : ℝ :=
  (sigRed .dh A).advantage.toReal

/-- Challenge-stage (authentication) oracle Diffie–Hellman advantage (`Adv_odh,auth`). -/
def UakeSetting.advODH_auth (S : UakeSetting) (A : S.Adversary) : ℝ :=
  genODHAdvantage S.goodBytes (odhRed₅ A)

/-- Two-stage (key-indistinguishability) oracle Diffie–Hellman advantage (`Adv_odh,ind`). -/
def UakeSetting.advODH_indist (S : UakeSetting) (A : S.Adversary) : ℝ :=
  genODHAdvantage S.goodBytes (odhRed₆ A)

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage, DH route
(`Adv_intctxt,auth`). -/
def UakeSetting.advIntCtxt_auth_dh (S : UakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage, DH route
(`Adv_intctxt,ind`). -/
def UakeSetting.advIntCtxt_indist_dh (S : UakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A)

/-- Joint signature unforgeability advantage of the KEM route (`Adv_sig`). -/
def UakeSetting.advSig_kem (S : UakeSetting) (A : S.Adversary) : ℝ :=
  (sigRed .kem A).advantage.toReal

/-- Challenge-stage (authentication) KEM IND-CCA advantage (`Adv_cca,auth`). -/
def UakeSetting.advIndCCA_auth (S : UakeSetting) (K : UakeKemSpace S) (A : S.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.sampleKeySpace
  genCCAAdvantage K.encodeSS (ccaRed₅ A β)

/-- Challenge-stage (authentication) KDF PRF advantage (`Adv_prf,auth`). -/
def UakeSetting.advPRF_auth (S : UakeSetting) (K : UakeKemSpace S) (A : S.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.sampleKeySpace
  genPRFAdvantage S.goodBytes K.encodeSS (prfRed₅ A β)

/-- Two-stage (key-indistinguishability) KEM IND-CCA advantage (`Adv_cca,ind`). -/
def UakeSetting.advIndCCA_indist (S : UakeSetting) (K : UakeKemSpace S) (A : S.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.sampleKeySpace
  genCCAAdvantage K.encodeSS (ccaRed₆ A β)

/-- Two-stage (key-indistinguishability) KDF PRF advantage (`Adv_prf,ind`). -/
def UakeSetting.advPRF_indist (S : UakeSetting) (K : UakeKemSpace S) (A : S.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.sampleKeySpace
  genPRFAdvantage S.goodBytes K.encodeSS (prfRed₆ A β)

/-- Fresh-input KDF PRF collision-detection advantage (`Adv_prf,hit`). -/
def UakeSetting.advPRF_hit (S : UakeSetting) (K : UakeKemSpace S) (A : S.Adversary)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.sampleKeySpace
  genPRFAdvantage S.goodBytes K.encodeSS (prfHitRed K.freshIn A β)

/-- Upper bound on the probability that a random session-key triple collides with a logged
derivation (`p_key`): `(β.ch.steps + β.po.steps) / |S.t.Key| ^ 3`, which may exceed `1`. -/
def UakeSetting.sessionKeyHitBound (S : UakeSetting) (K : UakeKemSpace S)
    (β : AKE.UAKE.Budget) : ℝ :=
  letI := K.fintypeKey
  (β.ch.steps + β.po.steps : ℝ) / (Fintype.card S.t.Key : ℝ) ^ 3

/-- Challenge-stage (authentication) AEAD ciphertext-integrity advantage, KEM route
(`Adv_intctxt,auth`). -/
def UakeSetting.advIntCtxt_auth_kem (S : UakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (aeRed₅ .kem A)

/-- Two-stage (key-indistinguishability) AEAD ciphertext-integrity advantage, KEM route
(`Adv_intctxt,ind`). -/
def UakeSetting.advIntCtxt_indist_kem (S : UakeSetting) (A : S.Adversary) : ℝ :=
  AEAD.INT_CTXT_D_Advantage (aeRed₆ .kem A)

end BoundTerms

/-- Underlying model UAKE bound restated as `pqxdh_secure_dh` (`|Pr[PartneredExp = true] - 1/2|`,
Diffie–Hellman route, classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + q_step · ε_dhAgree`
          `+ Adv_odh,auth + Adv_intctxt,auth + Adv_odh,ind + Adv_intctxt,ind`
Here `q_step = β.ch.steps` (challenge-stage responder steps), `ε_dhAgree` bounds ephemeral DH
agreement hits, and `h` bundles the DH model requirements (no KEM hardness assumed). Unpartnered
accept wins directly; revealed partner scores by fair coin. Each `Adv_*` is an explicit reduction
(no running-time claim); one tested session, fixed `S.kind` (`.oneTime` or `.lastResort`), no
corruption, no `RevealRand`, synthetic wrapper (see `Protocols/Models/PQXDHGen/Security.lean`). -/
theorem uakeInitiator_secure_dh
    (S : UakeSetting) {ε_dhAgree : ℝ} (h : UakeDHAssumptions S ε_dhAgree)
    (A : S.Adversary) (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    S.advantage A ≤
      S.advSig_dh A + (β.ch.steps : ℝ) * ε_dhAgree
      + S.advODH_auth A + S.advIntCtxt_auth_dh A
      + S.advODH_indist A + S.advIntCtxt_indist_dh A := by
  let _ := S.decPub; let _ := S.decPK; let _ := S.decCT; let _ := S.decBytes
  let _ := S.decMsg; let _ := S.decC; let _ := S.sampleKey
  exact DH.Indist.uakeInitiator_secure_dh_aux S.ops S.aead S.params S.msg S.hasOPK S.kind
    S.validEC S.goodBytes S.validPQ S.validCT ε_dhAgree h A β hβ

/-- Underlying model UAKE bound restated as `pqxdh_secure_kem` (`|Pr[PartneredExp = true] - 1/2|`,
KEM route, classical adversaries only; three-message UAKE confirmation wrapper):
  `Adv(A) ≤ Adv_sig + coll_KEM + N_KEM·(δ_kem + Adv_cca,auth + Adv_prf,auth) + Adv_intctxt,auth`
          `+ N_KEM·(Adv_cca,ind + Adv_prf,ind + Adv_prf,hit + p_key) + Adv_intctxt,ind`
For `.oneTime`, `N_KEM = β.ch.opens` and `coll_KEM = (β.ch.opens² + β.po.opens) · ε_kemPub` (KEM
public-key collision; `ch`/`po` = challenge/post stages); for `.lastResort`, `N_KEM = 1` and
`coll_KEM = 0`. `δ_kem < ∞` by `h` upper-bounds KEM error, `Adv_prf,hit` tests fresh-input PRF
hits, and `p_key = (β.ch.steps + β.po.steps) / |S.t.Key|³` (3-key output). Unpartnered accept
wins; revealed partner scores by fair coin. No runtime claim; one tested session, fixed `S.kind`,
no corruption, no `RevealRand`, classical `sigRed` (`Protocols/Models/PQXDHGen/Security.lean`). -/
theorem uakeInitiator_secure_kem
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
      + S.advIntCtxt_indist_kem A := by
  let _ := S.decPub; let _ := S.decPK; let _ := S.decCT; let _ := S.decBytes
  let _ := S.decMsg; let _ := S.decC; let _ := S.sampleKey
  let _ := K.fintypeKey; let _ := K.sampleKeySpace
  exact PQ.Indist.uakeInitiator_secure_pq_aux S.ops S.aead S.params S.msg S.hasOPK S.kind
    S.validEC S.validPQ S.goodBytes S.validCT K.KeySpace K.encodeSS ε_kemPub δ_kem A β hβ
    K.freshIn h

@[deprecated uakeInitiator_secure_kem (since := "2026-12-29")]
alias uakeInitiator_secure_pq := uakeInitiator_secure_kem

end

end Protocols.Models.PQXDHGen.UAKE

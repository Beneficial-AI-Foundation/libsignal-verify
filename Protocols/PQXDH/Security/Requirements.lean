/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.Experiment
import Protocols.PQXDH.Security.Contracts
import Protocols.PQXDH.Curve25519Facts
import Protocols.Models.PQXDHGen.Security.Premises
import Protocols.PQXDH.KeyGen
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Correctness.HonestRun
import Protocols.PQXDH.Agreement
import Protocols.PQXDH.Torsion

/-!
# Model requirements at `codeOps P.withCodeKeygen`

This file proves that the extracted-code instance `codeOps P.withCodeKeygen` meets the frozen
model requirement bundles `ModelReqs`, `DHReqs`, and `PQReqs` of
`Protocols/Models/PQXDHGen/Security/Premises.lean`.

Every requirement that depends on libsignal's extracted code is stated as a lemma rather than an
assumption; only contracts on outside crates (`x25519-dalek`, `libcrux-ml-kem`, `hkdf`,
`rand_core`, and the opaque signature/Kyber-generation boundaries) enter as hypotheses. Mixed
requirements are split into outside-crate contracts and deferred own-code or mathematical lemmas:

* `namespace Copy` provides public copies of the seven private helper and field lemmas from
  `Protocols/PQXDH/Correctness/CallerModel.lean` that `code_modelReqs` needs without invoking
  `code_requirements` (which takes `SignVerify` and `KyberDecaps`).
* `code_modelReqs` assembles the ten shared fields directly from `code_ecValid`, `Copy.*`,
  `code_agreeGood`, `code_agreeErrorPublic`, `code_signReturns`, and `code_encodeSeparated`.
* `code_dhReqs` extends `code_modelReqs` with `code_decapsGood` and `code_aliceAgreeUnpredictable`
  at `εdh = 1 / 2 ^ 250`.
* `code_pqReqs` extends `code_modelReqs` with `code_pkUnpredictable`, `code_same_delta` applied to
  `kyberDeltaAfterGenerate_of_contracts`, and `codeFreshIn_good` (requiring no decapsulation
  totality contract).

The fresh-input witness `codeFreshIn` is computable: it searches the parts `natToGIn 0`, …,
`natToGIn L.length` (three 32-byte digits of the index, compared as byte lists through
`gInBytes`) for the first one outside `L`. `codeFreshIn_good` proves that the search succeeds
below the budget bound `2 ^ 768`.
-/

open OracleSpec OracleComp NNReal ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit
  PqKeysShape AliceDrawValid AgreeSymm DeriveReturns FreshNoReuse KemDeltaCorrect)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT DHReqs PQReqs
  ModelReqs EcKeysValid AgreeGood AgreeErrorPublic SignReturns EncodeSeparated DecapsGood
  AliceAgreeUnpredictable GIn goodIn)

namespace Protocols.PQXDH

/-! ### Computable fresh-input witness -/

/-- The 32 little-endian bytes of `n` modulo `256 ^ 32`, as a slice: byte `i` is
`n / 256 ^ i % 256`. -/
def natToSlice32 (n : ℕ) : Slice U8 :=
  (Array.ofVector (n := 32#usize) (curve25519.encodeLittleEndian 32 n)).to_slice

/-- The Diffie-Hellman part with number `n`: the three 32-byte digits of `n` in base `256 ^ 32`,
least significant first, and no fourth value. Distinct numbers below `2 ^ 768` give distinct
parts (`natToGIn_inj`). -/
def natToGIn (n : ℕ) : GIn codeTypes :=
  (natToSlice32 n, natToSlice32 (n / 256 ^ 32), natToSlice32 (n / 256 ^ 32 / 256 ^ 32), none)

/-- The bytes of a Diffie-Hellman part, as lists. Equality of these lists is decidable without
choice, unlike the equality of `GIn codeTypes` in scope in this namespace. -/
def gInBytes (x : GIn codeTypes) : List U8 × List U8 × List U8 × Option (List U8) :=
  ((x.1 : Slice U8).val, (x.2.1 : Slice U8).val, (x.2.2.1 : Slice U8).val,
    x.2.2.2.map fun d => (d : Slice U8).val)

/-- The first of the Diffie-Hellman parts `natToGIn 0`, …, `natToGIn L.length` whose bytes are not
the bytes of an entry of `L`. Such a part exists when `L.length < 2 ^ 768`
(`codeFreshIn_good`); otherwise the result is `natToGIn 0`. The search compares byte lists, so the
definition is computable. -/
def codeFreshIn (L : List (GIn codeTypes)) : GIn codeTypes :=
  let seen := L.map gInBytes
  natToGIn (((List.range (L.length + 1)).find? fun i =>
    decide (gInBytes (natToGIn i) ∉ seen)).getD 0)

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-! ### Public copies of private `CallerModel.lean` lemmas -/

namespace Copy

/-- `returnedOr` of a computation that returns `a` is `a`. -/
theorem returnedOr_of_eq_ok {α : Type} {x : Result α} {a fallback : α}
    (h : x = .ok a) : returnedOr x fallback = a := by
  subst h
  rfl

/-- `returnedOr` of the image under `g` of a computation that returns `a` is `g a`. -/
theorem returnedOr_map_of_eq_ok {α β : Type} (g : α → β) {x : Result α} {a : α}
    {fallback : β} (h : x = .ok a) : returnedOr (g <$> x) fallback = g a := by
  subst h
  rw [← bind_pure_comp, bind_tc_eq, Aeneas.Std.bind_ok, pure_tc_eq]
  rfl

/-- The instance draws Kyber key pairs of the shape that `P.pqKeygen` draws. -/
theorem code_pqKeysShape (P : Params Rand Msg C IdC IdK)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    PqKeysShape (codeOps P) (fun k => PQKeyPairShape ⟨k.1, k.2⟩) := by
  intro k hk
  change k ∈ support (pqRep <$> P.pqKeygen) at hk
  rw [support_map] at hk
  obtain ⟨kp, hkp, rfl⟩ := hk
  exact hPQ kp hkp

/-- Under `KyberEncapsBackend` and `GenerateTotal`, on a Kyber1024-shaped key pair, every draw of
Alice's base key pair and encapsulation to its public key returns a valid key pair, a 32-byte
secret, and a ciphertext made of the byte `8` and 1568 bytes. -/
theorem code_aliceDrawValid_of_encaps (P : Params Rand Msg C IdC IdK)
    (hEnc : KyberEncapsBackend) (hG : GenerateTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    AliceDrawValid (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩)
      (fun k => PQKeyPairShape ⟨k.1, k.2⟩) (fun s => s.length = 32)
      (fun ct => ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val) := by
  intro k hk z hz
  change z ∈ support (codeAliceDraw P k.1 <$> P.coins) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨⟨kp, s⟩, hgen, hpost⟩ :=
    exists_ok_of_spec (hG P.rngInst P.cryptoRngInst Dom hRng hSigRng r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨hkp, hs⟩ := hpost
  obtain ⟨ss, ct0, ct, r', henc, hss, hct0, hct⟩ :=
    encapsulate_ok hEnc P.cryptoRngInst Dom hRng k.1 s hk.2.2.1 hs
  refine ⟨ecRep kp, ss, ct, ?_, hkp, hss, ct0, hct0, hct⟩
  have hg : codeGenerate P.rngInst P.cryptoRngInst r = (.ok (ecRep kp), s) :=
    returnedOr_of_eq_ok (by simp [hgen]; rfl)
  have he : codeEncaps P.cryptoRngInst k.1 s = (.ok (ss, ct), r') :=
    returnedOr_of_eq_ok (by simp [henc, answerExcept]; rfl)
  simp only [codeAliceDraw, hg, he]
  rfl

/-- Under `AgreementDerived`, on two valid key pairs, the two agreements of the instance return
the same 32 bytes. -/
theorem code_agreeSymm_of_agreement (P : Params Rand Msg C IdC IdK)
    (hAgree : AgreementDerived) :
    AgreeSymm (codeOps P) (fun k => ECKeyPairValid ⟨k.1, k.2⟩) (fun s => s.length = 32) := by
  intro x y hx hy
  obtain ⟨s, hs, h1, h2⟩ := hAgree x.2 y.2 x.1 y.1 hx hy
  exact ⟨s, hs, returnedOr_map_of_eq_ok curveAnswer h1, returnedOr_map_of_eq_ok curveAnswer h2⟩

/-- On 32-byte inputs, the key derivation of the instance returns keys with chain index `0`. -/
theorem code_deriveReturns (P : Params Rand Msg C IdC IdK) (H : crypto.HmacSha256)
    (hH : crypto.HkdfSha256Contract H) :
    DeriveReturns (codeOps P) (fun s => s.length = 32) := by
  intro d1 d2 d3 d4 ss h1 h2 h3 h4 hss
  obtain ⟨km, hk, hkm, hder, hidx⟩ := kdfInput_derive_ok H hH d1 d2 d3 ss d4 h1 h2 h3 h4 hss
  refine ⟨keyRep hk, returnedOr_of_eq_ok (by simp [hkm, hder]; rfl), ?_⟩
  simp [keyRep, JointKeys.ofHandshakeKeys, hidx]

/-- The check of an existing session of the instance returns `false` and the fresh record on the
fresh record. -/
theorem code_freshNoReuse (P : Params Rand Msg C IdC IdK) :
    FreshNoReuse (codeOps P) := by
  intro m
  have h := session_core.reuse_matching_session_new_fresh (wireFrom m) _ rfl
  refine returnedOr_of_eq_ok ?_
  simp only [codeOps]
  rw [h]
  simp [answerExcept]
  rfl

end Copy

/-! ### Code-side predicates, encoding, and fresh-input witness -/

/-- Curve25519 key-pair validity predicate for `codeOps`. -/
abbrev codeValid (k : EC codeTypes) : Prop := ECKeyPairValid ⟨k.1, k.2⟩

/-- Kyber-1024 key-pair shape predicate for `codeOps`. -/
abbrev codeShape (k : PQ codeTypes) : Prop := PQKeyPairShape ⟨k.1, k.2⟩

/-- Good shared-secret predicate for `codeOps`: 32 bytes. -/
abbrev codeGood (s : Slice U8) : Prop := s.length = 32

/-- Good serialized Kyber-1024 ciphertext predicate for `codeOps`: tag byte `8` followed by 1568
bytes. -/
abbrev codeCipher (ct : Slice U8) : Prop :=
  ∃ raw : Slice U8, raw.length = 1568 ∧ ct.val = 8#u8 :: raw.val

/-- Encode a 32-byte `Key` as a `Slice U8`. -/
abbrev keyToSlice (k : Key) : Slice U8 := Aeneas.Std.Array.to_slice k

/-- The cardinality of the 32-byte key type `Key` is `2 ^ 256`. -/
theorem card_key : Fintype.card Key = 2 ^ 256 := by
  have hU8 : Fintype.card U8 = 256 := by
    rw [Fintype.card_congr
      (⟨fun x : U8 => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩ : U8 ≃ BitVec 8)]
    simp
  change Fintype.card (Aeneas.Std.Array U8 32#usize) = 2 ^ 256
  rw [Fintype.card_congr ((arrayEquivVector U8 32#usize).symm.trans (Equiv.vectorEquivFin U8 _)),
    Fintype.card_fun, Fintype.card_fin, hU8]
  norm_num

/-! ### Requirement lemmas for `codeOps P.withCodeKeygen` -/

/-- Under `SignTotal` and total RNG views on `Dom` containing `support P.coins`, every signing draw
with a valid key pair returns a signature. -/
theorem code_signReturns (P : Params Rand Msg C IdC IdK) (hST : SignTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    SignReturns (codeOps P.withCodeKeygen) codeValid := by
  intro k _ m z hz
  change z ∈ support (codeSignDraw P.withCodeKeygen k.2 m <$> P.coins) at hz
  rw [support_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨⟨res, r'⟩, hsig, hpost⟩ :=
    exists_ok_of_spec (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng k.2 m r (hCoins r hr))
  simp only [WP.uncurry'] at hpost
  obtain ⟨⟨σ, rfl, -⟩, -⟩ := hpost
  refine ⟨σ, Copy.returnedOr_of_eq_ok ?_⟩
  simp [Params.withCodeKeygen, hsig, curveAnswer]
  rfl

/-- Every curve25519 key pair drawn by `codeOps P.withCodeKeygen` is valid and has clamped private
bytes. -/
theorem code_ecValid (P : Params Rand Msg C IdC IdK) (hX : X25519SecretContract)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    EcKeysValid (codeOps P.withCodeKeygen) codeValid ∧
      ∀ k ∈ support (codeOps P.withCodeKeygen).ecKeys, state.ECKeyPairClamped ⟨k.1, k.2⟩ := by
  sorry

/-- Every successful agreement of `codeOps P.withCodeKeygen` returns 32 bytes. -/
theorem code_agreeGood (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract) :
    AgreeGood (codeOps P.withCodeKeygen) codeValid codeGood := by
  sorry

/-- Whether agreement of `codeOps P.withCodeKeygen` succeeds depends only on the public key. -/
theorem code_agreeErrorPublic (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract) :
    AgreeErrorPublic (codeOps P.withCodeKeygen) codeValid := by
  sorry

/-- At drawn keys, the extracted EC and Kyber public-key serializers are injective and have disjoint
images. -/
theorem code_encodeSeparated (P : Params Rand Msg C IdC IdK) (hX : X25519SecretContract)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    EncodeSeparated (codeOps P.withCodeKeygen) := by
  sorry

/-- Every successful decapsulation of `codeOps P.withCodeKeygen` with a drawn Kyber key returns 32
bytes. -/
theorem code_decapsGood (P : Params Rand Msg C IdC IdK)
    (hSkFrom : LibcruxPrivateKeyTryFrom) (hCtFrom : LibcruxCiphertextTryFrom)
    (hDecL : LibcruxKyberDecapsTotal) (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    DecapsGood (codeOps P.withCodeKeygen) codeGood := by
  sorry

/-- Alice's fresh base key produces any fixed agreement value with probability at most
`1 / 2 ^ 250`. -/
theorem code_aliceAgreeUnpredictable (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract) (hDraws : CoinsDrawsUniform P)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    AliceAgreeUnpredictable (codeOps P.withCodeKeygen) codeValid (1 / 2 ^ 250) := by
  sorry

/-- `KyberDeltaCorrectAfterGenerate` follows from the narrow libcrux contracts,
`CoinsDrawsUniform`, and `LibcruxKyberDeltaCorrect`. -/
theorem kyberDeltaAfterGenerate_of_contracts (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hDraws : CoinsDrawsUniform P) (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ) :
    KyberDeltaCorrectAfterGenerate P.withCodeKeygen δ := by
  sorry

/-- Point-mass bound on drawn Kyber public keys transferred through `pqRep`. -/
theorem code_pkUnpredictable (P : Params Rand Msg C IdC IdK) (εpk : ℝ)
    (hpk : ∀ pk : PQPub, (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk) :
    ∀ pk : PQPub,
      (Pr{let y ← (Prod.fst <$> (codeOps P.withCodeKeygen).pqKeys)}[y = pk]).toReal ≤ εpk := by
  intro pk
  have hmap : Prod.fst <$> (codeOps P.withCodeKeygen).pqKeys =
      (·.public_key) <$> P.pqKeygen := by
    change Prod.fst <$> (pqRep <$> P.pqKeygen) = _
    rw [← comp_map]
    rfl
  rw [hmap]
  exact hpk pk

/-- Equal bytes of `natToSlice32 m` and `natToSlice32 n` give equal residues modulo `256 ^ 32`. -/
theorem natToSlice32_mod {m n : ℕ} (h : (natToSlice32 m).val = (natToSlice32 n).val) :
    m % 256 ^ 32 = n % 256 ^ 32 := by
  simp only [natToSlice32, Array.val_to_slice] at h
  have he := ofVector_injective (Aeneas.Std.Array.ext _ _ h)
  simpa only [curve25519.decodeLittleEndian_encodeLittleEndian] using
    congrArg curve25519.decodeLittleEndian he

/-- Two numbers below `b * b * b` with the same three digits in base `b` are equal. -/
theorem eq_of_base_digits {b m n : ℕ} (hm : m < b * b * b) (hn : n < b * b * b)
    (h0 : m % b = n % b) (h1 : m / b % b = n / b % b) (h2 : m / b / b % b = n / b / b % b) :
    m = n := by
  have hm2 : m / b / b < b := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (b * b) b, ← mul_assoc])
  have hn2 : n / b / b < b := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm (b * b) b, ← mul_assoc])
  rw [Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hn2] at h2
  have e1 : m / b = n / b := by
    rw [← Nat.div_add_mod (m / b) b, ← Nat.div_add_mod (n / b) b, h1, h2]
  rw [← Nat.div_add_mod m b, ← Nat.div_add_mod n b, e1, h0]

/-- Distinct numbers below `2 ^ 768` give Diffie-Hellman parts with distinct bytes. -/
theorem natToGIn_inj {m n : ℕ} (hm : m < 2 ^ 768) (hn : n < 2 ^ 768)
    (h : gInBytes (natToGIn m) = gInBytes (natToGIn n)) : m = n := by
  have hcube : (256 ^ 32 : ℕ) * 256 ^ 32 * 256 ^ 32 = 2 ^ 768 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  simp only [gInBytes, natToGIn, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, -⟩ := h
  rw [← hcube] at hm hn
  exact eq_of_base_digits hm hn (natToSlice32_mod h0) (natToSlice32_mod h1) (natToSlice32_mod h2)

/-- Every part `natToGIn n` is good: three 32-byte slices and no fourth value. -/
theorem natToGIn_good (n : ℕ) : goodIn codeGood (natToGIn n) := by
  refine ⟨?_, ?_, ?_, by simp [natToGIn]⟩ <;>
    simp [natToGIn, natToSlice32, codeGood, Slice.length]

/-- Whenever `β.ch.steps + β.po.steps + 1 < 2 ^ 768`, `codeFreshIn` finds a good input outside any
list of length at most `β.ch.steps + β.po.steps + 1`. -/
theorem codeFreshIn_good (β : AKE.UAKE.Budget) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768) :
    ∀ L : List (GIn codeTypes), L.length ≤ β.ch.steps + β.po.steps + 1 →
      goodIn codeGood (codeFreshIn L) ∧ codeFreshIn L ∉ L := by
  intro L hL
  have hlt : ∀ i ∈ List.range (L.length + 1), i < 2 ^ 768 := fun i hi =>
    lt_of_le_of_lt (Nat.le_of_lt_succ (List.mem_range.mp hi)) (lt_of_le_of_lt hL hβF)
  refine ⟨natToGIn_good _, ?_⟩
  cases hf : (List.range (L.length + 1)).find? (fun i =>
      decide (gInBytes (natToGIn i) ∉ L.map gInBytes)) with
  | none =>
    exfalso
    have hsub : (List.range (L.length + 1)).map (gInBytes ∘ natToGIn) ⊆ L.map gInBytes := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      simpa using List.find?_eq_none.mp hf i hi
    have hnd : ((List.range (L.length + 1)).map (gInBytes ∘ natToGIn)).Nodup :=
      (List.nodup_range).map_on fun i hi j hj hij => natToGIn_inj (hlt i hi) (hlt j hj) hij
    have := (hnd.subperm hsub).length_le
    simp at this
  | some i =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [codeFreshIn, hf, Option.getD_some]
    intro hmem
    exact hp (List.mem_map_of_mem hmem)

/-! ### Assembled frozen requirement bundles -/

/-- The ten shared model requirements hold at `codeOps P.withCodeKeygen`. -/
theorem code_modelReqs (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    ModelReqs (codeOps P.withCodeKeygen) codeValid codeShape codeGood codeCipher where
  ecValid := (code_ecValid P hX Dom hRng hSigRng hCoins).1
  pqShape := Copy.code_pqKeysShape P.withCodeKeygen hPQ
  aliceDrawValid := Copy.code_aliceDrawValid_of_encaps P.withCodeKeygen
    (kyberEncapsBackend_of_libcrux hPkFrom hEncL hCtRef) (generateTotal_of_contracts hX)
    Dom hRng hSigRng hCoins
  agreeSymm := Copy.code_agreeSymm_of_agreement P.withCodeKeygen
    (agreementDerived_of_contracts hX hXA)
  agreeGood := code_agreeGood P hX hXA
  agreeErrorPublic := code_agreeErrorPublic P hX hXA
  deriveReturns := Copy.code_deriveReturns P.withCodeKeygen H hH
  signReturns := code_signReturns P hST Dom hRng hSigRng hCoins
  freshNoReuse := Copy.code_freshNoReuse P.withCodeKeygen
  encodeSeparated := code_encodeSeparated P hX Dom hRng hSigRng hCoins hPQ

/-- The Diffie-Hellman model requirements hold at `codeOps P.withCodeKeygen` with
`εdh = 1 / 2 ^ 250`. -/
theorem code_dhReqs (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp) :
    DHReqs (codeOps P.withCodeKeygen) codeValid codeShape codeGood codeCipher (1 / 2 ^ 250) :=
  { code_modelReqs P hX hXA hPkFrom hCtRef hEncL hST H hH Dom hRng hSigRng hCoins hPQ with
    decapsGood := code_decapsGood P hSkFrom hCtFrom hDecL hPQ
    agreeUnpredictable := code_aliceAgreeUnpredictable P hX hXA hDraws Dom hRng hSigRng hCoins }

/-- The KEM-route model requirements (`PQReqs`) hold at `codeOps P.withCodeKeygen` (without any
decapsulation totality contract). -/
theorem code_pqReqs (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip) (hEncL : LibcruxKyberEncapsTotal)
    (hST : SignTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (hDraws : CoinsDrawsUniform P)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (εpk : ℝ) (hpk : ∀ pk : PQPub, (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (β : AKE.UAKE.Budget) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768) :
    PQReqs (codeOps P.withCodeKeygen) keyToSlice codeValid codeShape codeGood codeCipher
      εpk (δ : ℝ≥0∞) β codeFreshIn :=
  { code_modelReqs P hX hXA hPkFrom hCtRef hEncL hST H hH Dom hRng hSigRng hCoins hPQ with
    pkUnpredictable := code_pkUnpredictable P εpk hpk
    kemDeltaCorrect := code_same_delta P.withCodeKeygen (δ : ℝ≥0∞)
      (kyberDeltaAfterGenerate_of_contracts P hX hPkFrom hEncL hCtRef hCtRT
        Dom hRng hSigRng hCoins hDraws δ hδ)
    deltaNeTop := ENNReal.coe_ne_top
    encGood := fun k => by simp [codeGood, keyToSlice]
    freshInGood := codeFreshIn_good β hβF }

end

end Protocols.PQXDH

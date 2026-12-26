/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security.GenFresh
import Protocols.PQXDH.Security.Requirements

/-!
# The generator game has advantage zero under fresh draws

This file proves that the distinguishing game `GenFreshExp` of
`Protocols/PQXDH/Security/GenFresh.lean` gives every adversary advantage `0` in two cases:

* `genFresh_one_draw_eq_zero`: the adversary makes at most one draw query. No premise is needed,
  because on one state the real answer and the masked fresh answer are the same function of that
  state, and no later query reads the state again.
* `genFreshAdvantage_eq_zero_of_fresh`: the adversary makes at most `q` draw queries and the
  generator satisfies `CoinsDrawsFresh P q`, under the contracts that make key generation and
  encapsulation functions of the bytes that they draw (`X25519SecretContract`,
  `LibcruxPublicKeyTryFrom`, `LibcruxKyberEncapsTotal`, and `LibcruxCiphertextAsRef`).

`genFreshAdvantage_genRed_eq_zero` specializes the second result to the reduction `genRed`, whose
query bound `genRed_within` has a deferred proof.
-/

open OracleSpec OracleComp ENNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.Models.PQXDHGen.UAKE (UParams PrekeyKind)

namespace Protocols.PQXDH

noncomputable section

variable {Rand Msg C IdC IdK : Type}

/-! ### Output masses of probabilistic computations -/

/-- An event after a bind is the sum, over the outputs of the prefix, of their masses times the
event's probability in the continuation. -/
private theorem prEvent_bind_tsum {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (q : β → Prop) :
    Pr{let y ← (mx >>= my)}[q y] = ∑' x, Pr{let a ← mx}[a = x] * Pr{let y ← my x}[q y] := by
  let _ : MeasurableSpace α := ⊤
  have hae : ∀ᵐ x ∂𝒟[mx], x ∈ support mx :=
    evalDist.ae_of_forall_mem_support mx (· ∈ support mx) MeasurableSet.of_discrete fun _ h => h
  rw [prEvent_bind_eq_lintegral_of_discrete, ← MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae,
    MeasureTheory.lintegral_countable _ (support_finite mx).countable]
  have hsub : Function.support (fun x => Pr{let a ← mx}[a = x] * Pr{let y ← my x}[q y]) ⊆
      support mx := by
    intro x hx
    by_contra hnot
    apply hx
    have h0 : Pr{let a ← mx}[a = x] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro a ha hax
      exact hnot (hax ▸ ha)
    simp [h0]
  rw [← tsum_subtype_eq_of_support_subset hsub]
  refine tsum_congr fun ⟨x, _⟩ => ?_
  rw [mul_comm, prEvent_eq_evalDist_singleton]

/-- The singleton masses of a probabilistic computation sum to one. -/
private theorem tsum_prEvent_one {α : Type} (mx : ProbComp α) :
    ∑' x, Pr{let a ← mx}[a = x] = 1 := by
  have h := prEvent_bind_tsum mx (fun _ => (pure () : ProbComp Unit)) (fun _ => True)
  rw [prEvent_true_eq_one] at h
  simpa [prEvent_pure] using h.symm

/-! ### Key generation and encapsulation as functions of the drawn bytes -/

/-- Under `X25519SecretContract`, key generation is a function of the 32 bytes that `fill_bytes`
writes: whenever `fill_bytes` returns on `r`, `codeGenerate` returns the key pair of those bytes
and the state that `fill_bytes` returned. -/
theorem codeGenerate_of_fill_bytes (hX : X25519SecretContract) {R : Type}
    (rng : rand.rng.Rng R) (crng : rand_core_1.CryptoRng R) :
    ∃ G : Key → ECKeyPair, ∀ (r r₁ : R) (s : Slice U8),
      crng.RngCoreInst.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice = .ok (r₁, s) →
        codeGenerate rng crng r =
          (.ok (ecRep (G (Array.from_slice (Array.repeat 32#usize 0#u8) s))), r₁) := by
  have hk : ∀ k : Key, ∃ kp : ECKeyPair, ∀ (r r₁ : R) (s : Slice U8),
      crng.RngCoreInst.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice = .ok (r₁, s) →
      Array.from_slice (Array.repeat 32#usize 0#u8) s = k →
        curve.KeyPair.generate rng crng r = .ok (kp, r₁) := by
    intro k
    obtain ⟨c, hc, -⟩ := clampIntegerContract.idem k
    obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
    obtain ⟨pk, a, hpk, ha⟩ := hX.derive_total sec
    refine ⟨⟨⟨.DjbPublicKey a⟩, ⟨.DjbPrivateKey c⟩⟩, fun r r₁ s hfill hs => ?_⟩
    have hgen : curve.KeyPair.generate rng crng r =
        libsignal_core.curve.KeyPair.readClampDerive crng r :=
      libsignal_core.curve.KeyPair.generate_eq_readClampDerive rng crng r
    rw [hgen]
    simp only [libsignal_core.curve.KeyPair.readClampDerive, hfill, Aeneas.Std.bind_ok,
      uncurry_apply_pair, hs, hc, hsec, hpk, ha, hbytes]
  choose G hG using hk
  refine ⟨G, fun r r₁ s hfill => ?_⟩
  unfold codeGenerate
  rw [Copy.returnedOr_of_eq_ok
    (by rw [hG _ r r₁ s hfill rfl]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]

/-- The randomness loop of Kyber encapsulation reads the low bytes of 32 `next_u32` calls: it
returns the array and the state of `drawLowBytes32` whenever `drawLowBytes32` returns. -/
theorem encapsulate_loop_of_drawLowBytes32 {R : Type} (crng : rand_core_1.CryptoRng R)
    (r r₂ : R) (k₂ : Key) (h : drawLowBytes32 crng.RngCoreInst r = .ok (k₂, r₂)) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop crng
      { start := 0#usize, «end» := 32#usize } r (Array.repeat 32#usize 0#u8) = .ok (r₂, k₂) := by
  have hstart : ∃ v : List.Vector U8 32, drawLowBytesAux crng.RngCoreInst 32 r = .ok (v, r₂) ∧
      v.1 = k₂.val := by
    unfold drawLowBytes32 at h
    simp only [bind_eq_ok_iff] at h
    obtain ⟨⟨v, r'⟩, hd, h⟩ := h
    simp only [uncurry_apply_pair, pure_tc_eq, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hk, rfl⟩ := h
    exact ⟨v, hd, by rw [← hk]; simp⟩
  obtain ⟨v₀, hv₀, hv₀k⟩ := hstart
  have hloop := encapsulate_loop_inv crng 32#usize (by simp)
    (fun i r' a => a.val = k₂.val.take i ++ List.replicate (32 - i) 0#u8 ∧
      ∃ n, n + i = 32 ∧ ∃ v : List.Vector U8 n,
        drawLowBytesAux crng.RngCoreInst n r' = .ok (v, r₂) ∧ v.1 = k₂.val.drop i)
    (by
      rintro i r' a hi ⟨ha, n, hn, v, hv, hvk⟩
      have hi' : i.val < 32 := by simpa using hi
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [drawLowBytesAux, bind_eq_ok_iff] at hv
      obtain ⟨⟨x, r₁⟩, hx, hv⟩ := hv
      simp only [uncurry_apply_pair, bind_eq_ok_iff] at hv
      obtain ⟨⟨rest, r₃⟩, hd, hv⟩ := hv
      simp only [uncurry_apply_pair, pure_tc_eq, Result.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hdrop : k₂.val.drop i.val = UScalar.cast .U8 x :: rest.1 := by
        rw [← hvk]; rfl
      rw [hx, WP.spec_ok]
      have hlen : k₂.val.length = 32 := by simp
      refine ⟨?_, m, by omega, rest, hd, ?_⟩
      · rw [Array.set_val_eq, ha]
        obtain ⟨m', hm'⟩ : ∃ m', 32 - i.val = m' + 1 := ⟨31 - i.val, by omega⟩
        have htl : (List.take i.val k₂.val).length = i.val := by
          rw [List.length_take, hlen]; omega
        have hget : k₂.val[i.val]'(by omega) = UScalar.cast .U8 x := by
          have := congrArg List.head? hdrop
          rw [List.head?_drop] at this
          simpa [List.getElem?_eq_getElem (by omega : i.val < k₂.val.length)] using this
        rw [hm', List.replicate_succ, List.set_append_right _ _ (le_of_eq htl), htl,
          Nat.sub_self, List.set_cons_zero, show 32 - (i.val + 1) = m' by omega,
          List.take_succ_eq_append_getElem (by omega : i.val < k₂.val.length), List.append_assoc,
          List.singleton_append, hget]
      · rw [← List.drop_drop, hdrop]; rfl)
    0#usize r (Array.repeat 32#usize 0#u8) (by simp)
    ⟨by simp, 32, rfl, v₀, hv₀, by simp [hv₀k]⟩
  obtain ⟨⟨r', a⟩, heq, ha, n, hn, v, hv, -⟩ := exists_ok_of_spec hloop
  rw [heq]
  obtain rfl : n = 0 := by simpa using hn
  simp only [drawLowBytesAux, Result.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨-, rfl⟩ := hv
  congr 1
  ext1
  · rfl
  · apply Aeneas.Std.Array.ext
    have hlen : k₂.val.length = 32 := by simp
    simpa [List.take_of_length_le (le_of_eq hlen)] using ha

/-- With a 1568-byte key, under the libcrux contracts, Kyber encapsulation is a function of the
32 bytes that `drawLowBytes32` reads: whenever `drawLowBytes32` returns on `r`, `codeEncaps`
returns the answer of those bytes and the state that `drawLowBytes32` returned. -/
theorem codeEncaps_of_drawLowBytes32 (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef) {R : Type}
    (crng : rand_core_1.CryptoRng R) (pk : PQPub) (hlen : pk.key_data.data.length = 1568) :
    ∃ E : Key → EncAns, ∀ (r r₂ : R) (k₂ : Key),
      drawLowBytes32 crng.RngCoreInst r = .ok (k₂, r₂) → codeEncaps crng pk r = (E k₂, r₂) := by
  obtain ⟨pkv, hpkv⟩ := (hPkFrom pk.key_data.data).1 hlen
  have hE : ∀ k₂ : Key, ∃ e : EncAns, ∀ r r₂ : R,
      drawLowBytes32 crng.RngCoreInst r = .ok (k₂, r₂) → codeEncaps crng pk r = (e, r₂) := by
    intro rnd
    obtain ⟨ct, ss, henc⟩ := hEncL pkv rnd
    obtain ⟨sCt, hsCt, hsCtLen⟩ := hCtRef ct
    have hctlt : sCt.length < Usize.max := by
      rw [hsCtLen]
      have : (1600 : ℕ) ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨ctSer, hctSer, -⟩ := exists_ok_of_spec
      (kem.Ciphertext.serialize_spec { key_type := pk.key_type, data := sCt } hctlt)
    have htoVec : ∀ s : Slice U8,
        alloc.slice.Slice.to_vec core.clone.CloneU8 s = Result.ok { slice := s } := by
      intro s
      have h := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
      cases hr : alloc.slice.Slice.to_vec core.clone.CloneU8 s with
      | ret v =>
        rw [hr] at h
        have hv : s = v.slice := (WP.spec_ok v).mp h
        rw [hv]
      | vis e k => rw [hr] at h; exact ((WP.spec_vis e k).mp h).elim
      | div => rw [hr] at h; exact (WP.spec_div.mp h).elim
    refine ⟨.ok (ss.to_slice, ctSer), fun r r₂ hd => ?_⟩
    have hloop := encapsulate_loop_of_drawLowBytes32 crng r r₂ rnd hd
    have he : kem.KeyPublic.encapsulate crng pk r = .ok (.Ok (ss.to_slice, ctSer), r₂) := by
      unfold kem.KeyPublic.encapsulate
      unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
      have hlen32 : Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8)) = 32#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len]
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hpkv,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, lift, hlen32,
        hloop, henc, Array.Insts.CoreConvertAsRefSlice.as_ref, htoVec,
        alloc.vec.FromBoxSliceVec.from, hsCt, hctSer, Aeneas.Std.bind_ok]
      rfl
    unfold codeEncaps
    rw [Copy.returnedOr_of_eq_ok
      (by rw [he]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
  choose E hE using hE
  exact ⟨E, fun r r₂ k₂ hd => hE k₂ r r₂ hd⟩

open kem.KeyPublic.encapsulate.closure.Insts in
/-- With a key of a length other than 1568 bytes, under `LibcruxPublicKeyTryFrom`, Kyber
encapsulation returns one error that depends only on the key, and the unchanged state. -/
theorem codeEncaps_badLength (hPkFrom : LibcruxPublicKeyTryFrom) {R : Type}
    (crng : rand_core_1.CryptoRng R) (pk : PQPub) (hlen : pk.key_data.data.length ≠ 1568) :
    ∃ e, ∀ r : R, codeEncaps crng pk r = (.error e, r) := by
  refine ⟨.BadKEMKeyLength pk.key_type pk.key_data.data.len, fun r => ?_⟩
  have hb := kyberEncapsBadLength_of_libcrux hPkFrom crng pk.key_data r hlen
  have he : kem.KeyPublic.encapsulate crng pk r =
      .ok (.Err (.BadKEMKeyLength pk.key_type pk.key_data.data.len), r) := by
    unfold kem.KeyPublic.encapsulate
    rw [hb, Aeneas.Std.bind_ok]
    simp [core.result.Result.map_err,
      CoreOpsFunctionFnOnceTupleBadKEMKeyLengthSignalProtocolError.call_once,
      kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Aeneas.Std.bind_ok]
  unfold codeEncaps
  rw [Copy.returnedOr_of_eq_ok
    (by rw [he]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]

/-! ### One draw query of `GenFreshExp` -/

/-- The answer and the successor state of the threaded oracle of `GenFreshExp` on the query
`(pk, wantEncaps)` at the state `r`. -/
def realStep (P : Params Rand Msg C IdC IdK) (pk : PQPub) (wantEncaps : GenAns → Bool)
    (r : Rand) : (GenAns × Option EncAns) × Rand :=
  let gr := codeGenerate P.rngInst P.cryptoRngInst r
  if wantEncaps gr.1 then
    match gr.1 with
    | .ok _ =>
        let er := codeEncaps P.cryptoRngInst pk gr.2
        ((gr.1, some er.1), er.2)
    | .error e => ((.error e, some (.error e)), gr.2)
  else ((gr.1, none), gr.2)

/-- The answer of the fresh oracle of `GenFreshExp` on the query `(pk, wantEncaps)` when the fresh
state is `r`: Alice's draw on `r`, with the encapsulation masked unless `wantEncaps` holds. -/
def maskedDraw (P : Params Rand Msg C IdC IdK) (pk : PQPub) (wantEncaps : GenAns → Bool)
    (r : Rand) : GenAns × Option EncAns :=
  let z := codeAliceDraw P pk r
  (z.1, if wantEncaps z.1 then some z.2 else none)

private theorem stateT_run_get' {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

private theorem stateT_run_set' {σ : Type} {m : Type → Type} [Monad m] (s' s : σ) :
    (StateT.set s' : StateT σ m PUnit).run s = pure ((), s') := rfl

/-- The threaded oracle is the deterministic `realStep`. -/
theorem genFreshImpl_true_run (P : Params Rand Msg C IdC IdK) (pk : PQPub)
    (wantEncaps : GenAns → Bool) (r : Rand) :
    (genFreshImpl P true (pk, wantEncaps)).run r = pure (realStep P pk wantEncaps r) := by
  unfold genFreshImpl realStep
  simp only [↓reduceIte, get, MonadStateOf.get, getThe, set, MonadStateOf.set, StateT.run_bind,
    stateT_run_get', pure_bind]
  split
  · split <;> simp [stateT_run_set', *]
  · simp [stateT_run_set', *]

/-- The fresh oracle draws a fresh state and answers `maskedDraw`, keeping the game state. -/
theorem genFreshImpl_false_run (P : Params Rand Msg C IdC IdK) (pk : PQPub)
    (wantEncaps : GenAns → Bool) (R : Rand) :
    (genFreshImpl P false (pk, wantEncaps)).run R =
      (fun r => (maskedDraw P pk wantEncaps r, R)) <$> P.coins := by
  simp [genFreshImpl, maskedDraw, StateT.lift, StateT.run, map_eq_bind_pure_comp, bind_assoc]

/-- A draw records the encapsulation bytes exactly when it was asked to. -/
theorem drawStep_isSome {R : Type} {core : rand_core_1.RngCore R} {b : Bool} {r r' : R}
    {y : Key × Option Key} (h : drawStep core b r = .ok (y, r')) : y.2.isSome = b := by
  unfold drawStep at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨⟨r₁, s⟩, -, h⟩ := h
  simp only [uncurry_apply_pair] at h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_tc_eq, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp only [↓reduceIte, bind_eq_ok_iff] at h
    obtain ⟨⟨k₂, r₂⟩, -, h⟩ := h
    simp only [uncurry_apply_pair, pure_tc_eq, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

/-- The first array of a draw is the one that `fill_bytes` writes. -/
theorem drawStep_fst {R : Type} {core : rand_core_1.RngCore R} {b : Bool} {r r' : R}
    {y : Key × Option Key} (h : drawStep core b r = .ok (y, r')) :
    ∃ r₁ s, core.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice = .ok (r₁, s) ∧
      y.1 = Array.from_slice (Array.repeat 32#usize 0#u8) s := by
  unfold drawStep at h
  simp only [bind_eq_ok_iff] at h
  obtain ⟨⟨r₁, s⟩, hf, h⟩ := h
  refine ⟨r₁, s, hf, ?_⟩
  simp only [uncurry_apply_pair] at h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_tc_eq, Result.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp only [↓reduceIte, bind_eq_ok_iff] at h
    obtain ⟨⟨k₂, r₂⟩, -, h⟩ := h
    simp only [uncurry_apply_pair, pure_tc_eq, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

/-- Under the key-generation and encapsulation contracts, one draw query is a function of one raw
draw: for some branch rule `c` on the bytes of `fill_bytes`, whenever `drawStep` with the bit
`c k₁` returns the draw `y` and state `r'`, the threaded oracle answers `ans y` and moves to `r'`,
and the masked fresh answer on the same state is `ans y`. -/
theorem drawQuery_char (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (P : Params Rand Msg C IdC IdK) (pk : PQPub) (wantEncaps : GenAns → Bool) :
    ∃ (c : Key → Bool) (ans : Key × Option Key → GenAns × Option EncAns),
      ∀ (r r' : Rand) (y : Key × Option Key),
        drawStep P.cryptoRngInst.RngCoreInst (c y.1) r = .ok (y, r') →
          realStep P pk wantEncaps r = (ans y, r') ∧ maskedDraw P pk wantEncaps r = ans y := by
  obtain ⟨G, hG⟩ := codeGenerate_of_fill_bytes hX P.rngInst P.cryptoRngInst
  let g : Key → GenAns := fun k => .ok (ecRep (G k))
  by_cases hlen : pk.key_data.data.length = 1568
  · obtain ⟨E, hE⟩ := codeEncaps_of_drawLowBytes32 hPkFrom hEncL hCtRef P.cryptoRngInst pk hlen
    refine ⟨fun k => wantEncaps (g k), fun y => (g y.1, if wantEncaps (g y.1) then
      some (match y.2 with | some k₂ => E k₂ | none => .error .InvalidKeyAgreement) else none),
      fun r r' y hy => ?_⟩
    obtain ⟨r₁, s, hf, hy1⟩ := drawStep_fst hy
    have hgen := hG r r₁ s hf
    rw [← hy1] at hgen
    have hsome := drawStep_isSome hy
    unfold drawStep at hy
    simp only [bind_eq_ok_iff] at hy
    obtain ⟨⟨r₁', s'⟩, hf', hy⟩ := hy
    rw [hf] at hf'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    simp only [uncurry_apply_pair] at hy
    rcases y with ⟨k₁, o⟩
    dsimp only at hy1 hgen hsome hy ⊢
    subst hy1
    cases hw : wantEncaps (g (Array.from_slice (Array.repeat 32#usize 0#u8) s))
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, pure_tc_eq, Result.ok.injEq,
        Prod.mk.injEq, true_and] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [realStep, maskedDraw, codeAliceDraw, hgen, g, hw]
    · simp only [hw, ↓reduceIte, bind_eq_ok_iff] at hy
      obtain ⟨⟨k₂, r₂⟩, hd, hy⟩ := hy
      simp only [uncurry_apply_pair, pure_tc_eq, Result.ok.injEq, Prod.mk.injEq, true_and] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have henc := hE r₁ r₂ k₂ hd
      simp [realStep, maskedDraw, codeAliceDraw, hgen, g, hw, henc]
  · obtain ⟨e, he⟩ := codeEncaps_badLength hPkFrom P.cryptoRngInst pk hlen
    refine ⟨fun _ => false, fun y => (g y.1, if wantEncaps (g y.1) then some (.error e) else none),
      fun r r' y hy => ?_⟩
    obtain ⟨r₁, s, hf, hy1⟩ := drawStep_fst hy
    have hgen := hG r r₁ s hf
    rw [← hy1] at hgen
    unfold drawStep at hy
    simp only [bind_eq_ok_iff] at hy
    obtain ⟨⟨r₁', s'⟩, hf', hy⟩ := hy
    rw [hf] at hf'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, pure_tc_eq, Result.ok.injEq,
      Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    cases hw : wantEncaps (g (Array.from_slice (Array.repeat 32#usize 0#u8) s)) <;>
      simp [realStep, maskedDraw, codeAliceDraw, hgen, g, hw, he]

/-! ### Weighted sums over generator states

The proof of `genFreshAdvantage_eq_zero_of_fresh` runs the threaded oracle on a weight `w` over
generator states rather than on a distribution. `WeightFresh core w m` says that, under `w`, every
list `h` of at most `m` draws has the mass of independent uniform arrays. One draw query pushes
`w` forward to a weight `stepWeight core c w y` for each raw draw `y`, which again satisfies the
invariant for one draw fewer. -/

open Classical in
/-- The number of 32-byte arrays in a list of draws. -/
private def drawsWeight (h : List (Key × Option Key)) : ℕ :=
  h.length + (h.filterMap Prod.snd).length

open Classical in
/-- Under the weight `w`, every list of at most `m` draws has the mass of independent uniform
arrays. -/
private def WeightFresh {R : Type} (core : rand_core_1.RngCore R) (w : R → ℝ≥0∞) (m : ℕ) :
    Prop :=
  ∀ h : List (Key × Option Key), h.length ≤ m →
    ∑' r, w r * (if drawSchedule core (h.map fun y => y.2.isSome) r = .ok h then 1 else 0) =
      (∑' r, w r) * (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight h

open Classical in
/-- The weight of the successor states after the raw draw `y` with branch rule `c`. -/
private def stepWeight {R : Type} (core : rand_core_1.RngCore R) (c : Key → Bool)
    (w : R → ℝ≥0∞) (y : Key × Option Key) (r' : R) : ℝ≥0∞ :=
  ∑' r, w r * (if drawStep core (c y.1) r = .ok (y, r') then 1 else 0)

open Classical in
/-- The sum of `Ψ` over the raw draw of `r` with branch rule `c`. -/
private def stepSum {R : Type} (core : rand_core_1.RngCore R) (c : Key → Bool) (r : R)
    (Ψ : Key × Option Key → R → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' y, ∑' r', (if drawStep core (c y.1) r = .ok (y, r') then 1 else 0) * Ψ y r'

private theorem drawSchedule_cons_iff {R : Type} (core : rand_core_1.RngCore R) (b : Bool)
    (bs : List Bool) (r : R) (y : Key × Option Key) (ys : List (Key × Option Key)) :
    drawSchedule core (b :: bs) r = .ok (y :: ys) ↔
      ∃ r', drawStep core b r = .ok (y, r') ∧ drawSchedule core bs r' = .ok ys := by
  simp only [drawSchedule, bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨y', r'⟩, h1, h2⟩
    simp only [uncurry_apply_pair, bind_eq_ok_iff] at h2
    obtain ⟨ys', h3, h4⟩ := h2
    simp only [pure_tc_eq, Result.ok.injEq, List.cons.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨r', h1, h3⟩
  · rintro ⟨r', h1, h2⟩
    exact ⟨(y, r'), h1, by simp [uncurry_apply_pair, h2, pure_tc_eq]⟩

private theorem drawStep_unique {R : Type} {core : rand_core_1.RngCore R} {c : Key → Bool}
    {r r₁ r₂ : R} {y y' : Key × Option Key}
    (h : drawStep core (c y.1) r = .ok (y, r₁)) (h' : drawStep core (c y'.1) r = .ok (y', r₂)) :
    y' = y ∧ r₂ = r₁ := by
  obtain ⟨a, s, hf, hs⟩ := drawStep_fst h
  obtain ⟨a', s', hf', hs'⟩ := drawStep_fst h'
  rw [hf] at hf'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hf'
  obtain ⟨-, rfl⟩ := hf'
  have e : y'.1 = y.1 := hs'.trans hs.symm
  rw [e, h] at h'
  simp only [Result.ok.injEq, Prod.mk.injEq] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

open Classical in
private theorem tsum_ite_ok {R : Type} (x : Result ((Key × Option Key) × R))
    (y : Key × Option Key) (f : R → ℝ≥0∞) :
    ∑' r', (if x = .ok (y, r') then 1 else 0) * f r' =
      ∑' r', if x = .ok (y, r') then f r' else 0 := by
  congr 1; funext r'; split <;> simp

open Classical in
private theorem stepSum_of_ok {R : Type} {core : rand_core_1.RngCore R} {c : Key → Bool}
    {r r₀ : R} {y₀ : Key × Option Key} (h : drawStep core (c y₀.1) r = .ok (y₀, r₀))
    (Ψ : Key × Option Key → R → ℝ≥0∞) : stepSum core c r Ψ = Ψ y₀ r₀ := by
  unfold stepSum
  rw [tsum_eq_single y₀]
  · rw [tsum_eq_single r₀]
    · simp [h]
    · intro r' hr'
      have : drawStep core (c y₀.1) r ≠ .ok (y₀, r') := by
        rw [h]; simp only [ne_eq, Result.ok.injEq, Prod.mk.injEq, true_and]
        exact fun e => hr' e.symm
      simp [this]
  · intro y hy
    apply tsum_eq_zero_iff.mpr
    intro r'
    have : drawStep core (c y.1) r ≠ .ok (y, r') := fun h' => hy (drawStep_unique h h').1
    simp [this]

open Classical in
private theorem stepSum_of_none {R : Type} {core : rand_core_1.RngCore R} {c : Key → Bool}
    {r : R} (h : ∀ (y : Key × Option Key) (r' : R), drawStep core (c y.1) r ≠ .ok (y, r'))
    (Ψ : Key × Option Key → R → ℝ≥0∞) : stepSum core c r Ψ = 0 := by
  unfold stepSum
  simp [h]

open Classical in
private theorem tsum_mul_stepSum {R : Type} (core : rand_core_1.RngCore R) (c : Key → Bool)
    (w : R → ℝ≥0∞) (Ψ : Key × Option Key → R → ℝ≥0∞) :
    ∑' r, w r * stepSum core c r Ψ = ∑' y, ∑' r', stepWeight core c w y r' * Ψ y r' := by
  unfold stepSum stepWeight
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [tsum_comm]
  refine tsum_congr fun r' => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun r => ?_
  ring

open Classical in
/-- The total weight after the raw draw `y`. -/
private theorem tsum_stepWeight {R : Type} {core : rand_core_1.RngCore R} {w : R → ℝ≥0∞}
    {m : ℕ} (hw : WeightFresh core w m) (hm : 1 ≤ m) (c : Key → Bool) (y : Key × Option Key) :
    ∑' r', stepWeight core c w y r' =
      if c y.1 = y.2.isSome then
        (∑' r, w r) * (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight [y]
      else 0 := by
  unfold stepWeight
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have hone : ∀ r, ∑' r', (if drawStep core (c y.1) r = .ok (y, r') then (1 : ℝ≥0∞) else 0) =
      if drawSchedule core [y.2.isSome] r = .ok [y] ∧ c y.1 = y.2.isSome then 1 else 0 := by
    intro r
    by_cases hx : ∃ r₀, drawStep core (c y.1) r = .ok (y, r₀)
    · obtain ⟨r₀, h₀⟩ := hx
      have hc := drawStep_isSome h₀
      rw [tsum_eq_single r₀]
      · rw [ite_eq_left h₀, ite_eq_left]
        refine ⟨(drawSchedule_cons_iff core _ [] r y []).mpr ⟨r₀, hc ▸ h₀, rfl⟩, hc.symm⟩
      · intro r' hr'
        rw [ite_eq_right]
        rw [h₀]; simp only [Result.ok.injEq, Prod.mk.injEq, true_and]; exact fun e => hr' e.symm
    · push Not at hx
      simp only [hx, ↓reduceIte, tsum_zero]
      rw [ite_eq_right]
      rintro ⟨hs, hc⟩
      obtain ⟨r', h1, -⟩ := (drawSchedule_cons_iff core _ [] r y []).mp hs
      exact hx r' (hc ▸ h1)
  simp_rw [hone]
  by_cases hc : c y.1 = y.2.isSome
  · simp only [hc, and_true, ↓reduceIte]
    exact hw [y] (by simpa using hm)
  · simp [hc]

open Classical in
private theorem tsum_consistent_weight (c : Key → Bool) :
    ∑' y : Key × Option Key,
      (if c y.1 = y.2.isSome then (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight [y] else 0) = 1 := by
  have hN0 : (Fintype.card Key : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hNt : (Fintype.card Key : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [tsum_prod', tsum_fintype]
  have hk : ∀ k : Key, ∑' o : Option Key,
      (if c k = o.isSome then (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight [(k, o)] else 0) =
        (Fintype.card Key : ℝ≥0∞)⁻¹ := by
    intro k
    rw [tsum_fintype, Fintype.sum_option]
    have hw1 : ∀ k₂ : Key, drawsWeight [(k, some k₂)] = 2 := fun _ => rfl
    have hw0 : drawsWeight [(k, none)] = 1 := rfl
    cases hck : c k
    · simp [hw0]
    · simp only [Option.isSome_none, Bool.true_eq_false, ↓reduceIte, zero_add,
        Option.isSome_some, hw1]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two, ← mul_assoc,
        ENNReal.mul_inv_cancel hN0 hNt, one_mul]
  simp_rw [hk]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hN0 hNt]

open Classical in
/-- Under the invariant, the states on which the raw draw faults have weight `0`. -/
private theorem weight_eq_zero_of_fault {R : Type} {core : rand_core_1.RngCore R}
    {w : R → ℝ≥0∞} {m : ℕ} (hw : WeightFresh core w m) (hm : 1 ≤ m) (hfin : ∑' r, w r ≠ ⊤)
    (c : Key → Bool) (r : R)
    (hr : ∀ (y : Key × Option Key) (r' : R), drawStep core (c y.1) r ≠ .ok (y, r')) :
    w r = 0 := by
  have hok : ∑' r, w r * stepSum core c r (fun _ _ => 1) = ∑' r, w r := by
    rw [tsum_mul_stepSum]
    simp_rw [mul_one, tsum_stepWeight hw hm]
    simp_rw [fun y => show (if c y.1 = y.2.isSome then
        (∑' r, w r) * (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight [y] else 0) =
        (∑' r, w r) * (if c y.1 = y.2.isSome then
          (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight [y] else 0) by split <;> simp]
    rw [ENNReal.tsum_mul_left, tsum_consistent_weight, mul_one]
  let T : R → ℝ≥0∞ := fun r =>
    if ∃ (y : Key × Option Key) (r' : R), drawStep core (c y.1) r = .ok (y, r') then 0 else 1
  have hsplit : ∀ r, w r = w r * stepSum core c r (fun _ _ => 1) + w r * T r := by
    intro r
    by_cases hx : ∃ (y : Key × Option Key) (r' : R), drawStep core (c y.1) r = .ok (y, r')
    · obtain ⟨y, r', h⟩ := hx
      have hT : T r = 0 := ite_eq_left ⟨y, r', h⟩
      rw [stepSum_of_ok h, hT, mul_one, mul_zero, add_zero]
    · have hT : T r = 1 := ite_eq_right hx
      push Not at hx
      rw [stepSum_of_none hx, hT, mul_zero, mul_one, zero_add]
  have htot : ∑' r, w r + ∑' r, w r * T r = ∑' r, w r + 0 := by
    rw [add_zero]
    conv_rhs => rw [tsum_congr hsplit]
    rw [tsum_add, hok]
  have hT : ∑' r, w r * T r = 0 := (ENNReal.add_right_inj hfin).mp htot
  have := tsum_eq_zero_iff.mp hT r
  have hTr : T r = 1 := ite_eq_right (by push Not; exact hr)
  simpa [hTr] using this

open Classical in
/-- Decomposition of a weighted sum along one raw draw. -/
private theorem tsum_decompose {R : Type} {core : rand_core_1.RngCore R} {w : R → ℝ≥0∞}
    {m : ℕ} (hw : WeightFresh core w m) (hm : 1 ≤ m) (hfin : ∑' r, w r ≠ ⊤)
    (c : Key → Bool) (Φ : R → ℝ≥0∞) (Ψ : Key × Option Key → R → ℝ≥0∞)
    (hΦ : ∀ (r r' : R) (y : Key × Option Key), drawStep core (c y.1) r = .ok (y, r') →
      Φ r = Ψ y r') :
    ∑' r, w r * Φ r = ∑' y, ∑' r', stepWeight core c w y r' * Ψ y r' := by
  rw [← tsum_mul_stepSum]
  refine tsum_congr fun r => ?_
  by_cases hx : ∃ (y : Key × Option Key) (r' : R), drawStep core (c y.1) r = .ok (y, r')
  · obtain ⟨y, r', h⟩ := hx
    rw [stepSum_of_ok h, hΦ r r' y h]
  · push Not at hx
    rw [weight_eq_zero_of_fault hw hm hfin c r hx, zero_mul, zero_mul]

open Classical in
/-- The invariant passes to the weight after one raw draw, for one draw fewer. -/
private theorem weightFresh_step {R : Type} {core : rand_core_1.RngCore R} {w : R → ℝ≥0∞}
    {m : ℕ} (hw : WeightFresh core w (m + 1)) (c : Key → Bool) (y : Key × Option Key) :
    WeightFresh core (stepWeight core c w y) m := by
  intro h hh
  have hone : ∀ r, ∑' r', (if drawStep core (c y.1) r = .ok (y, r') then (1 : ℝ≥0∞) else 0) *
      (if drawSchedule core (h.map fun y => y.2.isSome) r' = .ok h then 1 else 0) =
      if drawSchedule core (y.2.isSome :: h.map fun y => y.2.isSome) r = .ok (y :: h) ∧
        c y.1 = y.2.isSome then 1 else 0 := by
    intro r
    by_cases hx : ∃ r₀, drawStep core (c y.1) r = .ok (y, r₀)
    · obtain ⟨r₀, h₀⟩ := hx
      have hc := drawStep_isSome h₀
      have h₀' : drawStep core y.2.isSome r = .ok (y, r₀) := hc ▸ h₀
      rw [tsum_eq_single r₀]
      · rw [ite_eq_left h₀, one_mul]
        by_cases hs : drawSchedule core (h.map fun y => y.2.isSome) r₀ = .ok h
        · rw [ite_eq_left hs, ite_eq_left]
          exact ⟨(drawSchedule_cons_iff core _ _ r y h).mpr ⟨r₀, h₀', hs⟩, hc.symm⟩
        · rw [ite_eq_right hs, ite_eq_right]
          rintro ⟨hs', -⟩
          obtain ⟨r₁, h1, h2⟩ := (drawSchedule_cons_iff core _ _ r y h).mp hs'
          rw [h₀'] at h1
          simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h1
          exact hs (h1 ▸ h2)
      · intro r' hr'
        rw [ite_eq_right, zero_mul]
        rw [h₀]; simp only [Result.ok.injEq, Prod.mk.injEq, true_and]; exact fun e => hr' e.symm
    · push Not at hx
      simp only [hx, ↓reduceIte, zero_mul, tsum_zero]
      rw [ite_eq_right]
      rintro ⟨hs, hc⟩
      obtain ⟨r', h1, -⟩ := (drawSchedule_cons_iff core _ _ r y h).mp hs
      exact hx r' (hc ▸ h1)
  have hL : ∑' r', stepWeight core c w y r' *
      (if drawSchedule core (h.map fun y => y.2.isSome) r' = .ok h then 1 else 0) =
      ∑' r, w r * (if drawSchedule core (y.2.isSome :: h.map fun y => y.2.isSome) r =
        .ok (y :: h) ∧ c y.1 = y.2.isSome then 1 else 0) := by
    unfold stepWeight
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    exact tsum_congr fun r => by rw [hone r]
  rw [hL, tsum_stepWeight hw (by omega) c y]
  by_cases hc : c y.1 = y.2.isSome
  · simp only [hc, and_true, ↓reduceIte]
    have := hw (y :: h) (by simpa using hh)
    simp only [List.map_cons] at this
    rw [this, mul_assoc, ← pow_add]
    congr 2
    rcases y with ⟨k, _ | k₂⟩ <;> simp [drawsWeight] <;> omega
  · simp [hc]

private theorem WeightFresh.mono {R : Type} {core : rand_core_1.RngCore R} {w : R → ℝ≥0∞}
    {m n : ℕ} (hw : WeightFresh core w m) (hnm : n ≤ m) : WeightFresh core w n :=
  fun h hh => hw h (hh.trans hnm)

/-! ### Simulating one query of `GenFreshExp` -/

/-- The world `real` of `GenFreshExp`, run from the state `R`. -/
private abbrev worldRun (P : Params Rand Msg C IdC IdK) (real : Bool) {α : Type}
    (oa : OracleComp GenFreshSpec α) (R : Rand) : ProbComp α :=
  (simulateQ (AEAD.withUnif (genFreshImpl P real)) oa).run' R

/-- A uniform query runs the same way in both worlds and leaves the state alone. -/
private theorem worldRun_inl (P : Params Rand Msg C IdC IdK) (real : Bool) {α : Type}
    (u : unifSpec.Domain) (cont : unifSpec.Range u → OracleComp GenFreshSpec α) (R : Rand) :
    worldRun P real (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inl u)) >>= cont) R =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun x =>
        worldRun P real (cont x) R := by
  unfold worldRun
  rw [simulateQ_bind, simulateQ_query]
  simp only [StateT.run'_eq, StateT.run_bind, AEAD.withUnif, QueryImpl.liftTarget]
  simp [liftM, monadLift, MonadLift.monadLift, map_bind]

/-- A draw query of the threaded world takes the deterministic `realStep`. -/
private theorem worldRun_inr_true (P : Params Rand Msg C IdC IdK) {α : Type} (pk : PQPub)
    (wantEncaps : GenAns → Bool) (cont : GenAns × Option EncAns → OracleComp GenFreshSpec α)
    (r : Rand) :
    worldRun P true
        (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont) r =
      worldRun P true (cont (realStep P pk wantEncaps r).1) (realStep P pk wantEncaps r).2 := by
  unfold worldRun
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  have hq : ((AEAD.withUnif (genFreshImpl P true)) (Sum.inr (pk, wantEncaps))).run r =
      pure (realStep P pk wantEncaps r) := by
    simp only [AEAD.withUnif, QueryImpl.add_apply_inr]
    exact genFreshImpl_true_run P pk wantEncaps r
  simp only [StateT.run'_eq, StateT.run_bind, hq, pure_bind]

/-- A draw query of the fresh world draws a fresh state and keeps the game state. -/
private theorem worldRun_inr_false (P : Params Rand Msg C IdC IdK) {α : Type} (pk : PQPub)
    (wantEncaps : GenAns → Bool) (cont : GenAns × Option EncAns → OracleComp GenFreshSpec α)
    (R : Rand) :
    worldRun P false
        (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont) R =
      P.coins >>= fun r => worldRun P false (cont (maskedDraw P pk wantEncaps r)) R := by
  unfold worldRun
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  have hq : ((AEAD.withUnif (genFreshImpl P false)) (Sum.inr (pk, wantEncaps))).run R =
      (fun r => (maskedDraw P pk wantEncaps r, R)) <$> P.coins := by
    simp only [AEAD.withUnif, QueryImpl.add_apply_inr]
    exact genFreshImpl_false_run P pk wantEncaps R
  simp only [StateT.run'_eq, StateT.run_bind, hq, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, pure_bind]

/-! ### The weighted induction -/

/-- The mass that `P.coins` gives the state `r`. -/
private def coinsWeight (P : Params Rand Msg C IdC IdK) (r : Rand) : ℝ≥0∞ :=
  Pr{let x ← P.coins}[x = r]

open Classical in
/-- On every weight that satisfies the invariant for the query bound of `oa`, the weighted
threaded world gives each output the weighted mass of the fresh world. -/
private theorem weighted_real_eq_ideal (hX : X25519SecretContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hEncL : LibcruxKyberEncapsTotal)
    (hCtRef : LibcruxCiphertextAsRef) (P : Params Rand Msg C IdC IdK) (R₀ : Rand) {α : Type}
    (oa : OracleComp GenFreshSpec α) :
    ∀ (m : ℕ), oa.IsQueryBoundP (· matches Sum.inr _) m →
    ∀ (w : Rand → ℝ≥0∞), WeightFresh P.cryptoRngInst.RngCoreInst w m → ∑' r, w r ≠ ⊤ →
    (1 ≤ m → WeightFresh P.cryptoRngInst.RngCoreInst (coinsWeight P) 1) → ∀ z : α,
    ∑' r, w r * Pr{let x ← worldRun P true oa r}[x = z] =
      (∑' r, w r) * Pr{let x ← worldRun P false oa R₀}[x = z] := by
  have hN0 : (Fintype.card Key : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro m _ w _ _ _ z
    simp only [worldRun, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    exact ENNReal.tsum_mul_right
  | query_bind q cont ih =>
    intro m hb w hw hfin h₀ z
    cases q with
    | inl u =>
      simp only [isQueryBoundP_query_bind_iff] at hb
      have hb' : ∀ x, (cont x).IsQueryBoundP (· matches Sum.inr _) m := fun x => by
        simpa using hb.2 x
      simp_rw [worldRun_inl, prEvent_bind_tsum]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [mul_left_comm, ← ih x m (hb' x) w hw hfin h₀ z, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun r => by ring
    | inr req =>
      rcases req with ⟨pk, wantEncaps⟩
      simp only [isQueryBoundP_query_bind_iff] at hb
      have hpos : 0 < m := by
        rcases hb.1 with h | h
        · simp at h
        · exact h
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hb' : ∀ x, (cont x).IsQueryBoundP (· matches Sum.inr _) m' := fun x => by
        simpa using hb.2 x
      have hw₀ := h₀ (by omega)
      have hsum₀ : ∑' r, coinsWeight P r = 1 := tsum_prEvent_one P.coins
      obtain ⟨c, ans, hchar⟩ := drawQuery_char hX hPkFrom hEncL hCtRef P pk wantEncaps
      let I : Key × Option Key → ℝ≥0∞ := fun y =>
        Pr{let x ← worldRun P false (cont (ans y)) R₀}[x = z]
      simp_rw [worldRun_inr_true]
      rw [worldRun_inr_false, prEvent_bind_tsum]
      rw [tsum_decompose hw (by omega) hfin c _
        (fun y r' => Pr{let x ← worldRun P true (cont (ans y)) r'}[x = z]) ?real]
      case real =>
        intro r r' y hy
        rw [(hchar r r' y hy).1]
      change _ = _ * ∑' r, coinsWeight P r * _
      rw [tsum_decompose hw₀ le_rfl (by rw [hsum₀]; exact ENNReal.one_ne_top) c _
        (fun y _ => I y) ?ideal]
      case ideal =>
        intro r r' y hy
        rw [(hchar r r' y hy).2]
      have hih : ∀ y, ∑' r', stepWeight P.cryptoRngInst.RngCoreInst c w y r' *
          Pr{let x ← worldRun P true (cont (ans y)) r'}[x = z] =
          (∑' r', stepWeight P.cryptoRngInst.RngCoreInst c w y r') * I y := by
        intro y
        have hfin' : ∑' r', stepWeight P.cryptoRngInst.RngCoreInst c w y r' ≠ ⊤ := by
          rw [tsum_stepWeight hw (by omega) c y]
          split
          · exact ENNReal.mul_ne_top hfin (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hN0))
          · exact ENNReal.zero_ne_top
        exact ih (ans y) m' (hb' _) _ (weightFresh_step hw c y) hfin' (fun _ => hw₀) z
      simp_rw [hih, ENNReal.tsum_mul_right, tsum_stepWeight hw (by omega) c,
        tsum_stepWeight hw₀ le_rfl c, hsum₀, one_mul]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      split <;> ring

/-! ### From `CoinsDrawsFresh` to the weight invariant -/

private theorem run_liftM_bind {α β : Type} (mx : ProbComp α)
    (g : α → RustOracleComp unifSpec β) :
    ExceptT.run ((liftM mx : RustOracleComp unifSpec α) >>= g) =
      mx >>= fun a => ExceptT.run (g a) := by
  rw [ExceptT.run_bind]
  change (ExceptT.lift _ : RustOracleComp unifSpec α).run >>= _ = _
  rw [ExceptT.run_lift]
  simp [map_eq_bind_pure_comp, bind_assoc]

open Classical in
private theorem prEvent_liftResult_run {β : Type} (x : Result β) (b : β) :
    Pr{let e ← (liftResult x : RustOracleComp unifSpec β).run}[e = Except.ok b] =
      if x = .ok b then 1 else 0 := by
  cases x using Result.cases with
  | ret a =>
    simp only [liftResult_ok, Result.ok.injEq]
    simp [ExceptT.run_pure]
  | vis i k =>
    cases i with
    | fail e =>
      have hne : Result.vis (.fail e) k ≠ (.ok b : Result β) := by
        intro h
        have := congrArg Result.match h
        simp at this
      have hk : Result.vis (.fail e) k = (Result.fail e : Result β) := by
        rw [Result.fail_eq_vis]
        congr
        funext x
        exact x.elim
      rw [ite_eq_right hne, hk, liftResult_fail]
      simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run]
  | div =>
    have hne : (Result.div : Result β) ≠ .ok b := by
      intro h
      have := congrArg Result.match h
      simp at this
    rw [ite_eq_right hne, liftResult_div]
    simp [RustOracleComp.div, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run]

private theorem prEvent_cons_ne {β : Type} {γ : Type} (mb : ProbComp γ)
    (mc : ProbComp (List β)) (f : γ → β) (a : β) (t : List β) (hf : ∀ b, f b ≠ a) :
    Pr{let ys ← (do let b ← mb; let zs ← mc; pure (f b :: zs))}[ys = a :: t] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro x hx hxe
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨b, -, zs, -, rfl⟩ := hx
  simp only [List.cons.injEq] at hxe
  exact hf b hxe.1

private theorem idealSchedule_mass (h : List (Key × Option Key)) :
    Pr{let ys ← idealSchedule (h.map fun y => y.2.isSome)}[ys = h] =
      (Fintype.card Key : ℝ≥0∞)⁻¹ ^ drawsWeight h := by
  induction h with
  | nil => simp [idealSchedule, drawsWeight]
  | cons y t ih =>
    rcases y with ⟨k, _ | k₂⟩
    · simp only [List.map_cons, idealSchedule, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, pure_bind]
      rw [prEvent_bind_tsum, tsum_eq_single k]
      · rw [prEvent_bind_tsum, tsum_eq_single t]
        · rw [ih, SampleableType.prEvent_uniformSample_eq_singleton, prEvent_pure]
          simp only [↓reduceIte, mul_one]
          simp only [drawsWeight, List.length_cons, List.filterMap_cons]
          rw [← pow_succ']
          congr 1
          omega
        · intro ys hys
          simp [hys]
      · intro k' hk'
        rw [mul_eq_zero]; right
        rw [prEvent_bind_tsum]
        simp [hk']
    · simp only [List.map_cons, idealSchedule, Option.isSome_some, ↓reduceIte, bind_map_left]
      rw [prEvent_bind_tsum, tsum_eq_single k]
      · rw [prEvent_bind_tsum, tsum_eq_single k₂]
        · rw [prEvent_bind_tsum, tsum_eq_single t]
          · rw [ih, SampleableType.prEvent_uniformSample_eq_singleton,
              SampleableType.prEvent_uniformSample_eq_singleton, prEvent_pure]
            simp only [↓reduceIte, mul_one]
            simp [drawsWeight]
            ring
          · intro ys hys
            simp [hys]
        · intro b hb
          rw [mul_eq_zero]; right
          rw [prEvent_bind_tsum]
          simp [hb]
      · intro k' hk'
        rw [mul_eq_zero]; right
        exact prEvent_cons_ne _ _ (fun b => (k', some b)) _ _ (fun b h => hk' (congrArg Prod.fst h))

open Classical in
/-- `CoinsDrawsFresh P q` gives the invariant for the weight of `P.coins`. -/
private theorem weightFresh_of_coinsDrawsFresh {P : Params Rand Msg C IdC IdK} {q : ℕ}
    (hFresh : CoinsDrawsFresh P q) :
    WeightFresh P.cryptoRngInst.RngCoreInst (coinsWeight P) q := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  intro h hh
  have hF := hFresh (h.map fun y => y.2.isSome) (by simpa using hh)
  have hpt := congrArg (fun μ => μ {h}) hF
  rw [probOutput_rustRuntime, ← prEvent_eq_evalDist_singleton, idealSchedule_mass] at hpt
  have hsum : ∑' r, coinsWeight P r = 1 := tsum_prEvent_one P.coins
  rw [hsum, one_mul, ← hpt, run_liftM_bind, prEvent_bind_tsum]
  refine tsum_congr fun r => ?_
  unfold coinsWeight
  rw [prEvent_liftResult_run]

/-! ### One draw query -/

/-- With no draw query, a world of `GenFreshExp` does not depend on the world or the state. -/
private theorem worldRun_irrel_of_zero (P : Params Rand Msg C IdC IdK) (real real' : Bool)
    {α : Type} (oa : OracleComp GenFreshSpec α)
    (hz : oa.IsQueryBoundP (· matches Sum.inr _) 0) (R R' : Rand) :
    worldRun P real oa R = worldRun P real' oa R' := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [worldRun]
  | query_bind q cont ih =>
    cases q with
    | inl u =>
      simp only [isQueryBoundP_query_bind_iff] at hz
      rw [worldRun_inl, worldRun_inl]
      congr 1
      funext x
      exact ih x (by simpa using hz.2 x)
    | inr q' =>
      simp only [isQueryBoundP_query_bind_iff] at hz
      rcases hz.1 with hnot | hlt
      · simp at hnot
      · exact absurd hlt (Nat.not_lt_zero _)

/-- The threaded answer to a draw query is the masked fresh answer on the same state. -/
private theorem realStep_fst (P : Params Rand Msg C IdC IdK) (pk : PQPub)
    (wantEncaps : GenAns → Bool) (r : Rand) :
    (realStep P pk wantEncaps r).1 = maskedDraw P pk wantEncaps r := by
  unfold realStep maskedDraw codeAliceDraw
  rcases hg : (codeGenerate P.rngInst P.cryptoRngInst r) with ⟨g, r₁⟩
  cases g <;> dsimp only <;> split <;> rfl

/-- With at most one draw query, the threaded and the fresh worlds of `GenFreshExp` coincide for
every parameter record `P`, so the advantage is `0`: on one state the threaded answer and the
masked fresh answer are the same function of that state (`realStep_fst`), and no later query
reads the state. -/
theorem genFresh_one_draw_eq_zero (P : Params Rand Msg C IdC IdK) (B : GenFreshAdversary P)
    (hB : B.run.IsQueryBoundP (· matches Sum.inr _) 1) :
    genFreshAdvantage P B = 0 := by
  have hsum : ∑' r, coinsWeight P r = 1 := tsum_prEvent_one P.coins
  have key : ∀ {α : Type} (oa : OracleComp GenFreshSpec α),
      oa.IsQueryBoundP (· matches Sum.inr _) 1 → ∀ z : α,
      ∑' R, coinsWeight P R * Pr{let x ← worldRun P true oa R}[x = z] =
        ∑' R, coinsWeight P R * Pr{let x ← worldRun P false oa R}[x = z] := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ z; simp [worldRun]
    | query_bind q cont ih =>
      intro hb z
      cases q with
      | inl u =>
        simp only [isQueryBoundP_query_bind_iff] at hb
        have hb' : ∀ x, (cont x).IsQueryBoundP (· matches Sum.inr _) 1 := fun x => by
          simpa using hb.2 x
        simp_rw [worldRun_inl, prEvent_bind_tsum, ← ENNReal.tsum_mul_left]
        rw [tsum_comm, tsum_comm (f := fun R x => coinsWeight P R * _)]
        refine tsum_congr fun x => ?_
        simp_rw [mul_left_comm (coinsWeight P _), ENNReal.tsum_mul_left]
        rw [ih x (hb' x) z]
      | inr req =>
        rcases req with ⟨pk, wantEncaps⟩
        simp only [isQueryBoundP_query_bind_iff] at hb
        have hb0 : ∀ x, (cont x).IsQueryBoundP (· matches Sum.inr _) 0 := fun x => by
          simpa using hb.2 x
        simp_rw [worldRun_inr_true, worldRun_inr_false, prEvent_bind_tsum, realStep_fst]
        have hirr : ∀ (a : GenAns × Option EncAns) (R R' : Rand) (real : Bool),
            worldRun P real (cont a) R = worldRun P false (cont a) R' :=
          fun a R R' real => worldRun_irrel_of_zero P real false (cont a) (hb0 a) R R'
        obtain ⟨R₀⟩ : Nonempty Rand := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have : ∑' r, coinsWeight P r = 0 := by simp
          rw [hsum] at this
          exact one_ne_zero this
        simp_rw [fun a R => hirr a R R₀ true, fun a R => hirr a R R₀ false]
        rw [ENNReal.tsum_mul_right, hsum, one_mul]
        unfold coinsWeight
        rfl
  unfold genFreshAdvantage
  have hexp : ∀ real, Pr{let b ← GenFreshExp P B real}[b = true] =
      ∑' r, coinsWeight P r * Pr{let b ← worldRun P real B.run r}[b = true] := fun real =>
    prEvent_bind_tsum _ _ _
  rw [hexp true, hexp false, key B.run hB true, sub_self, abs_zero]

/-- Under `CoinsDrawsFresh P q` and the key-generation and encapsulation contracts, every
`GenFresh` adversary that makes at most `q` draw queries has advantage `0`. -/
theorem genFreshAdvantage_eq_zero_of_fresh (P : Params Rand Msg C IdC IdK)
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (B : GenFreshAdversary P) {q : ℕ} (hB : B.run.IsQueryBoundP (· matches Sum.inr _) q)
    (hFresh : CoinsDrawsFresh P q) :
    genFreshAdvantage P B = 0 := by
  have hw₀ : WeightFresh P.cryptoRngInst.RngCoreInst (coinsWeight P) q :=
    weightFresh_of_coinsDrawsFresh hFresh
  have hsum : ∑' r, coinsWeight P r = 1 := tsum_prEvent_one P.coins
  have hmain := fun R₀ => weighted_real_eq_ideal hX hPkFrom hEncL hCtRef P R₀ B.run q hB
    (coinsWeight P) hw₀ (by rw [hsum]; exact ENNReal.one_ne_top) (fun hq => hw₀.mono hq) true
  have hideal : ∀ R₀, Pr{let b ← worldRun P false B.run R₀}[b = true] =
      ∑' r, coinsWeight P r * Pr{let b ← worldRun P true B.run r}[b = true] := by
    intro R₀
    rw [hmain R₀, hsum, one_mul]
  have hexp : ∀ real, Pr{let b ← GenFreshExp P B real}[b = true] =
      ∑' r, coinsWeight P r * Pr{let b ← worldRun P real B.run r}[b = true] := fun real =>
    prEvent_bind_tsum _ _ _
  unfold genFreshAdvantage
  rw [hexp true, hexp false]
  simp_rw [hideal]
  rw [ENNReal.tsum_mul_right, hsum, one_mul, sub_self, abs_zero]

/-- The reduction `genRed` has generator advantage `0` under
`CoinsDrawsFresh P (max 1 β.ch.challenges)`, by `genFreshAdvantage_eq_zero_of_fresh` and the
query bound `genRed_within`. -/
theorem genFreshAdvantage_genRed_eq_zero [DecidableEq Msg] (P : Params Rand Msg C IdC IdK)
    (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (A' : AKE.UAKE.Adversary
      (Protocols.Models.PQXDHGen.UAKE.uakeInitiator (codeOps P.withCodeKeygen) P.aead prm
        msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A'.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    genFreshAdvantage P (genRed P prm msg hasOPK kind A') = 0 :=
  genFreshAdvantage_eq_zero_of_fresh P hX hPkFrom hEncL hCtRef _
    (genRed_within P prm msg hasOPK kind A' β hβ) (hFresh.mono (le_max_right 1 _))

end

end Protocols.PQXDH

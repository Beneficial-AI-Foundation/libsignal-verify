/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.PQXDH.Security
import Protocols.PQXDH.Security.Full
import Protocols.PQXDH.Correctness
import Protocols.Models.PQXDHGen.Security.Fixtures
import ProtocolsTest.PQXDH.CallerFaultFixtures
import ProtocolsTest.PQXDH.PremiseFixtures

/-!
# Fixtures for the code-side PQXDH security theorems

This file exercises the definitions, premises, non-triviality, completion, generator game,
unbounded-adversary inversion, replay store, and partnering properties of the code-side PQXDH
security stack. Each mandatory named fixture theorem carries an individual `#guard_msgs` axiom
check confirming that its closure is free of `sorryAx`, so its proof, including the helpers it uses,
invokes no deferred lemma.

For the generator contract `CoinsDrawsFresh`, the fixtures show that a buffer of `160 * q` bytes
satisfies it for `q` draws (`coinsDrawsFresh_buf`), that a buffer of at most 192 bytes fails it for
two draws (`not_coinsDrawsFresh_buf_le_192`), that a two-query adversary mixing both kinds of draw
and comparing the two Booleans `privByte1Zero` (whether byte 1 of each sampled private key is zero)
has generator advantage `0` on 320 bytes (`mixedProbe_advantage_zero`), and that the one-draw
contract `CoinsDrawsUniform` alone does not bound the standalone `GenFresh` game
(`twoDrawAttack_advantage`). The premise records `ExtractedContracts` and `ExtractedKEMContracts`
are built at the toy parameters (`jointSat_dh`, `jointSat_kem`, `invertA_premises`). The five
all-adversary game bounds of the two ε-form corollaries hold with `ε = 1` for every `P`, with no
hypothesis (`eps_one_premises`). Assuming the same outside-crate contracts as `jointSat_dh` and
`jointSat_kem`, the toy fixtures therefore satisfy the combined premises of the corollaries
(`jointSat_dh_eps`, `jointSat_kem_eps`). At `ε = 1` the numerical conclusions are vacuous.

The exceptions are unnamed `example`s, which are interface checks:

* two show that each bundled headline implies its unbundled `_total` form;
* four compare each code-side headline with its earlier statement, which had the reduction and
  scheme arguments explicit, `(β.ch.steps : ℝ) * (1 / 2 ^ 250)`, `((δ : ℝ≥0∞)).toReal`,
  `(Fintype.card Key : ℝ) ^ 3`, with the KEM terms in three groups;
* two restate the model theorems `pqxdh_secure_dh` and `pqxdh_secure_pq` in their earlier spelling,
  with the now implicit arguments given by name, and prove each with one `exact`;
* two apply the ε-form corollaries at `ε = 1`.

The examples that apply a code-side headline or corollary inherit the deferred proofs behind it,
and their axiom closures contain `sorryAx`; they are not independent proofs of the inequalities.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open libsignal_protocol.state (ECKeyPairClamped)
open Protocols.Realization
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView AliceExit)
open Protocols.Models.PQXDHGen.UAKE (UParams UMsg PrekeyKind AliceLT BobLT Hooks uakeSim
  AliceState BobState genPartnering storesOf trustOf aliceTry bobTry openDraw uakeSetup
  bundleOf wireOf mult collTerm GIn goodIn
  sigRed odhRed₅ odhRed₆ ccaRed₅ ccaRed₆ prfRed₅ prfRed₆ prfHitRed aeRed₅ aeRed₆
  genODHAdvantage genCCAAdvantage genPRFAdvantage
  sigOf GenODHAdversary GenCCAAdversary GenPRFAdversary
  idleA idleA_within honestA honestBudget honestA_within)

namespace Protocols.PQXDH.Fixtures

noncomputable section

open scoped Protocols.PQXDH

/-! ## Group 1: Buffer generator `bufRng` and `CoinsDrawsUniform` -/

private theorem nat_le_usize_max_of_le_u32 {n : ℕ} (h : n ≤ U32.max) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with hb | hb
  · rw [hb]; exact h
  · rw [hb]; exact h.trans (by simp only [U32.max, U64.max]; scalar_tac)

private theorem stateT_run_get' {σ : Type} {m : Type → Type} [Monad m] (s : σ) :
    (StateT.get : StateT σ m σ).run s = pure (s, s) := rfl

private theorem stateT_run_set' {σ : Type} {m : Type → Type} [Monad m] (s' s : σ) :
    (StateT.set s' : StateT σ m PUnit).run s = pure ((), s') := rfl

private theorem stateT_run_modifyGet' {σ α : Type} {m : Type → Type} [Monad m]
    (f : σ → α × σ) (s : σ) :
    (StateT.modifyGet f : StateT σ m α).run s = pure (f s) := rfl

private theorem stateT_run_lift' {σ α : Type} {m : Type → Type} [Monad m]
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = x >>= fun a => pure (a, s) := rfl

private theorem rust_run_evalDist_bind_congr_of_support {α β : Type} [MeasurableSpace β]
    (x : RustOracleComp unifSpec α) (f g : α → RustOracleComp unifSpec β)
    (h : ∀ a ∈ support x, evalDist (f a).run = evalDist (g a).run) :
    evalDist (x >>= f).run = evalDist (x >>= g).run := by
  simp only [ExceptT.run_bind]
  apply evalDist_bind_congr_of_support _ _ _ fun r hr => ?_
  cases r with
  | error _ => rfl
  | ok a => exact h a ((ExceptT.mem_support_iff x a).mpr hr)

private theorem rust_simQ_query_bind {ι : Type} {O : OracleSpec ι} {σ β : Type}
    (impl : QueryImpl O (StateT σ (RustOracleComp unifSpec)))
    (q : O.Domain) (k : O.Range q → OracleComp O β) (s : σ) :
    (simulateQ impl (liftM (OracleSpec.query (spec := O) q) >>= k)).run s =
      (impl q).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind]

private theorem prob_simQ_query_bind {ι : Type} {O : OracleSpec ι} {σ₁ σ₂ β : Type}
    (impl : QueryImpl O (StateT σ₁ (StateT σ₂ ProbComp)))
    (q : O.Domain) (k : O.Range q → OracleComp O β) (s₁ : σ₁) (s₂ : σ₂) :
    ((simulateQ impl (liftM (OracleSpec.query (spec := O) q) >>= k)).run s₁).run s₂ =
      ((impl q).run s₁).run s₂ >>= fun p => ((simulateQ impl (k p.1.1)).run p.1.2).run p.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind]

private theorem rust_bind_congr {α β : Type} {x : RustOracleComp unifSpec α}
    {f g : α → RustOracleComp unifSpec β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) :=
  congrArg (Bind.bind x) (funext h)

private theorem rust_bind_congr_left {α β : Type} {x y : RustOracleComp unifSpec α}
    (h : x = y) (f : α → RustOracleComp unifSpec β) :
    (x >>= f) = (y >>= f) :=
  congrArg (fun z => z >>= f) h

private theorem rust_bind_left_assoc {α β γ : Type} {x : RustOracleComp unifSpec α}
    {y : RustOracleComp unifSpec β} {f : β → RustOracleComp unifSpec α}
    (h : x = (y >>= f)) (g : α → RustOracleComp unifSpec γ) :
    (x >>= g) = (y >>= fun b => f b >>= g) := by
  rw [h, bind_assoc]

private theorem rust_bind_assoc {α β γ : Type} (x : RustOracleComp unifSpec α)
    (f : α → RustOracleComp unifSpec β) (g : β → RustOracleComp unifSpec γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) :=
  bind_assoc x f g

private theorem prEvent_rust_bind_assoc {α β γ : Type} (x : RustOracleComp unifSpec α)
    (f : α → RustOracleComp unifSpec β) (g : β → RustOracleComp unifSpec γ) (Q : γ → Prop) :
    Pr{let c ← (x >>= f) >>= g}[Q c] = Pr{let c ← x >>= fun a => f a >>= g}[Q c] :=
  congrArg (fun m => Pr{let c ← m}[Q c]) (bind_assoc x f g)

private theorem rust_bind_eval_step {α β : Type} {x : RustOracleComp unifSpec α} {a : α}
    (h : x = pure a) (f : α → RustOracleComp unifSpec β) :
    (x >>= f) = f a := by
  rw [h, pure_bind]

private theorem rust_pure_inj {α : Type} {a b : α}
    (h : (pure a : RustOracleComp unifSpec α) = pure b) : a = b := by
  have hm : Except.ok a ∈ support (pure a : RustOracleComp unifSpec α).run := by
    rw [ExceptT.run_pure]
    simp
  rw [h, ExceptT.run_pure] at hm
  simpa using hm

private theorem exists_mem_support_of_prEvent_pos {α : Type}
    (mx : RustOracleComp unifSpec α) (P : α → Prop)
    (hpos : 0 < (Pr{let x ← mx}[P x]).toReal) :
    ∃ x ∈ support mx, P x := by
  by_contra hno
  push_neg at hno
  have hzero : Pr{let x ← mx}[P x] = 0 := by
    let _ : MeasurableSpace α := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete, ExceptT.evalDist_eq_comap_ok,
      MeasureTheory.Measure.comap_apply _ (fun _ _ h => Except.ok.inj h)
        (fun _ _ => MeasurableSet.of_discrete) _ MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete, prEvent_eq_zero_iff]
    intro y hy hmem
    rcases hmem with ⟨x, hx, rfl⟩
    exact hno x ((ExceptT.mem_support_iff mx x).mpr hy) hx
  rw [hzero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Fill a byte slice from the head of a byte buffer (padding with zeros when short) and advance
the buffer by the slice length. -/
def bufFillBytes (r : List U8) (buf : Slice U8) : List U8 × Slice U8 :=
  let out : List U8 := List.ofFn (fun i : Fin buf.val.length => r.getD i.val 0#u8)
  (r.drop buf.val.length, Slice.from out (by simp only [out, List.length_ofFn]; exact buf.property))

/-- Read 4 bytes little-endian from a byte buffer (padding with zeros when short) and advance the
buffer by 4 bytes. -/
def bufNextU32 (r : List U8) : U32 × List U8 :=
  let b0 : U8 := r.getD 0 0#u8
  let b1 : U8 := r.getD 1 0#u8
  let b2 : U8 := r.getD 2 0#u8
  let b3 : U8 := r.getD 3 0#u8
  (⟨BitVec.ofNat 32 (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val)⟩, r.drop 4)

/-- Read 8 bytes little-endian from a byte buffer (padding with zeros when short) and advance the
buffer by 8 bytes. -/
def bufNextU64 (r : List U8) : U64 × List U8 :=
  let lo := (bufNextU32 r).1
  let hi := (bufNextU32 (r.drop 4)).1
  (⟨BitVec.ofNat 64 (lo.val + 2 ^ 32 * hi.val)⟩, r.drop 8)

/-- Total `RngCore` instance backed by a byte buffer `List U8`. -/
def bufRngCore : rand_core_1.RngCore (List U8) where
  next_u32 r := .ok (bufNextU32 r)
  next_u64 r := .ok (bufNextU64 r)
  fill_bytes r buf := .ok (bufFillBytes r buf)

/-- `rand::Rng` view of the buffer generator. -/
def bufRng : rand.rng.Rng (List U8) := ⟨bufRngCore⟩

/-- `rand_core::CryptoRng` view of the buffer generator. -/
def bufCryptoRng : rand_core_1.CryptoRng (List U8) := ⟨bufRngCore⟩

/-- Uniform distribution over byte lists of length `n`. -/
def bufCoins : ℕ → ProbComp (List U8)
  | 0 => pure []
  | n + 1 => do
      let b ← ($ᵗ U8 : ProbComp U8)
      let rest ← bufCoins n
      pure (b :: rest)

/-- Parameter record backed by the buffer generator of length `n`. -/
def bufParams {Msg C : Type} (n : ℕ)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) : Params (List U8) Msg C Unit Unit where
  rngInst := bufRng
  cryptoRngInst := bufCryptoRng
  coins := bufCoins n
  ecKeygen := pure ⟨⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
    ⟨.DjbPrivateKey (Array.repeat 32#usize 0#u8)⟩⟩
  pqKeygen := pqDist
  aead := ae
  idEC := fun _ => ()
  idKEM := fun _ => ()

/-- The buffer generator is total on the universal domain `fun _ => True`. -/
theorem rngTotal_buf : RngTotal bufRngCore (fun _ => True) := by
  intro r _
  refine ⟨by simp [bufRngCore, WP.uncurry'], by simp [bufRngCore, WP.uncurry'],
    fun buf => ?_⟩
  simp only [bufRngCore, bufFillBytes, WP.spec_ok, WP.uncurry'_pair, Slice.length, Slice.from_val,
    List.length_ofFn, and_true]

private theorem bufCoins_add (a b : ℕ) :
    bufCoins (a + b) = (do
      let xs ← bufCoins a
      let ys ← bufCoins b
      pure (xs ++ ys)) := by
  induction a with
  | zero => simp [bufCoins]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [bufCoins, ih, bind_assoc, pure_bind, List.cons_append]

private theorem bufCoins_length {n : ℕ} {l : List U8} (hl : l ∈ support (bufCoins n)) :
    l.length = n := by
  induction n generalizing l with
  | zero =>
    simp only [bufCoins, MonadAttach.support_pure, Set.mem_singleton_iff] at hl
    subst hl; rfl
  | succ n ih =>
    simp only [bufCoins, mem_support_bind_iff, MonadAttach.support_pure,
      Set.mem_singleton_iff] at hl
    obtain ⟨b, -, rest, hrest, rfl⟩ := hl
    simp [ih hrest]

private theorem cast_bufNextU32 (b0 b1 b2 b3 : U8) (rest : List U8) :
    UScalar.cast .U8 (bufNextU32 (b0 :: b1 :: b2 :: b3 :: rest)).1 = b0 := by
  apply UScalar.eq_of_val_eq
  simp only [bufNextU32, List.getD_cons_zero, List.getD_cons_succ, UScalar.cast_val_eq]
  change (BitVec.ofNat 32 (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val)).toNat %
    2 ^ 8 = b0.val
  rw [BitVec.toNat_ofNat]
  have hb0 : b0.val < 256 := b0.hBounds
  have hb1 : b1.val < 256 := b1.hBounds
  have hb2 : b2.val < 256 := b2.hBounds
  have hb3 : b3.val < 256 := b3.hBounds
  omega

private theorem bufNextU32_drop (b0 b1 b2 b3 : U8) (rest : List U8) :
    (bufNextU32 (b0 :: b1 :: b2 :: b3 :: rest)).2 = rest := rfl

private theorem list_ofFn_getD_append {n : ℕ} (xs rest : List U8) (hxs : xs.length = n) :
    List.ofFn (fun i : Fin n => (xs ++ rest).getD i.val 0#u8) = xs := by
  apply List.ext_getElem
  · simp [hxs]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

private theorem bufFillBytes_append_32 (xs rest : List U8) (hxs : xs.length = 32) :
    let buf := Array.repeat 32#usize 0#u8
    bufFillBytes (xs ++ rest) buf.to_slice =
      (rest, Slice.from xs (by
        rw [hxs]; exact nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))) := by
  intro buf
  have hlen : buf.to_slice.val.length = 32 := by simp [buf]
  unfold bufFillBytes
  ext1
  · dsimp only
    simp [hxs]
  · apply Slice.ext
    dsimp only
    rw [Slice.from_val, Slice.from_val]
    exact list_ofFn_getD_append xs rest (by omega)

private theorem card_u8 : Fintype.card U8 = 256 := by
  rw [Fintype.card_congr
    (⟨fun x : U8 => x.bv, fun bv => ⟨bv⟩, fun _ => rfl, fun _ => rfl⟩ : U8 ≃ BitVec 8)]
  simp

private theorem prEvent_bind_eq_tsum {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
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

private theorem bufCoins_prEvent_singleton (n : ℕ) (l : List U8) :
    Pr{let x ← bufCoins n}[x = l] = if l.length = n then (256 : ℝ≥0∞)⁻¹ ^ n else 0 := by
  let _ : MeasurableSpace (List U8) := ⊤
  let _ : MeasurableSpace U8 := ⊤
  induction n generalizing l with
  | zero =>
    rw [prEvent_eq_evalDist_singleton]
    cases l with
    | nil => simp [bufCoins, evalDist_pure]
    | cons a t =>
      simp only [bufCoins, evalDist_pure, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
      rw [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
  | succ n ih =>
    simp only [bufCoins]
    rw [prEvent_bind_eq_tsum]
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.zero_ne_add_one, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      intro b
      rw [mul_eq_zero]; right
      rw [prEvent_bind_eq_tsum, tsum_eq_zero_iff]
      intro rest
      rw [mul_eq_zero]; right
      rw [prEvent_eq_evalDist_singleton, evalDist_pure,
        MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
    | cons a t =>
      have hcard : (Fintype.card U8 : ℝ≥0∞) = 256 := by exact_mod_cast card_u8
      rw [tsum_eq_single a]
      · rw [prEvent_eq_evalDist_singleton, SampleableType.evalDist_uniformSample_singleton, hcard,
          prEvent_bind_eq_tsum, tsum_eq_single t]
        · rw [ih t, prEvent_eq_evalDist_singleton, evalDist_pure,
            MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one,
            List.length_cons, Nat.add_right_cancel_iff]
          split_ifs <;> simp [pow_succ']
        · intro rest hne
          rw [mul_eq_zero]; right
          rw [prEvent_eq_evalDist_singleton, evalDist_pure,
            MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
          simp [hne]
      · intro b hne
        rw [mul_eq_zero]; right
        rw [prEvent_bind_eq_tsum, tsum_eq_zero_iff]
        intro rest
        rw [mul_eq_zero]; right
        rw [prEvent_eq_evalDist_singleton, evalDist_pure,
          MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [hne]

private def drawLowBytesList : ℕ → List U8 → List U8
  | 0, _ => []
  | k + 1, r =>
      let (x, r₁) := bufNextU32 r
      UScalar.cast .U8 x :: drawLowBytesList k r₁

private theorem drawLowBytesList_length (k : ℕ) (r : List U8) :
    (drawLowBytesList k r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp [drawLowBytesList, ih]

private theorem drawLowBytesAux_buf (k : ℕ) (r : List U8) :
    ∃ r', drawLowBytesAux bufRngCore k r =
        .ok (⟨drawLowBytesList k r, drawLowBytesList_length k r⟩, r') ∧
      r' = r.drop (4 * k) := by
  induction k generalizing r with
  | zero =>
    exact ⟨r, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨r', hr', hdrop⟩ := ih (bufNextU32 r).2
    refine ⟨r', ?_, ?_⟩
    · simp only [drawLowBytesAux]
      have hnext : bufRngCore.next_u32 r = .ok (bufNextU32 r) := rfl
      rw [hnext, Aeneas.Std.bind_ok]
      rcases hbn : bufNextU32 r with ⟨x₀, r₀⟩
      rw [hbn] at hr'
      change (Std.bind (drawLowBytesAux bufRngCore k r₀) fun (rest, r₂) =>
        pure (UScalar.cast .U8 x₀ ::ᵥ rest, r₂)) = _
      rw [hr', Aeneas.Std.bind_ok]
      change Result.ok (UScalar.cast .U8 x₀ ::ᵥ ⟨drawLowBytesList k r₀, _⟩, r') = _
      simp only [drawLowBytesList, hbn]
      rfl
    · rw [hdrop, show (bufNextU32 r).2 = r.drop 4 from rfl, List.drop_drop]
      congr 1; omega

private theorem drawLowBytesList_append (k : ℕ) (ys zs : List U8) (hys : ys.length = 4 * k) :
    drawLowBytesList k (ys ++ zs) = drawLowBytesList k ys := by
  induction k generalizing ys with
  | zero => rfl
  | succ k ih =>
    rcases ys with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at hys
    · simp at hys
    · simp at hys; omega
    · simp at hys; omega
    · simp only [List.cons_append, drawLowBytesList, cast_bufNextU32, bufNextU32_drop]
      congr 1
      exact ih rest (by simp at hys; omega)

private theorem drawLowBytesList_evalDist (k : ℕ) :
    letI : MeasurableSpace (List U8) := ⊤
    evalDist (drawLowBytesList k <$> bufCoins (4 * k)) = evalDist (bufCoins k) := by
  let _ : MeasurableSpace (List U8) := ⊤
  induction k with
  | zero =>
    simp [bufCoins, drawLowBytesList]
  | succ k ih =>
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, bufCoins_add 4 (4 * k)]
    have hstep : drawLowBytesList (k + 1) <$> (do
        let xs ← bufCoins 4
        let ys ← bufCoins (4 * k)
        pure (xs ++ ys)) =
      (do
        let b0 ← ($ᵗ U8 : ProbComp U8)
        let _ ← ($ᵗ U8 : ProbComp U8)
        let _ ← ($ᵗ U8 : ProbComp U8)
        let _ ← ($ᵗ U8 : ProbComp U8)
        let ys ← bufCoins (4 * k)
        pure (b0 :: drawLowBytesList k ys)) := by
      simp only [bufCoins, bind_assoc, pure_bind, map_bind, map_pure, List.cons_append,
        List.nil_append, drawLowBytesList, cast_bufNextU32, bufNextU32_drop]
    rw [hstep]
    simp only [bufCoins]
    apply evalDist_bind_congr _ _ _ fun b0 => ?_
    rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const,
      OracleComp.evalDist_bind_const]
    have hmap : (do let ys ← bufCoins (4 * k); pure (b0 :: drawLowBytesList k ys)) =
        (fun l => b0 :: l) <$> (drawLowBytesList k <$> bufCoins (4 * k)) := by
      simp [map_eq_bind_pure_comp, bind_assoc]
    have hrhs : (do let rest ← bufCoins k; pure (b0 :: rest)) =
        (fun l => b0 :: l) <$> bufCoins k := by
      simp [map_eq_bind_pure_comp]
    rw [hmap, hrhs, evalDist_map, ih, ← evalDist_map]
    · exact Measurable.of_discrete
    · exact Measurable.of_discrete

/-- For every buffer length `n ≥ 32 + 128`, `bufParams n ae pqDist` satisfies `CoinsDrawsUniform`. -/
theorem coinsDrawsUniform_buf {Msg C : Type} (n : ℕ) (hn : 32 + 128 ≤ n)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    CoinsDrawsUniform (bufParams n ae pqDist) := by
  let _ : MeasurableSpace (Key × Key) := ⊤
  let _ : MeasurableSpace (List U8) := ⊤
  let _ : MeasurableSpace Key := ⊤
  unfold CoinsDrawsUniform
  let f : List U8 → Key × Key := fun r =>
    let buf := Array.repeat 32#usize 0#u8
    let (r₁, s) := bufFillBytes r buf.to_slice
    let b₂ := Array.from (drawLowBytesList 32 r₁) (by simpa using drawLowBytesList_length 32 r₁)
    (Array.from_slice buf s, b₂)
  have hlhs : (do
      let r ← (liftM (bufCoins n) : RustOracleComp unifSpec (List U8))
      let buf := Array.repeat 32#usize 0#u8
      let (r₁, s) ← liftResult (bufRngCore.fill_bytes r buf.to_slice)
      let (b₂, _) ← liftResult (drawLowBytes32 bufRngCore r₁)
      pure (Array.from_slice buf s, b₂)) =
    (liftM (f <$> bufCoins n) : RustOracleComp unifSpec (Key × Key)) := by
    rw [map_eq_bind_pure_comp, liftM_bind]
    congr 1; funext r
    dsimp only
    have hfill : bufRngCore.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice =
        .ok (bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice) := rfl
    rw [hfill, liftResult_ok, pure_bind]
    dsimp only [drawLowBytes32]
    obtain ⟨r', hr', -⟩ := drawLowBytesAux_buf 32
      (bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice).1
    rw [hr', Aeneas.Std.bind_ok]
    change (do let __x ← liftResult (pure (Array.from (drawLowBytesList 32 _) _, r'))
               pure ((Array.repeat 32#usize 0#u8).from_slice _, __x.1)) = _
    rw [pure_tc_eq, liftResult_ok, pure_bind]
    dsimp only [f, Function.comp_def]
    rfl
  change rustRuntime.evalDist _ = evalDist ($ᵗ (Key × Key))
  erw [hlhs]
  change evalDist (liftM (f <$> bufCoins n) : RustOracleComp unifSpec (Key × Key)) = _
  rw [ExceptT.evalDist_liftM]
  have hsplit : n = 32 + (128 + (n - 160)) := by omega
  have hcomp : f <$> bufCoins n = (do
      let xs ← bufCoins 32
      let ys ← bufCoins 128
      let zs ← bufCoins (n - 160)
      pure (f (xs ++ (ys ++ zs)))) := by
    conv_lhs => rw [hsplit, bufCoins_add 32 (128 + (n - 160)), bufCoins_add 128 (n - 160)]
    simp [map_bind]
  rw [hcomp]
  let toKey : List U8 → Key := fun l =>
    if h : l.length = 32 then Array.from l (by simpa using h) else Array.repeat 32#usize 0#u8
  have hdrop : evalDist (do
      let xs ← bufCoins 32
      let ys ← bufCoins 128
      let zs ← bufCoins (n - 160)
      pure (f (xs ++ (ys ++ zs)))) =
    evalDist (do
      let xs ← bufCoins 32
      let ys ← drawLowBytesList 32 <$> bufCoins 128
      pure (toKey xs, toKey ys)) := by
    apply evalDist_bind_congr_of_support _ _ _ fun xs hxs => ?_
    have hxslen : xs.length = 32 := bufCoins_length hxs
    rw [map_eq_bind_pure_comp, bind_assoc]
    apply evalDist_bind_congr_of_support _ _ _ fun ys hys => ?_
    have hyslen : ys.length = 128 := bufCoins_length hys
    have hfeq : ∀ zs : List U8,
        f (xs ++ (ys ++ zs)) = (toKey xs, toKey (drawLowBytesList 32 ys)) := by
      intro zs
      have hfill := bufFillBytes_append_32 xs (ys ++ zs) hxslen
      have hdl := drawLowBytesList_append 32 ys zs (by omega)
      have hdllen : (drawLowBytesList 32 ys).length = 32 := drawLowBytesList_length 32 ys
      simp only [f, hfill, hdl, toKey, hxslen, hdllen, ↓reduceDIte]
      ext1
      · dsimp only
        apply Aeneas.Std.Array.ext
        rw [Array.from_slice_val _ _ (by simp [hxslen]), Slice.from_val, Array.from_val]
      · rfl
    simp only [hfeq]
    exact OracleComp.evalDist_bind_const _ _
  rw [hdrop]
  have h128 : evalDist (do
      let xs ← bufCoins 32
      let ys ← drawLowBytesList 32 <$> bufCoins 128
      pure (toKey xs, toKey ys)) =
    evalDist (do
      let xs ← bufCoins 32
      let ys ← bufCoins 32
      pure (toKey xs, toKey ys)) := by
    apply evalDist_bind_congr _ _ _ fun xs => ?_
    rw [evalDist_bind, evalDist_bind, show (128 : ℕ) = 4 * 32 from rfl,
      drawLowBytesList_evalDist 32]
    · exact Measurable.of_discrete
    · exact Measurable.of_discrete
  rw [h128]
  apply MeasureTheory.Measure.ext_of_singleton
  intro ⟨k1, k2⟩
  rw [SampleableType.evalDist_uniformSample_singleton]
  have hcard : (Fintype.card (Key × Key) : ℝ≥0∞) = (256 : ℝ≥0∞) ^ 32 * (256 : ℝ≥0∞) ^ 32 := by
    have hk : Fintype.card Key = 2 ^ 256 := card_key
    rw [Fintype.card_prod, hk]
    norm_num
  have h256ne0 : (256 : ℝ≥0∞) ^ 32 ≠ 0 := by simp
  have h256neTop : (256 : ℝ≥0∞) ^ 32 ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  rw [hcard, ENNReal.mul_inv (Or.inl h256ne0) (Or.inl h256neTop), ENNReal.inv_pow]
  rw [← prEvent_eq_evalDist_singleton, prEvent_bind_eq_tsum, tsum_eq_single k1.val]
  · have hk1len : k1.val.length = 32 := k1.property
    have hk2len : k2.val.length = 32 := k2.property
    rw [bufCoins_prEvent_singleton, ite_eq_left_iff.2 (fun h => absurd hk1len h),
      prEvent_bind_eq_tsum, tsum_eq_single k2.val]
    · rw [bufCoins_prEvent_singleton, ite_eq_left_iff.2 (fun h => absurd hk2len h),
        prEvent_eq_evalDist_singleton, evalDist_pure,
        MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have hk1 : toKey k1.val = k1 := by
        simp only [toKey, hk1len, ↓reduceDIte]
        exact Aeneas.Std.Array.ext _ _ (Array.from_val _ _)
      have hk2 : toKey k2.val = k2 := by
        simp only [toKey, hk2len, ↓reduceDIte]
        exact Aeneas.Std.Array.ext _ _ (Array.from_val _ _)
      simp [hk1, hk2]
    · intro ys hne
      by_cases hlen : ys.length = 32
      · rw [mul_eq_zero]; right
        rw [prEvent_eq_evalDist_singleton, evalDist_pure,
          MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have htk : toKey ys ≠ k2 := by
          intro heq
          apply hne
          have := congrArg (fun a : Key => a.val) heq
          simp only [toKey, hlen, ↓reduceDIte, Array.from_val] at this
          exact this
        simp [htk]
      · rw [bufCoins_prEvent_singleton, ite_eq_right_iff.2 (fun h => absurd h hlen), zero_mul]
  · intro xs hne
    by_cases hlen : xs.length = 32
    · rw [mul_eq_zero]; right
      rw [prEvent_bind_eq_tsum, tsum_eq_zero_iff]
      intro ys
      rw [mul_eq_zero]; right
      rw [prEvent_eq_evalDist_singleton, evalDist_pure,
        MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have htk : toKey xs ≠ k1 := by
        intro heq
        apply hne
        have := congrArg (fun a : Key => a.val) heq
        simp only [toKey, hlen, ↓reduceDIte, Array.from_val] at this
        exact this
      simp [htk]
    · rw [bufCoins_prEvent_singleton, ite_eq_right_iff.2 (fun h => absurd h hlen), zero_mul]

/-! ## Group 1b: The generator contract `CoinsDrawsFresh` on the buffer generator -/

/-- The 32-byte array of a list of 32 bytes, and the zero array otherwise. -/
private def toKey (l : List U8) : Key :=
  if h : l.length = 32 then Array.from l (by simpa using h) else Array.repeat 32#usize 0#u8

private theorem toKey_val (k : Key) : toKey k.val = k := by
  have hk : k.val.length = 32 := k.property
  simp only [toKey, hk, ↓reduceDIte]
  exact Aeneas.Std.Array.ext _ _ (Array.from_val _ _)

private theorem toKey_inj {l : List U8} {k : Key} (hl : l.length = 32) (h : toKey l = k) :
    l = k.val := by
  have := congrArg (fun a : Key => a.val) h
  simpa only [toKey, hl, ↓reduceDIte, Array.from_val] using this

private theorem from_slice_buf (xs : List U8) (hxs : xs.length = 32)
    (h : xs.length ≤ Usize.max) :
    Array.from_slice (Array.repeat 32#usize 0#u8) (Slice.from xs h) = toKey xs := by
  apply Aeneas.Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [hxs]), Slice.from_val]
  simp [toKey, hxs, Array.from_val]

/-- One draw on the buffer generator: 32 bytes for the key, and 128 more bytes, of which every
fourth is kept, for the encapsulation randomness when `b` holds. -/
private def bufDraw (b : Bool) (r : List U8) : (Key × Option Key) × List U8 :=
  let fr := bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice
  let k₁ := Array.from_slice (Array.repeat 32#usize 0#u8) fr.2
  if b then ((k₁, some (toKey (drawLowBytesList 32 fr.1))), fr.1.drop 128) else ((k₁, none), fr.1)

/-- The draws of a schedule on the buffer generator. -/
private def bufDraws : List Bool → List U8 → List (Key × Option Key)
  | [], _ => []
  | b :: bs, r => (bufDraw b r).1 :: bufDraws bs (bufDraw b r).2

private theorem drawStep_buf (b : Bool) (r : List U8) :
    drawStep bufRngCore b r = .ok (bufDraw b r) := by
  rcases hfb : bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice with ⟨r₁, s⟩
  have hfill : bufRngCore.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice = .ok (r₁, s) := by
    rw [← hfb]; rfl
  obtain ⟨r', hr', hdrop⟩ := drawLowBytesAux_buf 32 r₁
  have hl := drawLowBytesList_length 32 r₁
  have hlow : drawLowBytes32 bufRngCore r₁ = .ok (toKey (drawLowBytesList 32 r₁), r') := by
    unfold drawLowBytes32
    simp only [hr', Aeneas.Std.bind_ok, toKey, hl, ↓reduceDIte]
    rfl
  cases b
  · simp [drawStep, bufDraw, hfb, hfill, pure_tc_eq, Aeneas.Std.bind_ok]
  · simp [drawStep, bufDraw, hfb, hfill, Aeneas.Std.bind_ok, hlow, hdrop, pure_tc_eq]

private theorem drawSchedule_buf (sched : List Bool) (r : List U8) :
    drawSchedule bufRngCore sched r = .ok (bufDraws sched r) := by
  induction sched generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rcases hb : bufDraw b r with ⟨y, r'⟩
    simp [drawSchedule, drawStep_buf, hb, Aeneas.Std.bind_ok, ih, bufDraws, pure_tc_eq]

/-- The bytes that a schedule reads from the buffer: 32 for a draw without the encapsulation
bytes, 160 for a draw with them. -/
private def schedCost : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 160 else 32) + schedCost bs

private theorem schedCost_le (sched : List Bool) : schedCost sched ≤ 160 * sched.length := by
  induction sched with
  | nil => simp [schedCost]
  | cons b bs ih => cases b <;> simp [schedCost] <;> omega

private theorem prEvent_toKey_bufCoins (k : Key) :
    Pr{let x ← toKey <$> bufCoins 32}[x = k] = (Fintype.card Key : ℝ≥0∞)⁻¹ := by
  have hm : toKey <$> bufCoins 32 = bufCoins 32 >>= fun l => pure (toKey l) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hm, prEvent_bind_eq_tsum, tsum_eq_single k.val]
  · have hk : k.val.length = 32 := k.property
    rw [bufCoins_prEvent_singleton, ite_eq_left hk]
    simp only [toKey_val, prEvent_pure, ↓reduceIte, mul_one]
    rw [card_key, ← ENNReal.inv_pow]
    norm_num
  · intro l hl
    by_cases hlen : l.length = 32
    · rw [mul_eq_zero]; right
      simp only [prEvent_pure]
      rw [ite_eq_right (fun h => hl (toKey_inj hlen h))]
    · rw [bufCoins_prEvent_singleton, ite_eq_right hlen, zero_mul]

private theorem evalDist_toKey_bufCoins :
    letI : MeasurableSpace Key := ⊤
    𝒟[toKey <$> bufCoins 32] = 𝒟[($ᵗ Key : ProbComp Key)] := by
  let _ : MeasurableSpace Key := ⊤
  apply MeasureTheory.Measure.ext_of_singleton
  intro k
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, prEvent_toKey_bufCoins,
    SampleableType.prEvent_uniformSample_eq_singleton]

private theorem evalDist_toKey_low_bufCoins :
    letI : MeasurableSpace Key := ⊤
    𝒟[(fun l => toKey (drawLowBytesList 32 l)) <$> bufCoins 128] =
      𝒟[($ᵗ Key : ProbComp Key)] := by
  let _ : MeasurableSpace Key := ⊤
  let _ : MeasurableSpace (List U8) := ⊤
  have hcomp : (fun l => toKey (drawLowBytesList 32 l)) <$> bufCoins 128 =
      toKey <$> (drawLowBytesList 32 <$> bufCoins (4 * 32)) := by
    rw [Functor.map_map]
  rw [hcomp, evalDist_map _ Measurable.of_discrete, drawLowBytesList_evalDist 32,
    ← evalDist_map _ Measurable.of_discrete, evalDist_toKey_bufCoins]

private theorem evalDist_bind_left {α β : Type} [MeasurableSpace β] {ma mb : ProbComp α}
    (h : (letI : MeasurableSpace α := ⊤; 𝒟[ma] = 𝒟[mb])) (f : α → ProbComp β) :
    𝒟[ma >>= f] = 𝒟[mb >>= f] := by
  let _ : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete, h, ← evalDist_bind_of_discrete]

/-- On a buffer of at least `schedCost sched` bytes, the draws of `sched` are independent and
uniform. -/
private theorem evalDist_bufDraws (sched : List Bool) :
    ∀ n, schedCost sched ≤ n →
      letI : MeasurableSpace (List (Key × Option Key)) := ⊤
      𝒟[bufDraws sched <$> bufCoins n] = 𝒟[idealSchedule sched] := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  induction sched with
  | nil =>
    intro n _
    simp only [bufDraws, idealSchedule]
    rw [show (fun _ : List U8 => ([] : List (Key × Option Key))) <$> bufCoins n =
      bufCoins n >>= fun _ => pure [] by rw [map_eq_bind_pure_comp]; rfl]
    exact OracleComp.evalDist_bind_const _ _
  | cons b bs ih =>
    intro n hn
    cases b with
    | false =>
      have hsplit : n = 32 + (n - 32) := by simp [schedCost] at hn; omega
      have hstep : bufDraws (false :: bs) <$> bufCoins n = (do
          let xs ← bufCoins 32
          let zs ← bufCoins (n - 32)
          pure (bufDraws (false :: bs) (xs ++ zs))) := by
        conv_lhs => rw [hsplit, bufCoins_add 32 (n - 32)]
        simp [map_bind]
      rw [hstep]
      have hcongr : 𝒟[do
          let xs ← bufCoins 32
          let zs ← bufCoins (n - 32)
          pure (bufDraws (false :: bs) (xs ++ zs))] =
          𝒟[do
          let k ← toKey <$> bufCoins 32
          let ys ← bufDraws bs <$> bufCoins (n - 32)
          pure ((k, none) :: ys)] := by
        simp only [bind_map_left]
        apply evalDist_bind_congr_of_support _ _ _ fun xs hxs => ?_
        have hxslen : xs.length = 32 := bufCoins_length hxs
        apply evalDist_bind_congr _ _ _ fun zs => ?_
        have hfill := bufFillBytes_append_32 xs zs hxslen
        simp only [bufDraws, bufDraw, Bool.false_eq_true, ↓reduceIte, hfill,
          from_slice_buf xs hxslen]
      rw [hcongr, evalDist_bind_left evalDist_toKey_bufCoins]
      simp only [idealSchedule, Bool.false_eq_true, ↓reduceIte, pure_bind]
      apply evalDist_bind_congr _ _ _ fun k => ?_
      exact evalDist_bind_left (ih (n - 32) (by simp [schedCost] at hn; omega)) _
    | true =>
      have hsplit : n = 32 + (128 + (n - 160)) := by simp [schedCost] at hn; omega
      have hstep : bufDraws (true :: bs) <$> bufCoins n = (do
          let xs ← bufCoins 32
          let ys ← bufCoins 128
          let zs ← bufCoins (n - 160)
          pure (bufDraws (true :: bs) (xs ++ (ys ++ zs)))) := by
        conv_lhs => rw [hsplit, bufCoins_add 32 (128 + (n - 160)), bufCoins_add 128 (n - 160)]
        simp [map_bind]
      rw [hstep]
      have hcongr : 𝒟[do
          let xs ← bufCoins 32
          let ys ← bufCoins 128
          let zs ← bufCoins (n - 160)
          pure (bufDraws (true :: bs) (xs ++ (ys ++ zs)))] =
          𝒟[do
          let k₁ ← toKey <$> bufCoins 32
          let k₂ ← (fun l => toKey (drawLowBytesList 32 l)) <$> bufCoins 128
          let rest ← bufDraws bs <$> bufCoins (n - 160)
          pure ((k₁, some k₂) :: rest)] := by
        simp only [bind_map_left]
        apply evalDist_bind_congr_of_support _ _ _ fun xs hxs => ?_
        have hxslen : xs.length = 32 := bufCoins_length hxs
        apply evalDist_bind_congr_of_support _ _ _ fun ys hys => ?_
        have hyslen : ys.length = 128 := bufCoins_length hys
        apply evalDist_bind_congr _ _ _ fun zs => ?_
        have hfill := bufFillBytes_append_32 xs (ys ++ zs) hxslen
        have hdl := drawLowBytesList_append 32 ys zs (by omega)
        have hdrop : (ys ++ zs).drop 128 = zs := by simp [hyslen]
        simp only [bufDraws, bufDraw, ↓reduceIte, hfill, from_slice_buf xs hxslen, hdl, hdrop]
      rw [hcongr, evalDist_bind_left evalDist_toKey_bufCoins]
      simp only [idealSchedule, ↓reduceIte]
      apply evalDist_bind_congr _ _ _ fun k₁ => ?_
      rw [evalDist_bind_left evalDist_toKey_low_bufCoins]
      conv_rhs => rw [bind_map_left]
      apply evalDist_bind_congr _ _ _ fun k₂ => ?_
      exact evalDist_bind_left (ih (n - 160) (by simp [schedCost] at hn; omega)) _

/-- The runtime distribution of the draws of `sched` on the buffer generator. -/
private theorem rustDraws_buf {Msg C : Type} (n : ℕ)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) (pqDist : ProbComp PQKeyPair)
    (sched : List Bool) :
    letI : MeasurableSpace (List (Key × Option Key)) := ⊤
    rustRuntime.evalDist (do
        let r ← (liftM (bufParams n ae pqDist).coins : RustOracleComp unifSpec (List U8))
        liftResult (drawSchedule (bufParams n ae pqDist).cryptoRngInst.RngCoreInst sched r))
      = 𝒟[bufDraws sched <$> bufCoins n] := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  have hlhs : (do
      let r ← (liftM (bufParams n ae pqDist).coins : RustOracleComp unifSpec (List U8))
      liftResult (drawSchedule (bufParams n ae pqDist).cryptoRngInst.RngCoreInst sched r)) =
      (liftM (bufDraws sched <$> bufCoins n) : RustOracleComp unifSpec _) := by
    rw [map_eq_bind_pure_comp, liftM_bind]
    congr 1
    funext r
    change liftResult (drawSchedule bufRngCore sched r) = _
    rw [drawSchedule_buf, liftResult_ok]
    rfl
  change rustRuntime.evalDist _ = _
  erw [hlhs]
  change 𝒟[(liftM (bufDraws sched <$> bufCoins n) : RustOracleComp unifSpec _)] = _
  rw [ExceptT.evalDist_liftM]

/-- The generator contract holds for one schedule on a buffer of at least `schedCost sched`
bytes. -/
private theorem coinsDrawsFresh_buf_sched {Msg C : Type} (n : ℕ)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) (pqDist : ProbComp PQKeyPair)
    (sched : List Bool) (hn : schedCost sched ≤ n) :
    letI : MeasurableSpace (List (Key × Option Key)) := ⊤
    rustRuntime.evalDist (do
        let r ← (liftM (bufParams n ae pqDist).coins : RustOracleComp unifSpec (List U8))
        liftResult (drawSchedule (bufParams n ae pqDist).cryptoRngInst.RngCoreInst sched r))
      = evalDist (idealSchedule sched) := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  rw [rustDraws_buf]
  exact evalDist_bufDraws sched n hn

/-- **Satisfiability of the generator contract.** A buffer of `160 * q` bytes satisfies
`CoinsDrawsFresh` for `q` draws. -/
theorem coinsDrawsFresh_buf {Msg C : Type} (q n : ℕ) (hn : 160 * q ≤ n)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    CoinsDrawsFresh (bufParams n ae pqDist) q := fun sched hs =>
  coinsDrawsFresh_buf_sched n ae pqDist sched
    ((schedCost_le sched).trans ((Nat.mul_le_mul_left 160 hs).trans hn))

private theorem bufFill_fst (r : List U8) :
    (bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice).1 = r.drop 32 := by
  simp [bufFillBytes]

private theorem drawLowBytesList_nil (k : ℕ) : drawLowBytesList k [] = List.replicate k 0#u8 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : UScalar.cast .U8 (bufNextU32 []).1 = 0#u8 := by
      apply UScalar.eq_of_val_eq
      simp [bufNextU32, UScalar.cast_val_eq]
      rfl
    simp only [drawLowBytesList, h0, List.replicate_succ]
    exact congrArg _ ih

/-- The all-zero 32-byte array. -/
private def zeroKey : Key := Array.repeat 32#usize 0#u8

private theorem toKey_zeros : toKey (List.replicate 32 0#u8) = Array.repeat 32#usize 0#u8 := by
  apply Aeneas.Std.Array.ext
  simp [toKey, Array.from_val, Array.repeat_val]

/-- On a buffer of at most 192 bytes, the second of two draws with encapsulation bytes reads its
encapsulation bytes past the end of the buffer, so they are all zero. -/
private theorem bufDraws_true_true {r : List U8} (hr : r.length ≤ 192) :
    ((bufDraws [true, true] r)[1]?).map Prod.snd = some (some zeroKey) := by
  have hd : r.drop 192 = [] := List.drop_eq_nil_of_le hr
  simp [bufDraws, bufDraw, bufFill_fst, List.drop_drop, hd, drawLowBytesList_nil]
  exact toKey_zeros

/-- **Negative check of the generator contract.** A buffer of at most 192 bytes does not satisfy
`CoinsDrawsFresh` for two draws: with the schedule `[true, true]`, the encapsulation bytes of the
second draw are always zero. In particular `bufParams 160` and `bufParams 192` fail it. -/
theorem not_coinsDrawsFresh_buf_le_192 {Msg C : Type} (n : ℕ) (hn : n ≤ 192)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    ¬ CoinsDrawsFresh (bufParams n ae pqDist) 2 := by
  let _ : MeasurableSpace (List (Key × Option Key)) := ⊤
  intro hF
  have h := hF [true, true] le_rfl
  rw [rustDraws_buf] at h
  let k₁ : Key := Array.repeat 32#usize 1#u8
  let target : List (Key × Option Key) :=
    [(Array.repeat 32#usize 0#u8, some (Array.repeat 32#usize 0#u8)),
      (Array.repeat 32#usize 0#u8, some k₁)]
  have hpt := congrArg (fun μ => μ {target}) h
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton] at hpt
  have hl : Pr{let x ← bufDraws [true, true] <$> bufCoins n}[x = target] = 0 := by
    rw [prEvent_eq_zero_iff]
    intro x hx hxe
    rw [support_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hbd := bufDraws_true_true (r := r) (by rw [bufCoins_length hr]; exact hn)
    rw [hxe] at hbd
    simp only [target, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq] at hbd
    have := congrArg (fun a : Key => a.val.head?) hbd
    simp [k₁, zeroKey, Array.repeat_val] at this
  have hr : Pr{let x ← idealSchedule [true, true]}[x = target] ≠ 0 := by
    apply prEvent_ne_zero_of_mem_support
    simp [idealSchedule, target]
  exact hr (hpt ▸ hl)

theorem not_coinsDrawsFresh_buf_160 {Msg C : Type}
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    ¬ CoinsDrawsFresh (bufParams 160 ae pqDist) 2 :=
  not_coinsDrawsFresh_buf_le_192 160 (by norm_num) ae pqDist

/-- **Mixed schedule on 192 bytes.** `bufParams 192` gives the ideal joint distribution for the
mixed schedule `[false, true]` (a draw without encapsulation bytes, then one with them), which
reads exactly 192 bytes, yet it fails `CoinsDrawsFresh` for two draws. -/
theorem mixedSchedule_buf_192 {Msg C : Type}
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    (letI : MeasurableSpace (List (Key × Option Key)) := ⊤
    rustRuntime.evalDist (do
        let r ← (liftM (bufParams 192 ae pqDist).coins : RustOracleComp unifSpec (List U8))
        liftResult (drawSchedule (bufParams 192 ae pqDist).cryptoRngInst.RngCoreInst
          [false, true] r))
      = evalDist (idealSchedule [false, true])) ∧
    ¬ CoinsDrawsFresh (bufParams 192 ae pqDist) 2 :=
  ⟨coinsDrawsFresh_buf_sched 192 ae pqDist [false, true] (by simp [schedCost]),
    not_coinsDrawsFresh_buf_le_192 192 le_rfl ae pqDist⟩

/-- Whether an answer of key generation has a private key whose byte 1 is zero. -/
def privByte1Zero : GenAns → Bool
  | .ok k => match k.2.key with
    | .DjbPrivateKey c => decide (c.val.getD 1 0#u8 = 0#u8)
  | .error _ => false

/-- A two-query `GenFresh` adversary: one draw without the encapsulation, then one draw with it.
It compares two Booleans: whether byte 1 of the first sampled private key is zero, and whether
byte 1 of the second is zero (`privByte1Zero`). It outputs whether they are equal, so its output
depends on the sampled private keys. A generator that returned the same key-generation answer
twice would make it output `true` on every run. -/
def mixedProbe {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) (pk : PQPub) :
    GenFreshAdversary P where
  run := do
    let a₁ ← query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => false))
    let a₂ ← query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => true))
    pure (privByte1Zero a₁.1 == privByte1Zero a₂.1)

theorem mixedProbe_bound {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) (pk : PQPub) :
    (mixedProbe P pk).run.IsQueryBoundP (· matches Sum.inr _) 2 := by
  simp [mixedProbe, isQueryBoundP_query_bind_iff]

/-- **Mixed-pattern probe.** On a 320-byte buffer, the adversary `mixedProbe`, which mixes a
draw without encapsulation with a draw with it and compares the two Booleans `privByte1Zero` of the
two answers (whether byte 1 of each sampled private key is zero), has generator advantage `0`. -/
theorem mixedProbe_advantage_zero {Msg C : Type} (hX : X25519SecretContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hEncL : LibcruxKyberEncapsTotal)
    (hCtRef : LibcruxCiphertextAsRef)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) (pk : PQPub) :
    genFreshAdvantage (bufParams 320 ae pqDist) (mixedProbe (bufParams 320 ae pqDist) pk) = 0 :=
  genFreshAdvantage_eq_zero_of_fresh _ hX hPkFrom hEncL hCtRef _
    (mixedProbe_bound _ pk) (coinsDrawsFresh_buf 2 320 (by norm_num) ae pqDist)

/-! ## Group 2: Guarded relay `fitGuard`, `guardedHonestA`, and joint satisfiability -/

/-- Replace any bundle whose Kyber public key does not fit in `Usize.max` with the fallback `w₀`;
leave all other messages unchanged. -/
def fitGuard {C : Type} (w₀ : UMsg codeTypes C) : UMsg codeTypes C → UMsg codeTypes C
  | .bundle B => if B.kyber.key_data.data.length < Usize.max then .bundle B else w₀
  | w => w

theorem fitGuard_fits {C : Type} {w₀ : UMsg codeTypes C} (hw₀ : FitsInMemoryCode w₀)
    (w : UMsg codeTypes C) : FitsInMemoryCode (fitGuard w₀ w) := by
  cases w with
  | bundle B =>
    dsimp only [fitGuard]
    split_ifs with h
    · exact h
    · exact hw₀
  | initial _ _ => trivial
  | confirmation _ => trivial

theorem fitGuard_eq_self {C : Type} {w₀ w : UMsg codeTypes C} (hw : FitsInMemoryCode w) :
    fitGuard w₀ w = w := by
  cases w with
  | bundle B =>
    simp only [fitGuard, FitsInMemoryCode] at hw ⊢
    simp [hw]
  | initial _ _ => rfl
  | confirmation _ => rfl

/-- Guarded honest relay adversary: identical to `honestA w₀`, except that `fitGuard w₀` is applied
to all three forwarded messages. -/
def guardedHonestA {m : Type → Type} {Msg C TK : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    (w₀ : UMsg codeTypes C) : AKE.UAKE.Adversary proto where
  State := Unit
  challenge _ _ := do
    let (sid, b?) ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr .openT)
    let r₁ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepChallenge (fitGuard w₀ (b?.getD w₀))))
    let r₂ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepT sid (fitGuard w₀ (r₁.elim id fun _ => w₀))))
    let _ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepChallenge (fitGuard w₀ (r₂.elim id fun _ => w₀))))
    pure ()
  post _ _ := pure false

/-- `guardedHonestA w₀` stays within `honestBudget`. -/
theorem guardedHonestA_within {m : Type → Type} {Msg C TK : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    (w₀ : UMsg codeTypes C) :
    (guardedHonestA (proto := proto) w₀).Within honestBudget := by
  refine ⟨fun uk w => ?_, fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  simp only [guardedHonestA, honestBudget, AKE.UAKE.WithinPhase, bind_pure_comp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      not_true_eq_false, Order.lt_one_iff, or_true, ↓reduceIte, tsub_self, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_one_iff, or_self, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_two_iff, zero_le, or_self, ↓reduceIte,
      true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]

/-- `guardedHonestA w₀` sends only fitting code messages whenever `w₀` fits in memory. -/
theorem guardedHonestA_fitting {m : Type → Type} {Msg C TK : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    {w₀ : UMsg codeTypes C} (hw₀ : FitsInMemoryCode w₀) :
    (guardedHonestA (proto := proto) w₀).SendsFittingCodeMessages := by
  refine ⟨fun uk w => ?_, fun _ _ => trivial⟩
  dsimp only [guardedHonestA]
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp, fun ⟨sid, b?⟩ => ?_⟩
  dsimp only
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp [fitGuard_fits hw₀], fun r₁ => ?_⟩
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp [fitGuard_fits hw₀], fun r₂ => ?_⟩
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  exact ⟨by simp [fitGuard_fits hw₀], fun _ => trivial⟩

/-- `idleA` sends only fitting code messages vacuously. -/
theorem idleA_fitting {m : Type → Type} {Msg C TK : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)} :
    (idleA : AKE.UAKE.Adversary proto).SendsFittingCodeMessages :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- On any stateful oracle implementation whose supported answers only return messages satisfying
`FitsInMemoryCode`, `guardedHonestA w₀` has the exact same distribution as `honestA w₀` (and
identical `post` stage). -/
theorem guardedHonestA_eq_honestA_on_fitting {m : Type → Type} {Msg C TK σ : Type}
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    {w₀ : UMsg codeTypes C} (hw₀ : FitsInMemoryCode w₀)
    (impl : QueryImpl (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (StateT σ (RustOracleComp unifSpec)))
    (hopen : ∀ s p, p ∈ support ((impl (Sum.inr .openT)).run s) →
      ∀ b ∈ p.1.2, FitsInMemoryCode b)
    (hch : ∀ w s p, p ∈ support ((impl (Sum.inr (.stepChallenge w))).run s) →
      ∀ w', p.1 = .inl w' → FitsInMemoryCode w')
    (hstep : ∀ sid w s p, p ∈ support ((impl (Sum.inr (.stepT sid w))).run s) →
      ∀ w', p.1 = .inl w' → FitsInMemoryCode w')
    (uk : AliceLT codeTypes Msg) (w : Option (UMsg codeTypes C)) (s₀ : σ) :
    letI : MeasurableSpace (Unit × σ) := ⊤
    rustRuntime.evalDist (α := Unit × σ)
        ((simulateQ impl ((guardedHonestA (proto := proto) w₀).challenge uk w)).run s₀) =
      rustRuntime.evalDist (α := Unit × σ)
        ((simulateQ impl ((honestA (proto := proto) w₀).challenge uk w)).run s₀) ∧
    (guardedHonestA (proto := proto) w₀).post = (honestA (proto := proto) w₀).post := by
  refine ⟨?_, rfl⟩
  let _ : MeasurableSpace (Unit × σ) := ⊤
  dsimp only [guardedHonestA, honestA]
  rw [rustRuntime_coherent.evalDist_eq, rustRuntime_coherent.evalDist_eq,
    ExceptT.evalDist_eq_comap_ok, ExceptT.evalDist_eq_comap_ok]
  congr 1
  rw [HasQuery.instOfMonadLift_query, rust_simQ_query_bind, rust_simQ_query_bind]
  refine rust_run_evalDist_bind_congr_of_support _ _ _ fun ⟨⟨sid, b?⟩, s₁⟩ h1 => ?_
  dsimp only
  have hb_fit : FitsInMemoryCode (b?.getD w₀) := by
    cases b? with
    | none => exact hw₀
    | some b => exact hopen s₀ _ h1 b rfl
  rw [fitGuard_eq_self hb_fit, HasQuery.instOfMonadLift_query,
    rust_simQ_query_bind, rust_simQ_query_bind]
  refine rust_run_evalDist_bind_congr_of_support _ _ _ fun ⟨r₁, s₂⟩ h2 => ?_
  dsimp only
  have hr1_fit : FitsInMemoryCode (r₁.elim id fun _ => w₀) := by
    cases r₁ with
    | inl w' => exact hch _ s₁ _ h2 w' rfl
    | inr _ => exact hw₀
  rw [fitGuard_eq_self hr1_fit, HasQuery.instOfMonadLift_query,
    rust_simQ_query_bind, rust_simQ_query_bind]
  refine rust_run_evalDist_bind_congr_of_support _ _ _ fun ⟨r₂, s₃⟩ h3 => ?_
  dsimp only
  have hr2_fit : FitsInMemoryCode (r₂.elim id fun _ => w₀) := by
    cases r₂ with
    | inl w' => exact hstep sid _ s₂ _ h3 w' rfl
    | inr _ => exact hw₀
  rw [fitGuard_eq_self hr2_fit]

/-- Null AEAD scheme over `codeTypes`: encrypts to `()` and never decrypts. -/
def nullCodeAE : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) Unit where
  encrypt _ _ _ := pure ()
  decrypt _ _ _ := none

/-- Toy parameter record backed by `bufCoins 160`, `nullCodeAE`, and `pure fixturePQ`. -/
def toyP : Params (List U8) Unit Unit Unit Unit :=
  bufParams 160 nullCodeAE (pure fixturePQ)

/-- Toy parameter record backed by `bufCoins 320`, enough for the two challenge draws of
`honestBudget`. -/
def toyP320 : Params (List U8) Unit Unit Unit Unit :=
  bufParams 320 nullCodeAE (pure fixturePQ)

/-- Public protocol parameters for a supplied `DeviceId` with short ASCII names and version 4. -/
def toyPrm (d : libsignal_core.address.DeviceId) : UParams codeTypes where
  a := ⟨"alice", d⟩
  b := ⟨"bob", d⟩
  version := 4#u8
  tail := (1#u32,
    { message_version := 4#u8
      sender_ratchet_key := ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩
      counter := 0#u32
      previous_counter := 0#u32
      ciphertext := Slice.from [] (by scalar_tac)
      pq_ratchet := { slice := Slice.from [] (by scalar_tac) }
      addresses := none
      serialized := Slice.from [] (by scalar_tac) },
    Slice.from [] (by scalar_tac))
  idEC _ := 1#u32
  idPQ _ := 2#u32

/-- Public code constants for a supplied `DeviceId`. -/
def toyCC (d : libsignal_core.address.DeviceId) : CodeConsts where
  tsS := ⟨0#u64⟩
  tsK := ⟨0#u64⟩
  regIdB := 2#u32
  deviceIdB := d

theorem fixturePQ_shape : PQKeyPairShape fixturePQ := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  all_goals
    simp only [fixturePQ]
    rw [Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
    rfl

theorem toyPrm_addrFits (d : libsignal_core.address.DeviceId) :
    AddressFitsInMemory (toyPrm d).a ∧ AddressFitsInMemory (toyPrm d).b := by
  refine ⟨addressFitsInMemory_of_le_u32 _ ?_, addressFitsInMemory_of_le_u32 _ ?_⟩
  · have h : ("alice" : String).utf8ByteSize = 5 := by decide
    simp only [toyPrm, h, U32.max]; scalar_tac
  · have h : ("bob" : String).utf8ByteSize = 3 := by decide
    simp only [toyPrm, h, U32.max]; scalar_tac

private theorem lt_two_pow_768 {n : ℕ} (h : n < 16) : n < 2 ^ 768 := by
  have h1 : (16 : ℕ) = 2 ^ 4 := by decide
  have h2 : 2 ^ 4 < 2 ^ 768 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

theorem toy_pqKeyShape (n : ℕ) :
    ∀ kp ∈ support (bufParams n nullCodeAE (pure fixturePQ)).pqKeygen, PQKeyPairShape kp := by
  intro kp hkp
  simp only [bufParams, MonadAttach.support_pure, Set.mem_singleton_iff] at hkp
  subst hkp
  exact fixturePQ_shape

/-- From the contracts on outside crates, the buffer parameters with `160 * q` bytes satisfy every
field of `ExtractedContracts` for `q` draws: the remaining fields are the buffer generator's
totality on the universal domain, `coinsDrawsFresh_buf`, the key shape, and the addresses. -/
theorem extractedContracts_buf {Msg C : Type} (n q : ℕ) (hn : 160 * q ≤ n)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) (pqDist : ProbComp PQKeyPair)
    (hpq : ∀ kp ∈ support pqDist, PQKeyPairShape kp) (prm : UParams codeTypes)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    ExtractedContracts (bufParams n ae pqDist) prm q where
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
  drawsFresh := coinsDrawsFresh_buf q n hn ae pqDist
  pqKeyShape := hpq
  addrFits := hAddr

/-- The KEM-only premises hold at the toy parameters with `εpk = 1` and `δ = 1`, given the
ciphertext round-trip contract. -/
theorem toy_extractedKEMContracts (n : ℕ) (hCtRT : LibcruxCiphertextRoundTrip) :
    ExtractedKEMContracts (bufParams n nullCodeAE (pure fixturePQ)) 1 1 where
  ctRoundTrip := hCtRT
  pkMaxProb pk := by
    calc (Pr{let y ← (·.public_key) <$> (bufParams n nullCodeAE (pure fixturePQ)).pqKeygen}[
          y = pk]).toReal
        ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)
      _ = 1 := ENNReal.toReal_one
  deltaCorrect := by simp [LibcruxKyberDeltaCorrect]

/-- Joint satisfiability of the premises of `pqxdh_secure_dh_extracted`: from the contracts on
outside crates, the shared record holds at `toyP` for `idleA` and `Budget.zero` (one draw), and at
`toyP320` for `guardedHonestA` and `honestBudget` (two draws), together with the adversary
premises, for every `hasOPK` and `kind`. -/
theorem jointSat_dh (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    (ExtractedContracts toyP prm (max 1 AKE.UAKE.Budget.zero.ch.challenges) ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).Within
        AKE.UAKE.Budget.zero) ∧
    (ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).SendsFittingCodeMessages ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within
        honestBudget) := by
  intro prm cc w₀
  refine ⟨⟨extractedContracts_buf 160 _ (by decide) _ _ (toy_pqKeyShape 160) prm
      (toyPrm_addrFits d) hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid,
      idleA_fitting, idleA_within⟩,
    ⟨extractedContracts_buf 320 _ (by decide) _ _ (toy_pqKeyShape 320) prm
      (toyPrm_addrFits d) hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL hS H hH hUuid,
      guardedHonestA_fitting trivial, guardedHonestA_within _⟩⟩

/-- Joint satisfiability of the premises of `pqxdh_secure_kem_extracted`: the premises of
`jointSat_dh`, the KEM-only record with `εpk = 1` and `δ = 1`, and the budget bound `hβF` for both
budgets. -/
theorem jointSat_kem (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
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
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).SendsFittingCodeMessages ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within
        honestBudget ∧
      honestBudget.ch.steps + honestBudget.po.steps + 1 < 2 ^ 768) := by
  intro prm cc w₀
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := jointSat_dh d hasOPK kind hX hXA hPkFrom hSkFrom hCtFrom
    hCtRef hEncL hDecL hS H hH hUuid
  exact ⟨⟨h1, toy_extractedKEMContracts 160 hCtRT, h2, h3, lt_two_pow_768 (by decide)⟩,
    ⟨h4, toy_extractedKEMContracts 320 hCtRT, h5, h6, lt_two_pow_768 (by decide)⟩⟩

/-- Joint satisfiability of all non-contract premises of `fullExp_noLostMass` at `toyP` for both
`idleA` and `guardedHonestA`, for every `hasOPK` and `kind`. -/
theorem jointSat_noLostMass (d : libsignal_core.address.DeviceId) (hasOPK : Bool)
    (kind : PrekeyKind) :
    let prm := toyPrm d
    let cc := toyCC d
    let Dom : List U8 → Prop := fun _ => True
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    RngTotal toyP.cryptoRngInst.RngCoreInst Dom ∧
    RngTotal toyP.rngInst.rand_core_1RngCoreInst Dom ∧
    (∀ r ∈ support toyP.coins, Dom r) ∧
    (∀ kp ∈ support toyP.pqKeygen, PQKeyPairShape kp) ∧
    (AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b) ∧
    (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
    (guardedHonestA (proto := uakeCode toyP prm () hasOPK kind cc) w₀).SendsFittingCodeMessages :=
  ⟨rngTotal_buf, rngTotal_buf, fun _ _ => trivial, toy_pqKeyShape 160, toyPrm_addrFits d,
    idleA_fitting, guardedHonestA_fitting trivial⟩

/-! ## Group 3b: The bundled headlines state exactly the unbundled bounds

The headlines of `Protocols/PQXDH/Security.lean` take their premises in `ExtractedContracts` and
`ExtractedKEMContracts`. Their proofs derive them from the unbundled `_total` forms of
`Protocols/PQXDH/Security/Full.lean`; the two examples below give the other direction, so each
headline is logically equivalent to its `_total` form. -/

/-- The bundled Diffie-Hellman headline implies the unbundled `uakeInitiator_secure_dh_total`.
This is an interface check: it applies `pqxdh_secure_dh_extracted`, so it inherits the deferred
proofs behind that headline and its axiom closure contains `sorryAx`. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') :=
  pqxdh_secure_dh_extracted P prm msg hasOPK kind cc A hA β hβ
    ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hS, ⟨H, hH⟩, hUuid,
      ⟨Dom, hRng, hSigRng, hCoins⟩, hFresh, hPQ, hAddr⟩

/-- The bundled KEM-based headline implies the unbundled `uakeInitiator_secure_kem_total`.
This is an interface check: it applies `pqxdh_secure_kem_extracted`, so it inherits the deferred
proofs behind that headline and its axiom closure contains `sorryAx`. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (εpk : ℝ) (hpk : ∀ pk : PQPub,
      (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal ≤ εpk)
    (δ : ℝ≥0) (hδ : LibcruxKyberDeltaCorrect P δ)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hFresh : CoinsDrawsFresh P (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') :=
  pqxdh_secure_kem_extracted P prm msg hasOPK kind cc A hA β hβ hβF
    ⟨hX, hXA, hPkFrom, hSkFrom, hCtFrom, hCtRef, hEncL, hDecL, hS, ⟨H, hH⟩, hUuid,
      ⟨Dom, hRng, hSigRng, hCoins⟩, hFresh, hPQ, hAddr⟩
    εpk δ ⟨hCtRT, hpk, hδ⟩

/-! ## Group 3c: The code-side headlines and their earlier statements

The earlier statements of the two code-side headlines passed the reduction and scheme arguments
explicitly and wrote the statistical terms as `(β.ch.steps : ℝ) * (1 / 2 ^ 250)`,
`((δ : ℝ≥0∞)).toReal` and `(Fintype.card Key : ℝ) ^ 3`, with the KEM terms in three groups. The
examples below write each earlier right-hand side word for word, naming the arguments that are now
implicit, and show both directions using only `mul_one_div`, `ENNReal.coe_toReal`, `card_key`,
`pow_mul` and `ring`. With the scheme implicit, `AEAD.INT_CTXT_D_Advantage` takes its key and
associated-data types from the adversary instead of from `P.aead`; the two spellings are equal by
`rfl`, which bridges them before `ring`. The earlier-to-current examples are sorry-free; the
current-to-earlier ones apply the live headline and inherit `sorryAx`. -/

/-- The earlier Diffie-Hellman right-hand side implies the current one. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β : AKE.UAKE.Budget) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage (o := o) codeGood
          (odhRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) A')
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .dh A')
      + genODHAdvantage (o := o) codeGood
          (odhRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) A')
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .dh A') →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .dh A').advantage.toReal + (β.ch.steps : ℝ) / 2 ^ 250
      + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := by
  intro o A' h
  have e₅ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₅ .dh A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') := rfl
  have e₆ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₆ .dh A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := rfl
  rw [e₅, e₆, mul_one_div] at h
  exact h.trans_eq (by ring)

/-- The current Diffie-Hellman headline implies its earlier statement. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges)) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .dh A').advantage.toReal
      + (β.ch.steps : ℝ) * (1 / 2 ^ 250)
      + genODHAdvantage (o := o) codeGood
          (odhRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) A')
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .dh A')
      + genODHAdvantage (o := o) codeGood
          (odhRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) A')
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .dh A') := by
  have h := pqxdh_secure_dh_extracted P prm msg hasOPK kind cc A hA β hβ hC
  intro o A'
  have e₅ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₅ .dh A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') := rfl
  have e₆ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₆ .dh A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A') := rfl
  rw [e₅, e₆, mul_one_div]
  dsimp only [o, A'] at h ⊢
  exact h.trans_eq (by ring)

/-- The earlier KEM-based right-hand side implies the current one. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) (β : AKE.UAKE.Budget)
    (εpk : ℝ) (δ : ℝ≥0) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage (o := o) keyToSlice
            (ccaRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
            (prfRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β))
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage (o := o) keyToSlice
            (ccaRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
            (prfRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
              (prfHitRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
                (kind := kind) codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .pq A') →
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) *
          ((δ : ℝ)
          + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
          + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
      + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := by
  intro o A' h
  have e₅ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₅ .pq A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') := rfl
  have e₆ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₆ .pq A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := rfl
  have hcard : (Fintype.card Key : ℝ) ^ 3 = 2 ^ 768 := by
    rw [card_key, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [e₅, e₆, ENNReal.coe_toReal] at h
  rw [← hcard]
  exact h.trans_eq (by ring)

/-- The current KEM-based headline implies its earlier statement. -/
example {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg) (hasOPK : Bool)
    (kind : PrekeyKind) (cc : CodeConsts)
    (A : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (hA : A.SendsFittingCodeMessages)
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (hβF : β.ch.steps + β.po.steps + 1 < 2 ^ 768)
    (hC : ExtractedContracts P prm (max 1 β.ch.challenges))
    (εpk : ℝ) (δ : ℝ≥0) (hKem : ExtractedKEMContracts P εpk δ) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind A
    fullAdvantage P prm msg hasOPK kind cc A ≤
      (sigRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .pq A').advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * ((δ : ℝ≥0∞)).toReal
      + (mult kind β : ℝ) *
          (genCCAAdvantage (o := o) keyToSlice
            (ccaRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
            (prfRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β))
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₅ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .pq A')
      + (mult kind β : ℝ) *
          (genCCAAdvantage (o := o) keyToSlice
            (ccaRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
            (prfRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A' β)
          + genPRFAdvantage (o := o) codeGood keyToSlice
              (prfHitRed (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
                (kind := kind) codeFreshIn A' β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aead := P.aead)
          (aeRed₆ (o := o) (ae := P.aead) (prm := prm) (msg := msg) (hasOPK := hasOPK)
            (kind := kind) .pq A') := by
  have h := pqxdh_secure_kem_extracted P prm msg hasOPK kind cc A hA β hβ hβF hC εpk δ hKem
  intro o A'
  have e₅ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₅ .pq A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') := rfl
  have e₆ : AEAD.INT_CTXT_D_Advantage (aead := P.aead) (aeRed₆ .pq A') =
      AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A') := rfl
  have hcard : (Fintype.card Key : ℝ) ^ 3 = 2 ^ 768 := by
    rw [card_key, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [e₅, e₆, ENNReal.coe_toReal]
  rw [← hcard] at h
  dsimp only [o, A'] at h ⊢
  exact h.trans_eq (by ring)

/-! ## Group 3d: The model theorems in their earlier spelling

The reductions and game advantages now take their setting arguments implicitly. Each example
states the earlier text of a model theorem word for word, giving those arguments by name, and
proves it with one `exact` of the current theorem. Both are sorry-free (the model theorems' axiom
closures are checked in `ProtocolsTest/PQXDH/SecurityAxioms.lean`). -/

/-- The earlier statement of `Protocols.Models.PQXDHGen.pqxdh_secure_dh`. -/
example {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (εdh : ℝ) (h : Protocols.Models.PQXDHGen.UAKE.DHReqs o valid shape good cipher εdh)
    (A : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .dh A).advantage.toReal + (β.ch.steps : ℝ) * εdh
      + genODHAdvantage (o := o) good
          (odhRed₅ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            A)
      + AEAD.INT_CTXT_D_Advantage (aead := ae)
          (aeRed₅ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            .dh A)
      + genODHAdvantage (o := o) good
          (odhRed₆ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            A)
      + AEAD.INT_CTXT_D_Advantage (aead := ae)
          (aeRed₆ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            .dh A) :=
  Protocols.Models.PQXDHGen.pqxdh_secure_dh o ae prm msg hasOPK kind valid shape good cipher εdh h
    A β hβ

/-- The earlier statement of `Protocols.Models.PQXDHGen.pqxdh_secure_pq`. -/
example {t : Types} {Msg C : Type}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] [Fintype t.Key]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind)
    (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)
    (κ : Type) [SampleableType κ] (enc : κ → t.Bytes) (εpk : ℝ) (δ : ℝ≥0∞)
    (A : AKE.UAKE.Adversary (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o ae prm msg hasOPK kind))
    (β : AKE.UAKE.Budget) (hβ : A.Within β) (freshIn : List (GIn t) → GIn t)
    (h : Protocols.Models.PQXDHGen.UAKE.PQReqs o enc valid shape good cipher εpk δ β freshIn) :
    AKE.UAKE.partneredAdvantage ProbCompRuntime.probComp
        (genPartnering o ae prm msg hasOPK kind) A ≤
      (sigRed (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
          .pq A).advantage.toReal + collTerm kind β εpk
      + (mult kind β : ℝ) * δ.toReal
      + (mult kind β : ℝ) * (genCCAAdvantage (o := o) enc
            (ccaRed₅ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A β)
          + genPRFAdvantage (o := o) good enc
            (prfRed₅ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A β))
      + AEAD.INT_CTXT_D_Advantage (aead := ae)
          (aeRed₅ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            .pq A)
      + (mult kind β : ℝ) * (genCCAAdvantage (o := o) enc
            (ccaRed₆ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A β)
          + genPRFAdvantage (o := o) good enc
            (prfRed₆ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) A β)
          + genPRFAdvantage (o := o) good enc
            (prfHitRed (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK)
              (kind := kind) freshIn A β)
          + (β.ch.steps + β.po.steps : ℝ) / (Fintype.card t.Key : ℝ) ^ 3)
      + AEAD.INT_CTXT_D_Advantage (aead := ae)
          (aeRed₆ (o := o) (ae := ae) (prm := prm) (msg := msg) (hasOPK := hasOPK) (kind := kind)
            .pq A) :=
  Protocols.Models.PQXDHGen.pqxdh_secure_pq o ae prm msg hasOPK kind valid shape good cipher κ enc
    εpk δ A β hβ freshIn h

/-! ## Group 3e: The ε-form corollaries at `ε = 1`

The corollaries `pqxdh_secure_dh_eps_extracted` and `pqxdh_secure_kem_eps_extracted` take premises
that bound the advantage of every adversary of a game. At `ε = 1` the five game bounds hold for
every `P`, with no hypothesis (`eps_one_premises`). `jointSat_dh_eps` and `jointSat_kem_eps` take
the same outside-crate contracts as `jointSat_dh` and `jointSat_kem` as hypotheses. Under them, the
toy fixtures satisfy the combined premises of the corollaries. The resulting bounds exceed `1 / 2`
and say nothing about security. -/

private theorem prob_toReal_le_one (p : ℝ≥0∞) (hp : p ≤ 1) : p.toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp

private theorem abs_sub_toReal_le_one (p q : ℝ≥0∞) (hp : p ≤ 1) (hq : q ≤ 1) :
    |p.toReal - q.toReal| ≤ 1 := by
  have h1 := prob_toReal_le_one p hp
  have h2 := prob_toReal_le_one q hq
  have h3 := ENNReal.toReal_nonneg (a := p)
  have h4 := ENNReal.toReal_nonneg (a := q)
  rw [abs_le]; constructor <;> linarith

/-- The five all-adversary premises of the ε-form corollaries hold with `ε = 1`, for every `P`. -/
theorem eps_one_premises {Rand Msg C IdC IdK : Type} [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) :
    let o := codeOps P.withCodeKeygen
    (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ 1) ∧
    (∀ B : GenODHAdversary o, genODHAdvantage codeGood B ≤ 1) ∧
    (∀ B : GenCCAAdversary o, genCCAAdvantage keyToSlice B ≤ 1) ∧
    (∀ B : GenPRFAdversary o, genPRFAdvantage codeGood keyToSlice B ≤ 1) ∧
    (∀ B : AEAD.INT_CTXT_D_Adversary P.aead, AEAD.INT_CTXT_D_Advantage B ≤ 1) := by
  intro o
  refine ⟨fun B => ?_, fun B => ?_, fun B => ?_, fun B => ?_, fun B => ?_⟩
  · exact prob_toReal_le_one _ (by
      unfold SignatureAlg.JointAdversary.advantage; exact prEvent_le_one _)
  · exact abs_sub_toReal_le_one _ _ (prEvent_le_one _) (prEvent_le_one _)
  · exact abs_sub_toReal_le_one _ _ (prEvent_le_one _) (prEvent_le_one _)
  · exact abs_sub_toReal_le_one _ _ (prEvent_le_one _) (prEvent_le_one _)
  · exact prob_toReal_le_one _ (prEvent_le_one _)

/-- Joint satisfiability of the premises of `pqxdh_secure_dh_eps_extracted` with `ε = 1`: the
premises of `jointSat_dh` and the three all-adversary bounds, at `toyP` for `idleA` and at
`toyP320` for `guardedHonestA`. -/
theorem jointSat_dh_eps (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    let o := codeOps toyP.withCodeKeygen
    let o' := codeOps toyP320.withCodeKeygen
    (ExtractedContracts toyP prm (max 1 AKE.UAKE.Budget.zero.ch.challenges) ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).Within
        AKE.UAKE.Budget.zero ∧
      (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ 1) ∧
      (∀ B : GenODHAdversary o, genODHAdvantage codeGood B ≤ 1) ∧
      (∀ B : AEAD.INT_CTXT_D_Adversary toyP.aead, AEAD.INT_CTXT_D_Advantage B ≤ 1)) ∧
    (ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc)
        w₀).SendsFittingCodeMessages ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within
        honestBudget ∧
      (∀ B : SignatureAlg.JointAdversary (sigOf o') o'.agree, B.advantage.toReal ≤ 1) ∧
      (∀ B : GenODHAdversary o', genODHAdvantage codeGood B ≤ 1) ∧
      (∀ B : AEAD.INT_CTXT_D_Adversary toyP320.aead, AEAD.INT_CTXT_D_Advantage B ≤ 1)) := by
  intro prm cc w₀ o o'
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := jointSat_dh d hasOPK kind hX hXA hPkFrom hSkFrom hCtFrom
    hCtRef hEncL hDecL hS H hH hUuid
  obtain ⟨s, e, -, -, a⟩ := eps_one_premises toyP
  obtain ⟨s', e', -, -, a'⟩ := eps_one_premises toyP320
  exact ⟨⟨h1, h2, h3, s, e, a⟩, ⟨h4, h5, h6, s', e', a'⟩⟩

/-- Joint satisfiability of the premises of `pqxdh_secure_kem_eps_extracted` with `ε = 1`: the
premises of `jointSat_kem` and the four all-adversary bounds, at `toyP` for `idleA` and at
`toyP320` for `guardedHonestA`. -/
theorem jointSat_kem_eps (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    let o := codeOps toyP.withCodeKeygen
    let o' := codeOps toyP320.withCodeKeygen
    (ExtractedContracts toyP prm (max 1 AKE.UAKE.Budget.zero.ch.challenges) ∧
      ExtractedKEMContracts toyP 1 1 ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).SendsFittingCodeMessages ∧
      (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK kind cc)).Within
        AKE.UAKE.Budget.zero ∧
      AKE.UAKE.Budget.zero.ch.steps + AKE.UAKE.Budget.zero.po.steps + 1 < 2 ^ 768 ∧
      (∀ B : SignatureAlg.JointAdversary (sigOf o) o.agree, B.advantage.toReal ≤ 1) ∧
      (∀ B : GenCCAAdversary o, genCCAAdvantage keyToSlice B ≤ 1) ∧
      (∀ B : GenPRFAdversary o, genPRFAdvantage codeGood keyToSlice B ≤ 1) ∧
      (∀ B : AEAD.INT_CTXT_D_Adversary toyP.aead, AEAD.INT_CTXT_D_Advantage B ≤ 1)) ∧
    (ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
      ExtractedKEMContracts toyP320 1 1 ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc)
        w₀).SendsFittingCodeMessages ∧
      (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀).Within
        honestBudget ∧
      honestBudget.ch.steps + honestBudget.po.steps + 1 < 2 ^ 768 ∧
      (∀ B : SignatureAlg.JointAdversary (sigOf o') o'.agree, B.advantage.toReal ≤ 1) ∧
      (∀ B : GenCCAAdversary o', genCCAAdvantage keyToSlice B ≤ 1) ∧
      (∀ B : GenPRFAdversary o', genPRFAdvantage codeGood keyToSlice B ≤ 1) ∧
      (∀ B : AEAD.INT_CTXT_D_Adversary toyP320.aead, AEAD.INT_CTXT_D_Advantage B ≤ 1)) := by
  intro prm cc w₀ o o'
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩⟩ := jointSat_kem d hasOPK kind hX hXA hPkFrom
    hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hS H hH hUuid
  obtain ⟨s, -, c, p, a⟩ := eps_one_premises toyP
  obtain ⟨s', -, c', p', a'⟩ := eps_one_premises toyP320
  exact ⟨⟨h1, h2, h3, h4, h5, s, c, p, a⟩, ⟨h6, h7, h8, h9, h10, s', c', p', a'⟩⟩

/-- `pqxdh_secure_dh_eps_extracted` applies to `guardedHonestA` at `toyP320` with `ε = 1`. The
bound exceeds `1 / 2`, and the example inherits `sorryAx` from the corollary. -/
example (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    fullAdvantage toyP320 prm () hasOPK kind cc
        (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀) ≤
      1 + (honestBudget.ch.steps : ℝ) / 2 ^ 250 + 2 * 1 + 2 * 1 := by
  intro prm cc w₀
  obtain ⟨-, ⟨hC, hA, hβ, hs, ho, ha⟩⟩ := jointSat_dh_eps d hasOPK kind hX hXA hPkFrom hSkFrom
    hCtFrom hCtRef hEncL hDecL hS H hH hUuid
  exact pqxdh_secure_dh_eps_extracted toyP320 prm () hasOPK kind cc _ hA honestBudget hβ hC 1 1 1
    hs ho ha

/-- `pqxdh_secure_kem_eps_extracted` applies to `guardedHonestA` at `toyP320` with `ε = 1`,
`εpk = 1` and `δ = 1`. The bound exceeds `1 / 2`, and the example inherits `sorryAx` from the
corollary. -/
example (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    fullAdvantage toyP320 prm () hasOPK kind cc
        (guardedHonestA (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀) ≤
      1 + collTerm kind honestBudget 1
      + (mult kind honestBudget : ℝ) *
          (((1 : ℝ≥0) : ℝ) + 2 * 1 + 3 * 1
          + (honestBudget.ch.steps + honestBudget.po.steps : ℝ) / 2 ^ 768)
      + 2 * 1 := by
  intro prm cc w₀
  obtain ⟨-, ⟨hC, hKem, hA, hβ, hβF, hs, hc, hp, ha⟩⟩ := jointSat_kem_eps d hasOPK kind hX hXA
    hPkFrom hSkFrom hCtFrom hCtRef hCtRT hEncL hDecL hS H hH hUuid
  exact pqxdh_secure_kem_eps_extracted toyP320 prm () hasOPK kind cc _ hA honestBudget hβ hβF hC
    1 1 hKem 1 1 1 1 hs hc hp ha

/-! ## Group 4: No fault for the idle adversary (`codeExp_idle_noFault`) -/

private theorem mem_support_of_mem_liftM {α : Type} {p : ProbComp α} {a : α}
    (h : a ∈ support (liftM p : RustOracleComp unifSpec α)) : a ∈ support p := by
  simpa [ExceptT.mem_support_iff, ExceptT.run_liftM] using h

private theorem noError_codeGenKey {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (hX : X25519SecretContract)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    ∀ e, Except.error e ∉ support (codeGenKey P).run := by
  have hG : GenerateTotal := generateTotal_of_contracts hX
  dsimp only [codeGenKey]
  refine noError_bind _ _ (noError_liftM P.coins) fun r hr => ?_
  have hr' : r ∈ support P.coins := mem_support_of_mem_liftM hr
  obtain ⟨⟨kp, r'⟩, hkp, _, _⟩ :=
    exists_ok_of_spec (hG P.rngInst P.cryptoRngInst Dom hRng hSigRng r (hCoins r hr'))
  rw [hkp, liftResult_ok, pure_bind]
  exact noError_pure _

private theorem noError_codeSignAns {Rand Msg C IdC IdK : Type}
    (P : Params Rand Msg C IdC IdK) (hST : SignTotal)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (sk : ECPriv) (bs : Slice U8) :
    ∀ e, Except.error e ∉ support (codeSignAns P sk bs).run := by
  dsimp only [codeSignAns]
  refine noError_bind _ _ ?_ fun res _ => ?_
  · dsimp only [signBytes]
    refine noError_bind _ _ (noError_liftM P.coins) fun r hr => ?_
    have hr' : r ∈ support P.coins := mem_support_of_mem_liftM hr
    obtain ⟨⟨sig, r'⟩, hsig, -⟩ := exists_ok_of_spec
      (hST P.cryptoRngInst P.rngInst Dom hRng hSigRng sk bs r (hCoins r hr'))
    rw [hsig, liftResult_ok, pure_bind]
    exact noError_pure _
  · cases res with
    | Ok σ => exact noError_pure _
    | Err e =>
      dsimp only
      obtain ⟨e', hfrom⟩ :
          ∃ e', error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e = .ok e' := by
        cases e <;> exact ⟨_, rfl⟩
      rw [hfrom, liftResult_ok, pure_bind]
      exact noError_pure _

private theorem noError_codeHooks_setup {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hST : SignTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) (σ : CodeShared Rand) :
    ∀ e, Except.error e ∉ support
      (((codeHooks P prm msg hasOPK kind cc).setup).run σ).run := by
  have hgen := noError_codeGenKey P hX Dom hRng hSigRng hCoins
  have hsign := noError_codeSignAns P hST Dom hRng hSigRng hCoins
  dsimp only [codeHooks]
  rw [StateT.run_lift]
  refine noError_bind _ _ ?_ (fun _ _ => noError_pure _)
  refine noError_bind _ _ hgen fun ikA _ => ?_
  refine noError_bind _ _ hgen fun ikB _ => ?_
  refine noError_bind _ _ hgen fun spk _ => ?_
  obtain ⟨spkBytes, hser, -⟩ :=
    exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.1)
  have henc : encodeEC spk.1 = pure spkBytes := by
    dsimp only [encodeEC]; rw [hser, liftResult_ok]
  rw [henc, pure_bind]
  refine noError_bind _ _ (hsign ikB.2 spkBytes) fun σspk _ => ?_
  cases kind with
  | oneTime =>
    simp only [pure_bind]
    exact noError_pure _
  | lastResort =>
    refine noError_bind _ _ (noError_liftM P.pqKeygen) fun pq hpq => ?_
    have hpq' : pq ∈ support P.pqKeygen := mem_support_of_mem_liftM hpq
    have hshape := hPQ pq hpq'
    have hlen : pq.public_key.key_data.data.length < Usize.max := by
      have h1568 : pq.public_key.key_data.data.length = 1568 := hshape.2.2.1
      rw [h1568]
      exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
        (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
    obtain ⟨pqBytes, hserPQ, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key hlen)
    have hencK : encodeKEM pq.public_key = pure pqBytes := by
      dsimp only [encodeKEM]; rw [hserPQ, liftResult_ok]
    rw [hencK, pure_bind]
    refine noError_bind _ _ (hsign ikB.2 pqBytes) fun _ _ => ?_
    simp only [pure_bind]
    exact noError_pure _

/-- The code-side experiment against `idleA` never faults (`Pr[⊥] = 0`). -/
theorem codeExp_idle_noFault {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hST : SignTotal)
    (hPQ : ∀ kp ∈ support P.pqKeygen, PQKeyPairShape kp)
    (Dom : Rand → Prop) (hRng : RngTotal P.cryptoRngInst.RngCoreInst Dom)
    (hSigRng : RngTotal P.rngInst.rand_core_1RngCoreInst Dom)
    (hCoins : ∀ r ∈ support P.coins, Dom r) :
    rustRuntime.prFail (codeExp P prm msg hasOPK kind cc idleA) = 0 := by
  apply prFail_eq_zero_of_noError
  unfold codeExp
  refine noError_bind _ _ (noError_liftM P.coins) fun R₀ _ => ?_
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine noError_bind _ _ ?_ (fun _ _ => noError_pure _)
  unfold AKE.UAKE.PartneredExp
  rw [StateT.run_bind]
  refine noError_bind _ _
    (noError_codeHooks_setup P prm msg hasOPK kind cc hX hST hPQ Dom hRng hSigRng hCoins ⟨R₀, []⟩)
    fun ⟨⟨uk, tk⟩, σ₁⟩ _ => ?_
  rw [StateT.run_bind]
  refine noError_bind _ _ ?_ fun ⟨b, σ₂⟩ _ => ?_
  · simp only [codeLift, ProbCompLift.ofMonadLift, MonadHom.ofLift, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, StateT.run_bind, StateT.run_pure]
    exact noError_bind _ _ (noError_liftM ($ᵗ Bool)) fun _ _ => noError_pure _
  · have hUinit : (uakeCode P prm msg hasOPK kind cc).U.init uk =
        pure (.waitForMsg (AliceState.start uk)) := rfl
    have hUout : (uakeCode P prm msg hasOPK kind cc).U.output (AliceState.start uk) =
        pure none := rfl
    have hch : AKE.UAKE.challengeSession (codeLift Rand)
        (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc)) uk tk =
        pure (⟨none, ⟨[]⟩, []⟩, ((), ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩, tk)) := by
      unfold AKE.UAKE.challengeSession
      rw [hUinit, pure_bind]
      dsimp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
        AKE.UAKE.recordOpt, idleA]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, List.map_nil, hUout, Option.join_none]
    rw [StateT.run_bind, hch]
    have hpure : ∀ {α : Type} (a : α) (σ : CodeShared Rand),
        (pure a : CodeM Rand α).run σ = pure (a, σ) := fun _ _ => rfl
    erw [hpure]
    rw [pure_bind]
    have hfin : AKE.UAKE.finalizePartnered (codeLift Rand)
        (codePartnering P prm msg hasOPK kind cc)
        (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
        ((), ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩, tk) ⟨none, ⟨[]⟩, []⟩ b none =
        pure (false == b) := by
      unfold AKE.UAKE.finalizePartnered
      simp only [idleA, simulateQ_pure, StateT.run_pure, pure_bind, AKE.UAKE.revealedPartnered,
        List.mem_nil_iff, false_and, exists_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.isNone_none, ↓reduceIte]
    erw [hfin]
    erw [hpure]
    exact noError_pure _

/-! ## Group 5: Non-triviality (`extracted_rhs_lt_half_*`) -/

private theorem dropReplays_idleA_challenge_oneTime {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (cc : CodeConsts) (uk : AliceLT codeTypes Msg)
    (w : Option (UMsg codeTypes C)) :
    (dropReplays .oneTime (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK .oneTime)
      (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK .oneTime cc))).challenge uk w =
      pure () := by
  simp [dropReplays, AKE.UAKE.Adversary.reindex, idleA]

private theorem dropReplays_idleA_challenge_lastResort {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (cc : CodeConsts) (uk : AliceLT codeTypes Msg)
    (w : Option (UMsg codeTypes C)) :
    (dropReplays .lastResort (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK .lastResort)
      (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK .lastResort cc))).challenge uk w =
      pure ((), []) := by
  simp [dropReplays, AKE.UAKE.Adversary.reindex, idleA]

private theorem dropReplays_idleA_post {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (st) (k : Option Key) :
    (dropReplays kind (proto' := Protocols.Models.PQXDHGen.UAKE.uakeInitiator
        (codeOps P.withCodeKeygen) P.aead prm msg hasOPK kind)
      (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))).post st k =
      pure false := by
  cases kind <;> simp [dropReplays, AKE.UAKE.Adversary.reindex, idleA]

private theorem nullCodeAE_int_ctxt_zero (B : AEAD.INT_CTXT_D_Adversary nullCodeAE) :
    AEAD.INT_CTXT_D_Advantage B = 0 := by
  rw [AEAD.INT_CTXT_D_Advantage, AEAD.INT_CTXT_D_Game, ENNReal.toReal_eq_zero_iff]
  left
  rw [prEvent_eq_zero_iff]
  intro b hb
  simp only [mem_support_bind_iff, MonadAttach.support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨k, -, ⟨_, msgs, won⟩, hz, rfl⟩ := hb
  have hinv := OracleComp.simulateQ_run_preservesInv
    (AEAD.withUnif (AEAD.ctxtDecImpl nullCodeAE k)) (fun s => s.2 = false) ?_ B.run ([], false) rfl
    _ hz
  · simpa using hinv
  · refine QueryImpl.PreservesInv.add ?_ (QueryImpl.PreservesInv.add ?_ ?_)
    · intro q σ0 h z hz
      have hz' : ∃ y, (y, σ0) = z := by simpa [QueryImpl.liftTarget] using hz
      obtain ⟨y, rfl⟩ := hz'
      exact h
    · intro q σ0 h z hz
      simp_all [AEAD.ctxtDecImpl, nullCodeAE]
    · intro q σ0 h z hz
      simp_all [AEAD.ctxtDecImpl, nullCodeAE]

/-- Any computation making zero `Sum.inr` oracle queries simulates identically under any two
implementations of the right oracle. -/
private theorem simulateQ_withUnif_irrel_of_zero {ι : Type} {O : OracleSpec ι} {σ α : Type}
    {p : (unifSpec + O).Domain → Prop} [DecidablePred p] (hp : ∀ q, p (Sum.inr q))
    (impl₁ impl₂ : QueryImpl O (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + O) α)
    (hz : oa.IsQueryBoundP p 0) (s : σ) :
    (simulateQ (AEAD.withUnif impl₁) oa).run s = (simulateQ (AEAD.withUnif impl₂) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q oa' ih =>
    cases q with
    | inl u =>
      simp only [isQueryBoundP_query_bind_iff] at hz
      have hstep : ∀ (impl : QueryImpl O (StateT σ ProbComp)),
          (simulateQ (AEAD.withUnif impl)
            (liftM (OracleSpec.query (spec := unifSpec + O) (Sum.inl u)) >>= oa')).run s =
            (do
              let x ← (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
              (simulateQ (AEAD.withUnif impl) (oa' x)).run s) := by
        intro impl
        rw [simulateQ_bind, simulateQ_query]
        simp only [AEAD.withUnif, QueryImpl.add_apply_inl, QueryImpl.liftTarget,
          HasQuery.toQueryImpl, StateT.run_bind]
        simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run_pure]
      rw [hstep impl₁, hstep impl₂]
      congr 1; funext x
      have hzx : (oa' x).IsQueryBoundP p 0 := by
        have := hz.2 x
        split_ifs at this <;> simpa using this
      exact ih x hzx s
    | inr q' =>
      simp only [isQueryBoundP_query_bind_iff] at hz
      rcases hz.1 with hnot | hlt
      · exact absurd (hp q') hnot
      · exact absurd hlt (Nat.not_lt_zero _)

private theorem isQueryBoundP_liftM_zero {ι : Type} {O : OracleSpec ι} {α : Type}
    {p : (unifSpec + O).Domain → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (Sum.inl u))
    (y : ProbComp α) :
    (liftM y : OracleComp (unifSpec + O) α).IsQueryBoundP p 0 := by
  induction y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    change (liftComp (liftM (OracleSpec.query t) >>= k) (unifSpec + O)).IsQueryBoundP p 0
    rw [liftComp_bind, liftComp_query]
    exact (OracleComp.isQueryBoundP_bind (n := 0) (m := 0)
      (by
        rw [OracleComp.isQueryBoundP_map_iff]
        change (liftM (OracleSpec.query (spec := unifSpec + O) (Sum.inl t)) :
          OracleComp (unifSpec + O) _).IsQueryBoundP p 0
        rw [OracleComp.isQueryBoundP_query_iff]
        exact fun h => absurd h (hp t))
      (fun u _ => by simpa using ih u)).mono le_rfl

private theorem isQueryBoundP_bind_zero {ι : Type} {O : OracleSpec ι} {α β : Type}
    {p : (unifSpec + O).Domain → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (Sum.inl u))
    {oa : OracleComp (unifSpec + O) α} {f : α → OracleComp (unifSpec + O) β}
    (ha : oa.IsQueryBoundP p 0)
    (hf : ∀ x, (f x).IsQueryBoundP p 0) :
    (oa >>= f).IsQueryBoundP p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind q oa' ih =>
    cases q with
    | inl u =>
      simp only [isQueryBoundP_query_bind_iff] at ha
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (hp u), fun x => ?_⟩
      simp only [hp u, ↓reduceIte]
      exact ih x (by simpa [hp u] using ha.2 x)
    | inr q' =>
      simp only [isQueryBoundP_query_bind_iff] at ha
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      rcases ha.1 with hnot | hlt
      · exact ⟨Or.inl hnot, fun x => by
          simp only [hnot, ↓reduceIte]
          exact ih x (by simpa [hnot] using ha.2 x)⟩
      · exact absurd hlt (Nat.not_lt_zero _)

private theorem simChallenge_of_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {K UK TK W : Type} {lift : ProbCompLift m} {proto : AKE.UAKE.Scheme m K UK TK W}
    {S : Type} {ch : UK → Option W → OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) S}
    {po : S → Option K → OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) Bool}
    {st0 : S} (hch : ∀ uk w, ch uk w = pure st0)
    {uk : UK} {tk : TK} {s0 : proto.U.State}
    (hsetup : proto.setup = pure (uk, tk))
    (hinit : proto.U.init uk = pure (.waitForMsg s0))
    (hout : proto.U.output s0 = pure none) :
    Protocols.Models.PQXDHGen.UAKE.simChallenge lift (⟨S, ch, po⟩ : AKE.UAKE.Adversary proto) =
      pure (⟨none, ⟨[]⟩, []⟩, ⟨0, ⟨s0, ⟨[]⟩⟩, false, []⟩, tk) := by
  unfold Protocols.Models.PQXDHGen.UAKE.simChallenge AKE.UAKE.challengeSession
  rw [hsetup, pure_bind]
  dsimp only
  rw [hinit, pure_bind]
  dsimp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
    AKE.UAKE.recordOpt]
  simp only [hch, simulateQ_pure, StateT.run_pure, pure_bind, List.map_nil, hout, Option.join_none]

private theorem simRun_of_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    {K UK TK W : Type} [SampleableType K] {lift : ProbCompLift m}
    {proto : AKE.UAKE.Scheme m K UK TK W}
    {S : Type} {ch : UK → Option W → OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) S}
    {po : S → Option K → OracleComp (unifSpec + AKE.UAKE.oracleSpec K W) Bool}
    {st0 : S} (hch : ∀ uk w, ch uk w = pure st0)
    (hpo : ∀ st k, po st k = pure false)
    {uk : UK} {tk : TK} {s0 : proto.U.State}
    (hsetup : proto.setup = pure (uk, tk))
    (hinit : proto.U.init uk = pure (.waitForMsg s0))
    (hout : proto.U.output s0 = pure none) :
    Protocols.Models.PQXDHGen.UAKE.simRun lift (⟨S, ch, po⟩ : AKE.UAKE.Adversary proto) =
      (do
        let b ← lift.liftProbComp ($ᵗ Bool)
        pure ⟨⟨none, ⟨[]⟩, []⟩, ⟨0, ⟨s0, ⟨[]⟩⟩, false, []⟩, tk,
          ⟨0, ⟨s0, ⟨[]⟩⟩, true, []⟩, b, false⟩) := by
  unfold Protocols.Models.PQXDHGen.UAKE.simRun AKE.UAKE.challengeSession
  rw [hsetup, pure_bind]
  dsimp only
  congr 1; funext b
  rw [hinit, pure_bind]
  dsimp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
    AKE.UAKE.recordOpt]
  simp only [hch, hpo, simulateQ_pure, StateT.run_pure, pure_bind, List.map_nil, hout,
    Option.join_none, Option.isNone_none, ↓reduceIte]

private theorem sigRed_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (notion : Protocols.Models.PQXDHGen.UAKE.Notion) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    (sigRed notion A').advantage = 0 := by
  intro o A'
  rw [SignatureAlg.JointAdversary.advantage, prEvent_eq_zero_iff]
  intro b hb
  simp only [SignatureAlg.jointUnforgeableExp, mem_support_bind_iff, MonadAttach.support_pure,
    Set.mem_singleton_iff] at hb
  obtain ⟨⟨pk, sk⟩, -, ⟨⟨m, σ⟩, signed⟩, hsim, ok, -, rfl⟩ := hb
  have hmem : m ∈ signed := by
    have hmono : ∀ (q : _) (s : List codeTypes.Bytes) (p : _),
        p ∈ support ((SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk
          q).run s) → ∀ x ∈ s, x ∈ p.2 := by
      intro q s p hp x hx
      cases q with
      | inl q =>
        simp only [SignatureAlg.jointImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget,
          liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run_bind, StateT.run_pure] at hp
        erw [MonadAttach.mem_support_bind] at hp
        obtain ⟨_, -, heq⟩ := hp
        erw [MonadAttach.mem_support_pure] at heq
        rw [heq]; exact hx
      | inr q =>
        cases q with
        | inl m' =>
          simp only [SignatureAlg.jointImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, modify, modifyGet, MonadStateOf.modifyGet, stateT_run_modifyGet',
            liftM, monadLift, MonadLift.monadLift, stateT_run_lift', StateT.run_pure, pure_bind] at hp
          erw [MonadAttach.mem_support_bind] at hp
          obtain ⟨_, -, heq⟩ := hp
          erw [MonadAttach.mem_support_pure] at heq
          rw [heq]; simp [hx]
        | inr y =>
          simp only [SignatureAlg.jointImpl, QueryImpl.add_apply_inr, StateT.run_pure] at hp
          erw [MonadAttach.mem_support_pure] at hp
          rw [hp]; exact hx
    have h4_mem : ∀ (msgB : codeTypes.Bytes) (s3 s4 : List codeTypes.Bytes) (σspk : _),
        (σspk, s4) ∈ support ((simulateQ
          (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
          (liftM (OracleSpec.query (spec := Protocols.Models.PQXDHGen.UAKE.SigSpec codeTypes)
            (Sum.inr (Sum.inl msgB))))).run s3) →
        msgB ∈ s4 := by
      intro msgB s3 s4 σspk h4
      rw [simulateQ_query] at h4
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at h4
      have hq : ((SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
          (Sum.inr (Sum.inl msgB))).run s3 =
          ((Protocols.Models.PQXDHGen.UAKE.sigOf o).sign pk sk msgB >>= fun sig =>
            pure (sig, msgB :: s3)) := by
        simp only [SignatureAlg.jointImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, modify, modifyGet, MonadStateOf.modifyGet, stateT_run_modifyGet',
          liftM, monadLift, MonadLift.monadLift, stateT_run_lift', StateT.run_pure, pure_bind]
        rfl
      rw [hq] at h4
      erw [MonadAttach.mem_support_bind] at h4
      obtain ⟨_, -, heq⟩ := h4
      erw [MonadAttach.mem_support_pure] at heq
      rw [(Prod.mk.inj heq).2]; simp
    have hch_ex : ∃ st0 : A'.State, ∀ uk w, A'.challenge uk w = pure st0 := by
      cases kind with
      | oneTime => exact ⟨(), dropReplays_idleA_challenge_oneTime P prm msg hasOPK cc⟩
      | lastResort => exact ⟨((), []), dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc⟩
    obtain ⟨st0, hch⟩ := hch_ex
    unfold sigRed at hsim
    simp only [simulateQ_bind, StateT.run_bind] at hsim
    erw [MonadAttach.mem_support_bind] at hsim
    obtain ⟨⟨dummy, s1⟩, -, hsim⟩ := hsim
    erw [MonadAttach.mem_support_bind] at hsim
    obtain ⟨⟨ikA, s2⟩, -, hsim⟩ := hsim
    erw [MonadAttach.mem_support_bind] at hsim
    obtain ⟨⟨spk, s3⟩, -, hsim⟩ := hsim
    erw [MonadAttach.mem_support_bind] at hsim
    obtain ⟨⟨σspk, s4⟩, h4, hsim⟩ := hsim
    have h4mem : o.encodeEC spk.1 ∈ s4 := h4_mem _ _ _ _ h4
    have hfinish : ∀ (lr : _) (s5 : List codeTypes.Bytes),
        o.encodeEC spk.1 ∈ s5 →
        ((m, σ), signed) ∈ support ((simulateQ
          (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
          (do
            let x ← (Protocols.Models.PQXDHGen.UAKE.simChallenge
              (proto := uakeSim prm (Protocols.Models.PQXDHGen.UAKE.sigHooks o P.aead prm msg
                hasOPK kind notion ⟨ikA, pk, msg⟩ ⟨(pk, dummy.2), spk, σspk, lr⟩))
              (letI : MonadLiftT ProbComp (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
                  (OracleComp (Protocols.Models.PQXDHGen.UAKE.SigSpec codeTypes))) :=
                instMonadLiftTOfMonadLift ProbComp
                  (OracleComp (Protocols.Models.PQXDHGen.UAKE.SigSpec codeTypes)) _
              ProbCompLift.ofMonadLift (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
                (OracleComp (Protocols.Models.PQXDHGen.UAKE.SigSpec codeTypes))))
              ⟨A'.State, A'.challenge, A'.post⟩).run Protocols.Models.PQXDHGen.UAKE.RedState.init
            pure (Protocols.Models.PQXDHGen.UAKE.forgery o kind x.1.2.2
              (Protocols.Models.PQXDHGen.UAKE.sessionKybers x.1.2.1) x.1.1.challengeTr))).run s5) →
        m ∈ signed := by
      intro lr s5 h5mem htail
      rw [simChallenge_of_pure hch rfl rfl rfl] at htail
      simp only [StateT.run_pure, pure_bind, simulateQ_pure, MonadAttach.support_pure,
        Set.mem_singleton_iff] at htail
      obtain ⟨hm, rfl⟩ := Prod.mk.inj htail
      simp only [Protocols.Models.PQXDHGen.UAKE.forgery,
        Protocols.Models.PQXDHGen.UAKE.transcriptBundle] at hm
      rw [(Prod.mk.inj hm).1]
      exact h5mem
    cases kind with
    | oneTime =>
      simp only [pure_bind] at hsim
      exact hfinish none s4 h4mem hsim
    | lastResort =>
      simp only [bind_assoc, simulateQ_bind, StateT.run_bind] at hsim
      erw [MonadAttach.mem_support_bind] at hsim
      obtain ⟨⟨lr', s4a⟩, h4a, hsim⟩ := hsim
      have h4amem : o.encodeEC spk.1 ∈ s4a :=
        OracleComp.simulateQ_run_preservesInv
          (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
          (fun s => o.encodeEC spk.1 ∈ s)
          (fun q s hs p hp => hmono q s p hp _ hs) _ s4 h4mem _ h4a
      erw [MonadAttach.mem_support_bind] at hsim
      obtain ⟨⟨σlr, s5⟩, h5, hsim⟩ := hsim
      have h5mem : o.encodeEC spk.1 ∈ s5 :=
        OracleComp.simulateQ_run_preservesInv
          (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
          (fun s => o.encodeEC spk.1 ∈ s)
          (fun q s hs p hp => hmono q s p hp _ hs) _ s4a h4amem _ h5
      simp only [pure_bind] at hsim
      exact hfinish (some (lr', σlr)) s5 h5mem hsim
  simp [hmem]

private theorem odhRed₅_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genODHAdvantage codeGood (odhRed₅ A') = 0 := by
  intro o A'
  unfold genODHAdvantage Protocols.Models.PQXDHGen.UAKE.GenODHExp
  have hch_ex : ∃ st0 : A'.State, ∀ uk w, A'.challenge uk w = pure st0 := by
    cases kind with
    | oneTime => exact ⟨(), dropReplays_idleA_challenge_oneTime P prm msg hasOPK cc⟩
    | lastResort => exact ⟨((), []), dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc⟩
  obtain ⟨st0, hch⟩ := hch_ex
  have hz : ∀ bpub, ((odhRed₅ A').run bpub).IsQueryBoundP
      (· matches Sum.inr _) 0 := by
    intro bpub
    dsimp only [odhRed₅]
    repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
    rw [simChallenge_of_pure hch rfl rfl rfl]
    simp
  have heq : ∀ b : EC codeTypes,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b true))
        ((odhRed₅ A').run b.1)).run ⟨[], none, false⟩ =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b false))
        ((odhRed₅ A').run b.1)).run ⟨[], none, false⟩ := fun b =>
    simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
      (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b true)
      (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b false)
      ((odhRed₅ A').run b.1) (hz b.1) ⟨[], none, false⟩
  simp only [heq, sub_self, abs_zero]

private theorem odhRed₆_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genODHAdvantage codeGood (odhRed₆ A') = 0 := by
  intro o A'
  unfold genODHAdvantage Protocols.Models.PQXDHGen.UAKE.GenODHExp
  have hch_ex : ∃ st0 : A'.State, ∀ uk w, A'.challenge uk w = pure st0 := by
    cases kind with
    | oneTime => exact ⟨(), dropReplays_idleA_challenge_oneTime P prm msg hasOPK cc⟩
    | lastResort => exact ⟨((), []), dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc⟩
  obtain ⟨st0, hch⟩ := hch_ex
  have hpo : ∀ st k, A'.post st k = pure false :=
    dropReplays_idleA_post P prm msg hasOPK kind cc
  have hz : ∀ bpub, ((odhRed₆ A').run bpub).IsQueryBoundP
      (· matches Sum.inr _) 0 := by
    intro bpub
    dsimp only [odhRed₆]
    repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
    rw [simRun_of_pure hch hpo rfl rfl rfl]
    simp only [ProbCompLift.ofMonadLift, MonadHom.ofLift, StateT.run_bind, StateT.run_pure,
      pure_bind, bind_assoc]
    letI : MonadLiftT ProbComp (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
        (OracleComp (Protocols.Models.PQXDHGen.UAKE.GODHSpec codeTypes))) :=
      instMonadLiftTOfMonadLift ProbComp
        (OracleComp (Protocols.Models.PQXDHGen.UAKE.GODHSpec codeTypes)) _
    have hl : ∀ (p : ProbComp Bool) (s : Protocols.Models.PQXDHGen.UAKE.RedState codeTypes),
        ((liftM p : StateT _ (OracleComp (Protocols.Models.PQXDHGen.UAKE.GODHSpec codeTypes)) Bool).run s) =
          (do let x ← (liftM p : OracleComp (Protocols.Models.PQXDHGen.UAKE.GODHSpec codeTypes) Bool); pure (x, s)) :=
      fun _ _ => rfl
    rw [hl]; simp only [bind_assoc, pure_bind]
    repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
    simp
  have heq : ∀ b : EC codeTypes,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b true))
        ((odhRed₆ A').run b.1)).run ⟨[], none, false⟩ =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b false))
        ((odhRed₆ A').run b.1)).run ⟨[], none, false⟩ := fun b =>
    simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
      (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b true)
      (Protocols.Models.PQXDHGen.UAKE.godhImpl o codeGood b false)
      ((odhRed₆ A').run b.1) (hz b.1) ⟨[], none, false⟩
  simp only [heq, sub_self, abs_zero]

private theorem ccaRed₅_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genCCAAdvantage keyToSlice
      (ccaRed₅ A' AKE.UAKE.Budget.zero) = 0 := by
  intro o A'
  unfold genCCAAdvantage Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp
  have hz : ∀ pkS,
      ((ccaRed₅ A' AKE.UAKE.Budget.zero).run pkS).IsQueryBoundP
        (· matches Sum.inr _) 0 := by
    intro pkS
    cases kind with
    | oneTime =>
      simp [ccaRed₅, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
    | lastResort =>
      have hch : ∀ uk w, A'.challenge uk w = pure ((), []) :=
        dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc
      dsimp only [ccaRed₅]
      simp only [mult, Nat.one_ne_zero, ↓reduceIte]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      rw [simChallenge_of_pure hch rfl rfl rfl]
      simp
  have heq : ∀ p : PQ codeTypes,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice p.1 p.2 true))
        ((ccaRed₅ A' AKE.UAKE.Budget.zero).run p.1)).run'
          ⟨none, false⟩ =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice p.1 p.2 false))
        ((ccaRed₅ A' AKE.UAKE.Budget.zero).run p.1)).run'
          ⟨none, false⟩ := fun ⟨pk, sk⟩ => by
    simp only [StateT.run'_eq,
      simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
        (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice pk sk true)
        (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice pk sk false)
        ((ccaRed₅ A' AKE.UAKE.Budget.zero).run pk)
        (hz pk) ⟨none, false⟩]
  simp only [heq, sub_self, abs_zero]

private theorem ccaRed₆_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genCCAAdvantage keyToSlice
      (ccaRed₆ A' AKE.UAKE.Budget.zero) = 0 := by
  intro o A'
  unfold genCCAAdvantage Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp
  have hz : ∀ pkS,
      ((ccaRed₆ A' AKE.UAKE.Budget.zero).run pkS).IsQueryBoundP
        (· matches Sum.inr _) 0 := by
    intro pkS
    cases kind with
    | oneTime =>
      simp [ccaRed₆, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
    | lastResort =>
      have hch : ∀ uk w, A'.challenge uk w = pure ((), []) :=
        dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc
      have hpo : ∀ st k, A'.post st k = pure false :=
        dropReplays_idleA_post P prm msg hasOPK .lastResort cc
      dsimp only [ccaRed₆]
      simp only [mult, Nat.one_ne_zero, ↓reduceIte]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      rw [simRun_of_pure hch hpo rfl rfl rfl]
      simp only [ProbCompLift.ofMonadLift, MonadHom.ofLift, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_assoc]
      letI : MonadLiftT ProbComp (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GCCASpec codeTypes))) :=
        instMonadLiftTOfMonadLift ProbComp
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GCCASpec codeTypes)) _
      have hl : ∀ (p : ProbComp Bool) (s : Protocols.Models.PQXDHGen.UAKE.RedState codeTypes),
          ((liftM p : StateT _ (OracleComp (Protocols.Models.PQXDHGen.UAKE.GCCASpec codeTypes)) Bool).run s) =
            (do let x ← (liftM p : OracleComp (Protocols.Models.PQXDHGen.UAKE.GCCASpec codeTypes) Bool); pure (x, s)) :=
        fun _ _ => rfl
      rw [hl]; simp only [bind_assoc, pure_bind]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      simp [Protocols.Models.PQXDHGen.UAKE.RedState.initFor,
        Protocols.Models.PQXDHGen.UAKE.RedState.init]
  have heq : ∀ p : PQ codeTypes,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice p.1 p.2 true))
        ((ccaRed₆ A' AKE.UAKE.Budget.zero).run p.1)).run'
          ⟨none, false⟩ =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice p.1 p.2 false))
        ((ccaRed₆ A' AKE.UAKE.Budget.zero).run p.1)).run'
          ⟨none, false⟩ := fun ⟨pk, sk⟩ => by
    simp only [StateT.run'_eq,
      simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
        (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice pk sk true)
        (Protocols.Models.PQXDHGen.UAKE.gccaImpl o keyToSlice pk sk false)
        ((ccaRed₆ A' AKE.UAKE.Budget.zero).run pk)
        (hz pk) ⟨none, false⟩]
  simp only [heq, sub_self, abs_zero]

private theorem prfRed₅_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genPRFAdvantage codeGood keyToSlice
      (prfRed₅ A' AKE.UAKE.Budget.zero) = 0 := by
  intro o A'
  unfold genPRFAdvantage Protocols.Models.PQXDHGen.UAKE.GenPRFExp
  have hz : (prfRed₅ A' AKE.UAKE.Budget.zero).run.IsQueryBoundP
      (· matches Sum.inr _) 0 := by
    cases kind with
    | oneTime =>
      simp [prfRed₅, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
    | lastResort =>
      have hch : ∀ uk w, A'.challenge uk w = pure ((), []) :=
        dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc
      dsimp only [prfRed₅]
      simp only [mult, Nat.one_ne_zero, ↓reduceIte]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      rw [simChallenge_of_pure hch rfl rfl rfl]
      simp
  have heq : ∀ k : Key,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true))
        (prfRed₅ A' AKE.UAKE.Budget.zero).run).run' [] =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false))
        (prfRed₅ A' AKE.UAKE.Budget.zero).run).run' [] := fun k => by
    simp only [StateT.run'_eq,
      simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
        (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true)
        (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false)
        (prfRed₅ A' AKE.UAKE.Budget.zero).run hz []]
  simp only [heq, sub_self, abs_zero]

private theorem prfRed₆_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genPRFAdvantage codeGood keyToSlice
      (prfRed₆ A' AKE.UAKE.Budget.zero) = 0 := by
  intro o A'
  unfold genPRFAdvantage Protocols.Models.PQXDHGen.UAKE.GenPRFExp
  have hz : (prfRed₆ A' AKE.UAKE.Budget.zero).run.IsQueryBoundP
      (· matches Sum.inr _) 0 := by
    cases kind with
    | oneTime =>
      simp [prfRed₆, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
    | lastResort =>
      have hch : ∀ uk w, A'.challenge uk w = pure ((), []) :=
        dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc
      have hpo : ∀ st k, A'.post st k = pure false :=
        dropReplays_idleA_post P prm msg hasOPK .lastResort cc
      dsimp only [prfRed₆]
      simp only [mult, Nat.one_ne_zero, ↓reduceIte]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      rw [simRun_of_pure hch hpo rfl rfl rfl]
      simp only [ProbCompLift.ofMonadLift, MonadHom.ofLift, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_assoc]
      letI : MonadLiftT ProbComp (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes))) :=
        instMonadLiftTOfMonadLift ProbComp
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes)) _
      have hl : ∀ (p : ProbComp Bool) (s : Protocols.Models.PQXDHGen.UAKE.RedState codeTypes),
          ((liftM p : StateT _ (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes)) Bool).run s) =
            (do let x ← (liftM p : OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes) Bool); pure (x, s)) :=
        fun _ _ => rfl
      rw [hl]; simp only [bind_assoc, pure_bind]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      simp [Protocols.Models.PQXDHGen.UAKE.RedState.initFor,
        Protocols.Models.PQXDHGen.UAKE.RedState.init]
  have heq : ∀ k : Key,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true))
        (prfRed₆ A' AKE.UAKE.Budget.zero).run).run' [] =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false))
        (prfRed₆ A' AKE.UAKE.Budget.zero).run).run' [] := fun k => by
    simp only [StateT.run'_eq,
      simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
        (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true)
        (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false)
        (prfRed₆ A' AKE.UAKE.Budget.zero).run hz []]
  simp only [heq, sub_self, abs_zero]

private theorem prfHitRed_idle_zero {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [DecidableEq C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let o := codeOps P.withCodeKeygen
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o P.aead prm msg hasOPK kind) :=
      dropReplays kind (idleA : AKE.UAKE.Adversary (uakeCode P prm msg hasOPK kind cc))
    genPRFAdvantage codeGood keyToSlice
      (prfHitRed codeFreshIn A' AKE.UAKE.Budget.zero) = 0 := by
  intro o A'
  unfold genPRFAdvantage Protocols.Models.PQXDHGen.UAKE.GenPRFExp
  have hz : (prfHitRed codeFreshIn A'
      AKE.UAKE.Budget.zero).run.IsQueryBoundP (· matches Sum.inr _) 0 := by
    cases kind with
    | oneTime =>
      simp [prfHitRed, mult, AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]
    | lastResort =>
      have hch : ∀ uk w, A'.challenge uk w = pure ((), []) :=
        dropReplays_idleA_challenge_lastResort P prm msg hasOPK cc
      have hpo : ∀ st k, A'.post st k = pure false :=
        dropReplays_idleA_post P prm msg hasOPK .lastResort cc
      dsimp only [prfHitRed]
      simp only [mult, Nat.one_ne_zero, ↓reduceIte]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      rw [simRun_of_pure hch hpo rfl rfl rfl]
      simp only [ProbCompLift.ofMonadLift, MonadHom.ofLift, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_assoc]
      letI : MonadLiftT ProbComp (StateT (Protocols.Models.PQXDHGen.UAKE.RedState codeTypes)
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes))) :=
        instMonadLiftTOfMonadLift ProbComp
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes)) _
      have hl : ∀ (p : ProbComp Bool) (s : Protocols.Models.PQXDHGen.UAKE.RedState codeTypes),
          ((liftM p : StateT _ (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes)) Bool).run s) =
            (do let x ← (liftM p : OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec codeTypes) Bool); pure (x, s)) :=
        fun _ _ => rfl
      rw [hl]; simp only [bind_assoc, pure_bind]
      repeat (refine isQueryBoundP_bind_zero (fun _ => by simp) (isQueryBoundP_liftM_zero (fun _ => by simp) _) (fun _ => ?_))
      simp [Protocols.Models.PQXDHGen.UAKE.RedState.initFor,
        Protocols.Models.PQXDHGen.UAKE.RedState.init]
  have heq : ∀ k : Key,
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true))
        (prfHitRed codeFreshIn A' AKE.UAKE.Budget.zero).run).run' [] =
      (simulateQ (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false))
        (prfHitRed codeFreshIn A' AKE.UAKE.Budget.zero).run).run' [] :=
    fun k => by
      simp only [StateT.run'_eq,
        simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
          (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k true)
          (Protocols.Models.PQXDHGen.UAKE.gprfImpl o codeGood keyToSlice k false)
          (prfHitRed codeFreshIn A' AKE.UAKE.Budget.zero).run hz []]
  simp only [heq, sub_self, abs_zero]

/-- Non-triviality of the extracted Diffie-Hellman bound for one-time Kyber prekeys at `toyP`,
`idleA`, and `Budget.zero`. -/
theorem extracted_rhs_lt_half_dh_oneTime (d : libsignal_core.address.DeviceId) (hasOPK : Bool) :
    let o := codeOps toyP.withCodeKeygen
    let prm := toyPrm d
    let cc := toyCC d
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o toyP.aead prm () hasOPK .oneTime) :=
      dropReplays .oneTime (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK .oneTime cc))
    (sigRed .dh A').advantage.toReal + (AKE.UAKE.Budget.zero.ch.steps : ℝ) / 2 ^ 250
    + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
    + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      < 1 / 2 := by
  intro o prm cc A'
  have hs := sigRed_idle_zero toyP prm () hasOPK .oneTime cc .dh
  have ho5 := odhRed₅_idle_zero toyP prm () hasOPK .oneTime cc
  have ho6 := odhRed₆_idle_zero toyP prm () hasOPK .oneTime cc
  have ha5 : AEAD.INT_CTXT_D_Advantage
      (aeRed₅ .dh A') = 0 := nullCodeAE_int_ctxt_zero _
  have ha6 : AEAD.INT_CTXT_D_Advantage
      (aeRed₆ .dh A') = 0 := nullCodeAE_int_ctxt_zero _
  rw [hs, ho5, ho6, ha5, ha6]
  norm_num [AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]

/-- Non-triviality of the extracted Diffie-Hellman bound for last-resort Kyber prekeys at `toyP`,
`idleA`, and `Budget.zero`. -/
theorem extracted_rhs_lt_half_dh_lastResort (d : libsignal_core.address.DeviceId) (hasOPK : Bool) :
    let o := codeOps toyP.withCodeKeygen
    let prm := toyPrm d
    let cc := toyCC d
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o toyP.aead prm () hasOPK .lastResort) :=
      dropReplays .lastResort
        (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK .lastResort cc))
    (sigRed .dh A').advantage.toReal + (AKE.UAKE.Budget.zero.ch.steps : ℝ) / 2 ^ 250
    + genODHAdvantage codeGood (odhRed₅ A') + genODHAdvantage codeGood (odhRed₆ A')
    + AEAD.INT_CTXT_D_Advantage (aeRed₅ .dh A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .dh A')
      < 1 / 2 := by
  intro o prm cc A'
  have hs := sigRed_idle_zero toyP prm () hasOPK .lastResort cc .dh
  have ho5 := odhRed₅_idle_zero toyP prm () hasOPK .lastResort cc
  have ho6 := odhRed₆_idle_zero toyP prm () hasOPK .lastResort cc
  have ha5 : AEAD.INT_CTXT_D_Advantage
      (aeRed₅ .dh A') = 0 := nullCodeAE_int_ctxt_zero _
  have ha6 : AEAD.INT_CTXT_D_Advantage
      (aeRed₆ .dh A') = 0 := nullCodeAE_int_ctxt_zero _
  rw [hs, ho5, ho6, ha5, ha6]
  norm_num [AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero]

/-- Non-triviality of the extracted KEM-based bound for one-time Kyber prekeys at `toyP`,
`idleA`, and `Budget.zero`. -/
theorem extracted_rhs_lt_half_kem_oneTime (d : libsignal_core.address.DeviceId) (hasOPK : Bool)
    (εpk : ℝ) (δ : ℝ≥0) :
    let o := codeOps toyP.withCodeKeygen
    let prm := toyPrm d
    let cc := toyCC d
    let β := AKE.UAKE.Budget.zero
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o toyP.aead prm () hasOPK .oneTime) :=
      dropReplays .oneTime (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK .oneTime cc))
    (sigRed .pq A').advantage.toReal + collTerm .oneTime β εpk
    + (mult .oneTime β : ℝ) *
        ((δ : ℝ)
        + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
        + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
    + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      < 1 / 2 := by
  intro o prm cc β A'
  have hs := sigRed_idle_zero toyP prm () hasOPK .oneTime cc .pq
  have hc5 := ccaRed₅_idle_zero toyP prm () hasOPK .oneTime cc
  have hc6 := ccaRed₆_idle_zero toyP prm () hasOPK .oneTime cc
  have hp5 := prfRed₅_idle_zero toyP prm () hasOPK .oneTime cc
  have hp6 := prfRed₆_idle_zero toyP prm () hasOPK .oneTime cc
  have hph := prfHitRed_idle_zero toyP prm () hasOPK .oneTime cc
  have ha5 : AEAD.INT_CTXT_D_Advantage
      (aeRed₅ .pq A') = 0 := nullCodeAE_int_ctxt_zero _
  have ha6 : AEAD.INT_CTXT_D_Advantage
      (aeRed₆ .pq A') = 0 := nullCodeAE_int_ctxt_zero _
  rw [hs, hc5, hc6, hp5, hp6, hph, ha5, ha6]
  simp only [β, ENNReal.toReal_zero, collTerm, mult, AKE.UAKE.Budget.zero,
    AKE.UAKE.PhaseBudget.zero, Nat.cast_zero, add_zero, zero_add, zero_div, zero_mul]
  norm_num

/-- Non-triviality of the extracted KEM-based bound for last-resort Kyber prekeys at `toyP`,
`idleA`, `Budget.zero`, and `δ ≤ 1 / 8`. -/
theorem extracted_rhs_lt_half_kem_lastResort (d : libsignal_core.address.DeviceId) (hasOPK : Bool)
    (εpk : ℝ) (δ : ℝ≥0) (hδ8 : (δ : ℝ) ≤ 1 / 8) :
    let o := codeOps toyP.withCodeKeygen
    let prm := toyPrm d
    let cc := toyCC d
    let β := AKE.UAKE.Budget.zero
    let A' : AKE.UAKE.Adversary
        (Protocols.Models.PQXDHGen.UAKE.uakeInitiator o toyP.aead prm () hasOPK .lastResort) :=
      dropReplays .lastResort
        (idleA : AKE.UAKE.Adversary (uakeCode toyP prm () hasOPK .lastResort cc))
    (sigRed .pq A').advantage.toReal + collTerm .lastResort β εpk
    + (mult .lastResort β : ℝ) *
        ((δ : ℝ)
        + genCCAAdvantage keyToSlice (ccaRed₅ A' β) + genCCAAdvantage keyToSlice (ccaRed₆ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfRed₅ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfRed₆ A' β)
        + genPRFAdvantage codeGood keyToSlice (prfHitRed codeFreshIn A' β)
        + (β.ch.steps + β.po.steps : ℝ) / 2 ^ 768)
    + AEAD.INT_CTXT_D_Advantage (aeRed₅ .pq A') + AEAD.INT_CTXT_D_Advantage (aeRed₆ .pq A')
      < 1 / 2 := by
  intro o prm cc β A'
  have hs := sigRed_idle_zero toyP prm () hasOPK .lastResort cc .pq
  have hc5 := ccaRed₅_idle_zero toyP prm () hasOPK .lastResort cc
  have hc6 := ccaRed₆_idle_zero toyP prm () hasOPK .lastResort cc
  have hp5 := prfRed₅_idle_zero toyP prm () hasOPK .lastResort cc
  have hp6 := prfRed₆_idle_zero toyP prm () hasOPK .lastResort cc
  have hph := prfHitRed_idle_zero toyP prm () hasOPK .lastResort cc
  have ha5 : AEAD.INT_CTXT_D_Advantage
      (aeRed₅ .pq A') = 0 := nullCodeAE_int_ctxt_zero _
  have ha6 : AEAD.INT_CTXT_D_Advantage
      (aeRed₆ .pq A') = 0 := nullCodeAE_int_ctxt_zero _
  rw [hs, hc5, hc6, hp5, hp6, hph, ha5, ha6]
  simp only [β, ENNReal.toReal_zero, collTerm, mult, Nat.cast_one,
    AKE.UAKE.Budget.zero, AKE.UAKE.PhaseBudget.zero, Nat.cast_zero, add_zero, zero_add, zero_div,
    one_mul]
  linarith

/-! ## Group 6: Generator game `genFresh_zero_buffer` -/

private theorem buf_generate_append (hX : X25519SecretContract) (xs rest : List U8)
    (hxs : xs.length = 32) :
    ∃ kp : ECKeyPair,
      curve.KeyPair.generate bufRng bufCryptoRng (xs ++ rest) = .ok (kp, rest) ∧
      curve.KeyPair.generate bufRng bufCryptoRng xs = .ok (kp, []) := by
  have h1 : curve.KeyPair.generate bufRng bufCryptoRng (xs ++ rest) =
      libsignal_core.curve.KeyPair.readClampDerive bufCryptoRng (xs ++ rest) :=
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive bufRng bufCryptoRng (xs ++ rest)
  have h2 : curve.KeyPair.generate bufRng bufCryptoRng xs =
      libsignal_core.curve.KeyPair.readClampDerive bufCryptoRng xs :=
    libsignal_core.curve.KeyPair.generate_eq_readClampDerive bufRng bufCryptoRng xs
  have hfill1 := bufFillBytes_append_32 xs rest hxs
  have hfill2 := bufFillBytes_append_32 xs [] hxs
  rw [List.append_nil] at hfill2
  obtain ⟨c, hc, -⟩ := clampIntegerContract.idem
    (Array.from_slice (Array.repeat 32#usize 0#u8)
      (Slice.from xs (by rw [hxs]; exact nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))))
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, a, hpk, ha⟩ := hX.derive_total sec
  refine ⟨⟨⟨.DjbPublicKey a⟩, ⟨.DjbPrivateKey c⟩⟩, ?_, ?_⟩
  · rw [h1]
    simp only [libsignal_core.curve.KeyPair.readClampDerive, bufCryptoRng, bufRngCore, hfill1,
      Aeneas.Std.bind_ok, uncurry_apply_pair, hc, hsec, hpk, ha, hbytes]
  · rw [h2]
    simp only [libsignal_core.curve.KeyPair.readClampDerive, bufCryptoRng, bufRngCore, hfill2,
      Aeneas.Std.bind_ok, uncurry_apply_pair, hc, hsec, hpk, ha, hbytes]

private theorem list_set_prefix_zeros (xs : List U8) (b : U8) (k : ℕ)
    (hxs : xs.length = k) (hk : k < 32) :
    (xs ++ List.replicate (32 - k) 0#u8).set k b =
      (xs ++ [b]) ++ List.replicate (32 - (k + 1)) 0#u8 := by
  obtain ⟨m, hm⟩ : ∃ m, 32 - k = m + 1 := ⟨31 - k, by omega⟩
  rw [hm, List.replicate_succ, List.set_append_right _ _ (by omega), hxs, Nat.sub_self,
    List.set_cons_zero, List.append_assoc, List.singleton_append,
    show 32 - (k + 1) = m by omega]

private theorem drawLowBytesList_succ_right (k : ℕ) (r : List U8) :
    drawLowBytesList (k + 1) r =
      drawLowBytesList k r ++ [UScalar.cast .U8 (bufNextU32 (r.drop (4 * k))).1] := by
  induction k generalizing r with
  | zero => simp [drawLowBytesList]
  | succ k ih =>
    rcases hbn : bufNextU32 r with ⟨x, r₁⟩
    have hr1 : r₁ = r.drop 4 := by
      have := congrArg Prod.snd hbn
      exact this.symm
    subst hr1
    rw [drawLowBytesList, hbn]
    dsimp only
    rw [ih (r.drop 4), ← List.cons_append, List.drop_drop]
    have h4 : 4 + 4 * k = 4 * (k + 1) := by omega
    rw [h4]
    conv_rhs => rw [drawLowBytesList, hbn]

private theorem buf_encapsulate_loop (r : List U8) :
    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop bufCryptoRng
      { start := 0#usize, «end» := 32#usize } r (Array.repeat 32#usize 0#u8) =
    .ok (r.drop 128, Array.from (drawLowBytesList 32 r) (by simpa using drawLowBytesList_length 32 r)) := by
  have h := encapsulate_loop_inv bufCryptoRng 32#usize (by simp)
    (fun k r' a => r' = r.drop (4 * k) ∧
      a.val = drawLowBytesList k r ++ List.replicate (32 - k) 0#u8)
    (by
      rintro i r' a hi ⟨hr', ha⟩
      subst hr'
      simp only [bufCryptoRng, bufRngCore, WP.spec_ok, WP.uncurry'_pair]
      have hi' : i.val < 32 := by simpa using hi
      refine ⟨?_, ?_⟩
      · change (r.drop (4 * i.val)).drop 4 = r.drop (4 * (i.val + 1))
        rw [List.drop_drop, show 4 * i.val + 4 = 4 * (i.val + 1) by omega]
      · rw [Array.set_val_eq, ha, list_set_prefix_zeros _ _ _ (drawLowBytesList_length _ _) hi',
          drawLowBytesList_succ_right]
        rfl)
    0#usize r (Array.repeat 32#usize 0#u8) (by simp) (by simp [drawLowBytesList])
  obtain ⟨⟨r', rnd⟩, heq, hr', hrnd⟩ := exists_ok_of_spec h
  rw [heq]
  congr 1
  ext1
  · simpa using hr'
  · apply Aeneas.Std.Array.ext
    simpa [Array.from_val] using hrnd

private theorem buf_encapsulate_append (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (pk : PQPub) (ys rest : List U8) (hys : ys.length = 128) :
    (pk.key_data.data.length ≠ 1568 →
      codeEncaps bufCryptoRng pk (ys ++ rest) = ((codeEncaps bufCryptoRng pk ys).1, ys ++ rest)) ∧
    (pk.key_data.data.length = 1568 →
      codeEncaps bufCryptoRng pk (ys ++ rest) = ((codeEncaps bufCryptoRng pk ys).1, rest)) := by
  constructor
  · intro hne
    have hbad1 := kyberEncapsBadLength_of_libcrux hPkFrom bufCryptoRng pk.key_data (ys ++ rest) hne
    have hbad2 := kyberEncapsBadLength_of_libcrux hPkFrom bufCryptoRng pk.key_data ys hne
    have herr : ∃ e : error.SignalProtocolError,
        kem.KeyPublic.encapsulate bufCryptoRng pk (ys ++ rest) = .ok (.Err e, ys ++ rest) ∧
        kem.KeyPublic.encapsulate bufCryptoRng pk ys = .ok (.Err e, ys) := by
      have hbad_res : ∀ s : List U8,
          kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
            bufCryptoRng pk.key_data s = .ok (.Err (), s) →
          kem.KeyPublic.encapsulate bufCryptoRng pk s =
            .ok (.Err (.BadKEMKeyLength pk.key_type pk.key_data.data.len), s) := by
        intro s hs
        unfold kem.KeyPublic.encapsulate
        rw [hs, Aeneas.Std.bind_ok]
        simp [core.result.Result.map_err,
          kem.KeyPublic.encapsulate.closure.Insts.CoreOpsFunctionFnOnceTupleBadKEMKeyLengthSignalProtocolError.call_once,
          kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Aeneas.Std.bind_ok, pure_tc_eq]
      exact ⟨_, hbad_res (ys ++ rest) hbad1, hbad_res ys hbad2⟩
    obtain ⟨e, he1, he2⟩ := herr
    have hc1 : codeEncaps bufCryptoRng pk (ys ++ rest) = (.error e, ys ++ rest) := by
      unfold codeEncaps
      rw [Copy.returnedOr_of_eq_ok (by rw [he1]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
    have hc2 : codeEncaps bufCryptoRng pk ys = (.error e, ys) := by
      unfold codeEncaps
      rw [Copy.returnedOr_of_eq_ok (by rw [he2]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
    rw [hc1, hc2]
  · intro hlen
    obtain ⟨pkv, hpkv⟩ := (hPkFrom pk.key_data.data).1 hlen
    have hloop1 := buf_encapsulate_loop (ys ++ rest)
    have hloop2 := buf_encapsulate_loop ys
    have hdl : drawLowBytesList 32 (ys ++ rest) = drawLowBytesList 32 ys :=
      drawLowBytesList_append 32 ys rest (by omega)
    have hdrop1 : (ys ++ rest).drop 128 = rest := by
      simp [List.drop_append, hys]
    have hdrop2 : ys.drop 128 = [] := List.drop_eq_nil_of_le (by omega)
    let rnd : Array U8 32#usize :=
      Array.from (drawLowBytesList 32 ys) (by simpa using drawLowBytesList_length 32 ys)
    have hrnd : Array.from (drawLowBytesList 32 (ys ++ rest))
        (by simpa using drawLowBytesList_length 32 (ys ++ rest)) = rnd := by
      apply Aeneas.Std.Array.ext
      simp only [rnd, Array.from_val, hdl]
    rw [hdrop1, hrnd] at hloop1
    rw [hdrop2] at hloop2
    obtain ⟨ct, ss, henc⟩ := hEncL pkv rnd
    obtain ⟨sCt, hsCt, hsCtLen⟩ := hCtRef ct
    have hctlt : sCt.length < Usize.max := by
      rw [hsCtLen]
      exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
        (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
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
    have hbody : ∀ r₀ r' : List U8,
        kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate_loop bufCryptoRng
          { start := 0#usize, «end» := 32#usize } r₀ (Array.repeat 32#usize 0#u8) = .ok (r', rnd) →
        kem.KeyPublic.encapsulate bufCryptoRng pk r₀ =
          .ok (.Ok (ss.to_slice, ctSer), r') := by
      intro r₀ r' hloop
      unfold kem.KeyPublic.encapsulate
      unfold kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
      have hlen32 : Slice.len (Array.to_slice (Array.repeat 32#usize 0#u8)) = 32#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len]
      simp [kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref, hpkv,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, lift, hlen32,
        hloop, henc, Array.Insts.CoreConvertAsRefSlice.as_ref, htoVec,
        alloc.vec.FromBoxSliceVec.from, hsCt, hctSer, Aeneas.Std.bind_ok, pure_tc_eq]
      rfl
    have he1 := hbody (ys ++ rest) rest hloop1
    have he2 := hbody ys [] hloop2
    have hc1 : codeEncaps bufCryptoRng pk (ys ++ rest) = (.ok (ss.to_slice, ctSer), rest) := by
      unfold codeEncaps
      rw [Copy.returnedOr_of_eq_ok (by rw [he1]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
    have hc2 : codeEncaps bufCryptoRng pk ys = (.ok (ss.to_slice, ctSer), []) := by
      unfold codeEncaps
      rw [Copy.returnedOr_of_eq_ok (by rw [he2]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
    rw [hc1, hc2]

private theorem genFresh_buffer_evalDist_eq {Msg C : Type}
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) (n : ℕ) (hn160 : 160 ≤ n) {α : Type}
    (oa : OracleComp GenFreshSpec α) (q : ℕ)
    (hq : oa.IsQueryBoundP (· matches Sum.inr _) q) :
    ∀ m : ℕ, 160 * q ≤ m →
      let _ : MeasurableSpace α := ⊤
      evalDist (do
          let R ← bufCoins m
          (simulateQ (AEAD.withUnif (genFreshImpl (bufParams n ae pqDist) true)) oa).run' R) =
        evalDist (do
          let R ← bufCoins n
          (simulateQ (AEAD.withUnif (genFreshImpl (bufParams n ae pqDist) false)) oa).run' R) := by
  let P := bufParams n ae pqDist
  induction oa using OracleComp.inductionOn generalizing q with
  | pure a =>
    intro m _
    let _ : MeasurableSpace α := ⊤
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
      OracleComp.evalDist_bind_const]
  | query_bind query_in cont ih =>
    intro m hm
    let _ : MeasurableSpace α := ⊤
    cases query_in with
    | inl u =>
      simp only [isQueryBoundP_query_bind_iff] at hq
      have hcomm : ∀ (real : Bool) (k : ℕ),
          evalDist (do
            let R ← bufCoins k
            (simulateQ (AEAD.withUnif (genFreshImpl P real))
              (liftM (OracleSpec.query (Sum.inl u)) >>= cont)).run' R) =
          evalDist (do
            let x ← (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
            let R ← bufCoins k
            (simulateQ (AEAD.withUnif (genFreshImpl P real)) (cont x)).run' R) := by
        intro real k
        have hstep : ∀ R : List U8,
            (simulateQ (AEAD.withUnif (genFreshImpl P real))
              (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inl u)) >>= cont)).run' R =
            (do
              let x ← (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
              (simulateQ (AEAD.withUnif (genFreshImpl P real)) (cont x)).run' R) := by
          intro R
          rw [simulateQ_bind, simulateQ_query]
          simp only [StateT.run'_eq, StateT.run_bind, AEAD.withUnif, QueryImpl.add_apply_inl,
            QueryImpl.liftTarget, HasQuery.toQueryImpl]
          simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run_pure,
            bind_assoc, pure_bind, map_bind]
        simp only [hstep]
        exact OracleComp.evalDist_bind_bind_swap_of_uniform (bufCoins k)
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
          (fun R x => (simulateQ (AEAD.withUnif (genFreshImpl P real)) (cont x)).run' R)
      rw [hcomm true m, hcomm false n]
      exact evalDist_bind_congr _ _ _ fun x => ih x q (hq.2 x) m hm
    | inr req =>
      rcases req with ⟨pk, wantEncaps⟩
      simp only [isQueryBoundP_query_bind_iff] at hq
      have hqpos : 0 < q := by
        rcases hq.1 with h | h
        · simp at h
        · exact h
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have hq2 : ∀ x, (cont x).IsQueryBoundP (· matches Sum.inr _) q' := fun x => by
        simpa using hq.2 x
      have hm160 : 160 ≤ m := by omega
      have hsplitM : m = 32 + (128 + (m - 160)) := by omega
      have hsplitN : n = 32 + (128 + (n - 160)) := by omega
      have hstepReal : evalDist (do
          let R ← bufCoins m
          (simulateQ (AEAD.withUnif (genFreshImpl P true))
            (liftM (OracleSpec.query (Sum.inr (pk, wantEncaps))) >>= cont)).run' R) =
        evalDist (do
          let xs ← bufCoins 32
          let ys ← bufCoins 128
          let g := (codeGenerate bufRng bufCryptoRng xs).1
          let e? : Option EncAns :=
            if wantEncaps g then
              match g with
              | .ok _ => some (codeEncaps bufCryptoRng pk ys).1
              | .error e => some (.error e)
            else none
          let R ← bufCoins n
          (simulateQ (AEAD.withUnif (genFreshImpl P false)) (cont (g, e?))).run' R) := by
        rw [hsplitM, bufCoins_add 32 (128 + (m - 160)), bufCoins_add 128 (m - 160)]
        simp only [bind_assoc, pure_bind]
        apply evalDist_bind_congr_of_support _ _ _ fun xs hxs => ?_
        have hxslen : xs.length = 32 := bufCoins_length hxs
        obtain ⟨kp, -, hgen2⟩ := buf_generate_append hX xs [] hxslen
        have hcg2 : codeGenerate bufRng bufCryptoRng xs = (.ok (ecRep kp), []) := by
          unfold codeGenerate
          rw [Copy.returnedOr_of_eq_ok (by rw [hgen2]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
        by_cases hwe : wantEncaps (.ok (ecRep kp))
        · by_cases hlen : pk.key_data.data.length = 1568
          · apply evalDist_bind_congr_of_support _ _ _ fun ys hys => ?_
            have hyslen : ys.length = 128 := bufCoins_length hys
            have hcg1 : ∀ zs : List U8,
                codeGenerate bufRng bufCryptoRng (xs ++ (ys ++ zs)) =
                  (.ok (ecRep kp), ys ++ zs) := by
              intro zs
              obtain ⟨kp', h1, h2⟩ := buf_generate_append hX xs (ys ++ zs) hxslen
              rw [hgen2] at h2
              simp only [Result.ok.injEq, Prod.mk.injEq] at h2
              obtain ⟨rfl, -⟩ := h2
              unfold codeGenerate
              rw [Copy.returnedOr_of_eq_ok (by rw [h1]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
            have hce1 : ∀ zs : List U8,
                codeEncaps bufCryptoRng pk (ys ++ zs) =
                  ((codeEncaps bufCryptoRng pk ys).1, zs) :=
              fun zs => (buf_encapsulate_append hPkFrom hEncL hCtRef pk ys zs hyslen).2 hlen
            have hrun : ∀ zs : List U8,
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run'
                    (xs ++ (ys ++ zs)) =
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (cont (.ok (ecRep kp), some (codeEncaps bufCryptoRng pk ys).1))).run' zs := by
              intro zs
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
              have hq : ((AEAD.withUnif (genFreshImpl P true)) (Sum.inr (pk, wantEncaps))).run
                  (xs ++ (ys ++ zs)) =
                  pure ((.ok (ecRep kp), some (codeEncaps bufCryptoRng pk ys).1), zs) := by
                simp only [AEAD.withUnif, QueryImpl.add_apply_inr, genFreshImpl, ↓reduceIte, P,
                  bufParams, get, MonadStateOf.get, getThe, set, MonadStateOf.set,
                  StateT.run_bind, stateT_run_get', stateT_run_set', StateT.run_pure,
                  pure_bind, hcg1 zs, hwe, hce1 zs]
              simp only [StateT.run'_eq, StateT.run_bind, hq, pure_bind]
            simp only [hrun, hcg2, hwe]
            exact ih _ q' (hq2 _) (m - 160) (by omega)
          · have hce_const : ∀ ys : List U8, ys.length = 128 →
                ∀ zs : List U8, codeEncaps bufCryptoRng pk (ys ++ zs) =
                  ((codeEncaps bufCryptoRng pk ys).1, ys ++ zs) :=
              fun ys hys zs => (buf_encapsulate_append hPkFrom hEncL hCtRef pk ys zs hys).1 hlen
            have hce_indep : ∀ ys₁ ys₂ : List U8,
                (codeEncaps bufCryptoRng pk ys₁).1 = (codeEncaps bufCryptoRng pk ys₂).1 := by
              intro ys₁ ys₂
              have hb1 := kyberEncapsBadLength_of_libcrux hPkFrom bufCryptoRng pk.key_data ys₁ hlen
              have hb2 := kyberEncapsBadLength_of_libcrux hPkFrom bufCryptoRng pk.key_data ys₂ hlen
              have he : ∃ e, kem.KeyPublic.encapsulate bufCryptoRng pk ys₁ = .ok (.Err e, ys₁) ∧
                  kem.KeyPublic.encapsulate bufCryptoRng pk ys₂ = .ok (.Err e, ys₂) := by
                have hbad_res : ∀ s : List U8,
                    kem.kyber1024.Parameters.Insts.Libsignal_protocolKemParameters.encapsulate
                      bufCryptoRng pk.key_data s = .ok (.Err (), s) →
                    kem.KeyPublic.encapsulate bufCryptoRng pk s =
                      .ok (.Err (.BadKEMKeyLength pk.key_type pk.key_data.data.len), s) := by
                  intro s hs
                  unfold kem.KeyPublic.encapsulate
                  rw [hs, Aeneas.Std.bind_ok]
                  simp [core.result.Result.map_err,
                    kem.KeyPublic.encapsulate.closure.Insts.CoreOpsFunctionFnOnceTupleBadKEMKeyLengthSignalProtocolError.call_once,
                    kem.KeyMaterial.Insts.CoreOpsDerefDerefSliceU8.deref,
                    core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame, Aeneas.Std.bind_ok, pure_tc_eq]
                exact ⟨_, hbad_res ys₁ hb1, hbad_res ys₂ hb2⟩
              obtain ⟨e, h1, h2⟩ := he
              have hc1 : codeEncaps bufCryptoRng pk ys₁ = (.error e, ys₁) := by
                unfold codeEncaps
                rw [Copy.returnedOr_of_eq_ok (by rw [h1]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
              have hc2 : codeEncaps bufCryptoRng pk ys₂ = (.error e, ys₂) := by
                unfold codeEncaps
                rw [Copy.returnedOr_of_eq_ok (by rw [h2]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept]; rfl)]
              rw [hc1, hc2]
            have hrun : ∀ ys : List U8, ys.length = 128 → ∀ zs : List U8,
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run'
                    (xs ++ (ys ++ zs)) =
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (cont (.ok (ecRep kp), some (codeEncaps bufCryptoRng pk []).1))).run'
                    (ys ++ zs) := by
              intro ys hys zs
              obtain ⟨kp', h1, h2⟩ := buf_generate_append hX xs (ys ++ zs) hxslen
              rw [hgen2] at h2
              simp only [Result.ok.injEq, Prod.mk.injEq] at h2
              obtain ⟨rfl, -⟩ := h2
              have hcg1 : codeGenerate bufRng bufCryptoRng (xs ++ (ys ++ zs)) =
                  (.ok (ecRep kp), ys ++ zs) := by
                unfold codeGenerate
                rw [Copy.returnedOr_of_eq_ok (by rw [h1]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
              rw [simulateQ_bind, simulateQ_query]
              simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
              have hq : ((AEAD.withUnif (genFreshImpl P true)) (Sum.inr (pk, wantEncaps))).run
                  (xs ++ (ys ++ zs)) =
                  pure ((.ok (ecRep kp), some (codeEncaps bufCryptoRng pk []).1), ys ++ zs) := by
                simp only [AEAD.withUnif, QueryImpl.add_apply_inr, genFreshImpl, ↓reduceIte, P,
                  bufParams, get, MonadStateOf.get, getThe, set, MonadStateOf.set,
                  StateT.run_bind, stateT_run_get', stateT_run_set', StateT.run_pure,
                  pure_bind, hcg1, hwe, hce_const ys hys zs, hce_indep ys []]
              simp only [StateT.run'_eq, StateT.run_bind, hq, pure_bind]
            have hlhs2 : evalDist (do
                let ys ← bufCoins 128
                let zs ← bufCoins (m - 160)
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (liftM (OracleSpec.query (Sum.inr (pk, wantEncaps))) >>= cont)).run'
                    (xs ++ (ys ++ zs))) =
              evalDist (do
                let R' ← bufCoins (128 + (m - 160))
                (simulateQ (AEAD.withUnif (genFreshImpl P true))
                  (cont (.ok (ecRep kp), some (codeEncaps bufCryptoRng pk []).1))).run' R') := by
              rw [bufCoins_add 128 (m - 160)]
              simp only [bind_assoc, pure_bind]
              apply evalDist_bind_congr_of_support _ _ _ fun ys hys => ?_
              apply evalDist_bind_congr _ _ _ fun zs => ?_
              rw [hrun ys (bufCoins_length hys) zs]
            rw [hlhs2, ih _ q' (hq2 _) (128 + (m - 160)) (by omega)]
            simp only [hcg2, hwe]
            symm
            have hrhs_indep : ∀ ys : List U8,
                (codeEncaps bufCryptoRng pk ys).1 = (codeEncaps bufCryptoRng pk []).1 :=
              fun ys => hce_indep ys []
            simp only [hrhs_indep]
            exact OracleComp.evalDist_bind_const _ _
        · have hrun : ∀ rest : List U8,
              (simulateQ (AEAD.withUnif (genFreshImpl P true))
                (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run' (xs ++ rest) =
              (simulateQ (AEAD.withUnif (genFreshImpl P true))
                (cont (.ok (ecRep kp), none))).run' rest := by
            intro rest
            obtain ⟨kp', h1, h2⟩ := buf_generate_append hX xs rest hxslen
            rw [hgen2] at h2
            simp only [Result.ok.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            have hcg1 : codeGenerate bufRng bufCryptoRng (xs ++ rest) =
                (.ok (ecRep kp), rest) := by
              unfold codeGenerate
              rw [Copy.returnedOr_of_eq_ok (by rw [h1]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
            rw [simulateQ_bind, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
            have hq : ((AEAD.withUnif (genFreshImpl P true)) (Sum.inr (pk, wantEncaps))).run
                (xs ++ rest) =
                pure ((.ok (ecRep kp), none), rest) := by
              simp only [AEAD.withUnif, QueryImpl.add_apply_inr, genFreshImpl, ↓reduceIte, P,
                bufParams, get, MonadStateOf.get, getThe, set, MonadStateOf.set,
                StateT.run_bind, stateT_run_get', stateT_run_set', StateT.run_pure,
                pure_bind, hcg1, hwe, Bool.false_eq_true]
            simp only [StateT.run'_eq, StateT.run_bind, hq, pure_bind]
          have hlhs2 : evalDist (do
              let ys ← bufCoins 128
              let zs ← bufCoins (m - 160)
              (simulateQ (AEAD.withUnif (genFreshImpl P true))
                (liftM (OracleSpec.query (Sum.inr (pk, wantEncaps))) >>= cont)).run'
                  (xs ++ (ys ++ zs))) =
            evalDist (do
              let R' ← bufCoins (128 + (m - 160))
              (simulateQ (AEAD.withUnif (genFreshImpl P true))
                (cont (.ok (ecRep kp), none))).run' R') := by
            rw [bufCoins_add 128 (m - 160)]
            simp only [bind_assoc, pure_bind]
            apply evalDist_bind_congr _ _ _ fun ys => ?_
            apply evalDist_bind_congr _ _ _ fun zs => ?_
            rw [hrun (ys ++ zs)]
          rw [hlhs2, ih _ q' (hq2 _) (128 + (m - 160)) (by omega)]
          simp only [hcg2, hwe, Bool.false_eq_true, ↓reduceIte]
          symm
          exact OracleComp.evalDist_bind_const _ _
      rw [hstepReal]
      have hideal : evalDist (do
          let R ← bufCoins n
          (simulateQ (AEAD.withUnif (genFreshImpl P false))
            (liftM (OracleSpec.query (Sum.inr (pk, wantEncaps))) >>= cont)).run' R) =
        evalDist (do
          let xs ← bufCoins 32
          let ys ← bufCoins 128
          let g := (codeGenerate bufRng bufCryptoRng xs).1
          let e? : Option EncAns :=
            if wantEncaps g then
              match g with
              | .ok _ => some (codeEncaps bufCryptoRng pk ys).1
              | .error e => some (.error e)
            else none
          let R ← bufCoins n
          (simulateQ (AEAD.withUnif (genFreshImpl P false)) (cont (g, e?))).run' R) := by
        have hstep : ∀ R : List U8,
            (simulateQ (AEAD.withUnif (genFreshImpl P false))
              (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run' R =
            (do
              let rDraw ← bufCoins n
              let z := codeAliceDraw P pk rDraw
              (simulateQ (AEAD.withUnif (genFreshImpl P false))
                (cont (z.1, if wantEncaps z.1 then some z.2 else none))).run' R) := by
          intro R
          rw [simulateQ_bind, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
          have hq : ((AEAD.withUnif (genFreshImpl P false)) (Sum.inr (pk, wantEncaps))).run R =
              (do
                let rDraw ← bufCoins n
                let z := codeAliceDraw P pk rDraw
                pure ((z.1, if wantEncaps z.1 then some z.2 else none), R)) := by
            simp [AEAD.withUnif, QueryImpl.add_apply_inr, genFreshImpl, P, bufParams,
              liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run_bind,
              StateT.run_pure, bind_assoc, pure_bind]
          simp only [StateT.run'_eq, StateT.run_bind, hq, bind_assoc, pure_bind, map_bind]
        simp only [hstep]
        rw [OracleComp.evalDist_bind_bind_swap_of_uniform (bufCoins n) (bufCoins n)
          (fun R rDraw =>
            let z := codeAliceDraw P pk rDraw
            (simulateQ (AEAD.withUnif (genFreshImpl P false))
              (cont (z.1, if wantEncaps z.1 then some z.2 else none))).run' R)]
        rw [hsplitN, bufCoins_add 32 (128 + (n - 160)), bufCoins_add 128 (n - 160)]
        simp only [bind_assoc, pure_bind]
        apply evalDist_bind_congr_of_support _ _ _ fun xs hxs => ?_
        have hxslen : xs.length = 32 := bufCoins_length hxs
        obtain ⟨kp, -, hgen2⟩ := buf_generate_append hX xs [] hxslen
        have hcg2 : codeGenerate bufRng bufCryptoRng xs = (.ok (ecRep kp), []) := by
          unfold codeGenerate
          rw [Copy.returnedOr_of_eq_ok (by rw [hgen2]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
        apply evalDist_bind_congr_of_support _ _ _ fun ys hys => ?_
        have hyslen : ys.length = 128 := bufCoins_length hys
        have hcad : ∀ zs : List U8,
            codeAliceDraw P pk (xs ++ (ys ++ zs)) =
              (.ok (ecRep kp), (codeEncaps bufCryptoRng pk ys).1) := by
          intro zs
          obtain ⟨kp', h1, h2⟩ := buf_generate_append hX xs (ys ++ zs) hxslen
          rw [hgen2] at h2
          simp only [Result.ok.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          have hcg1 : codeGenerate bufRng bufCryptoRng (xs ++ (ys ++ zs)) =
              (.ok (ecRep kp), ys ++ zs) := by
            unfold codeGenerate
            rw [Copy.returnedOr_of_eq_ok (by rw [h1]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
          have hce1 : (codeEncaps bufCryptoRng pk (ys ++ zs)).1 =
              (codeEncaps bufCryptoRng pk ys).1 := by
            by_cases hlen : pk.key_data.data.length = 1568
            · rw [(buf_encapsulate_append hPkFrom hEncL hCtRef pk ys zs hyslen).2 hlen]
            · rw [(buf_encapsulate_append hPkFrom hEncL hCtRef pk ys zs hyslen).1 hlen]
          simp only [codeAliceDraw, P, bufParams, hcg1, hce1]
        simp only [hcad, hcg2]
        exact OracleComp.evalDist_bind_const _ _
      exact hideal.symm

/-- For every query count `q` and buffer length `n ≥ (32 + 128) * q` (with `160 ≤ n`), every
`GenFresh` adversary making at most `q` draw queries has `genFreshAdvantage = 0` on
`bufParams n ae pqDist`. -/
theorem genFresh_zero_buffer {Msg C : Type}
    (hX : X25519SecretContract) (hPkFrom : LibcruxPublicKeyTryFrom)
    (hEncL : LibcruxKyberEncapsTotal) (hCtRef : LibcruxCiphertextAsRef)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) (q n : ℕ) (hn : (32 + 128) * q ≤ n)
    (B : GenFreshAdversary (bufParams n ae pqDist))
    (hB : B.run.IsQueryBoundP (· matches Sum.inr _) q) :
    genFreshAdvantage (bufParams n ae pqDist) B = 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    unfold genFreshAdvantage GenFreshExp
    have heq : ∀ R₀ : List U8,
        (simulateQ (AEAD.withUnif (genFreshImpl (bufParams n ae pqDist) true)) B.run).run' R₀ =
        (simulateQ (AEAD.withUnif (genFreshImpl (bufParams n ae pqDist) false)) B.run).run' R₀ :=
      fun R₀ => by
        simp only [StateT.run'_eq,
          simulateQ_withUnif_irrel_of_zero (fun _ => by simp)
            (genFreshImpl (bufParams n ae pqDist) true)
            (genFreshImpl (bufParams n ae pqDist) false)
            B.run hB R₀]
    simp only [heq, sub_self, abs_zero]
  · have hn160 : 160 ≤ n := by omega
    unfold genFreshAdvantage GenFreshExp
    have hdist := genFresh_buffer_evalDist_eq hX hPkFrom hEncL hCtRef ae pqDist n hn160
      B.run q hB n (by omega)
    have hcoins : (bufParams n ae pqDist).coins = bufCoins n := rfl
    rw [hcoins, prEvent_eq_evalDist_singleton, prEvent_eq_evalDist_singleton, hdist, sub_self,
      abs_zero]

/-! ## Group 6c: One-draw uniformity does not cover two threaded draws

`bufParams 160` satisfies the one-draw contract `CoinsDrawsUniform`, yet an adversary that makes two
draw queries distinguishes its threaded generator from fresh draws with advantage at least
`255 / 256`: after the first draw with encapsulation the 160-byte buffer is empty, so the second key
pair comes from 32 zero bytes. The adversary tests byte 1 of the private key, which clamping keeps.
-/

private theorem byte1_ofDigits (l : List UInt8) :
    (l.getD 1 0).toNat = Nat.ofDigits 256 (l.map UInt8.toNat) / 256 % 256 := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · have ha : a.toNat < 256 := a.toNat_lt
    simp [Nat.ofDigits_cons]
    omega
  · have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, Nat.ofDigits_cons]
    omega

private theorem clamp_byte1_nat (D : ℕ) :
    curve25519.clamp D / 256 % 256 = D / 256 % 256 := by
  obtain ⟨K, hK⟩ : ∃ K, (2 : ℕ) ^ 254 = 65536 * K := ⟨2 ^ 238, by norm_num⟩
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hK; norm_num at hK
    · exact h
  unfold curve25519.clamp
  rw [hK]
  have hdm := Nat.div_add_mod D (65536 * K)
  have hlt := Nat.mod_lt D (by omega : 0 < 65536 * K)
  generalize D % (65536 * K) = x at hdm hlt ⊢
  generalize hv : 65536 * K * (D / (65536 * K)) = w at hdm
  obtain ⟨v, rfl⟩ : ∃ v, w = 65536 * v := ⟨K * (D / (65536 * K)), by rw [← hv]; ring⟩
  subst hdm
  omega

/-- Clamping keeps byte 1. -/
private theorem clamp_byte1 (b c : Key) (h : curve25519_dalek.scalar.clamp_integer b = .ok c) :
    c.val.getD 1 0#u8 = b.val.getD 1 0#u8 := by
  have hc := clampIntegerContract b
  rw [h, Result.ok.injEq] at hc
  subst hc
  apply UScalar.eq_of_val_eq
  have hbv : (b.val.getD 1 0#u8).val = (b.toVector.toList.getD 1 0).toNat := by
    rw [Array.toList_toVector]
    rcases b.val with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp
  rw [hbv, byte1_ofDigits, ← curve25519.decodeLittleEndian, ← clamp_byte1_nat,
    ← curve25519.decodeScalar25519]
  rw [Array.val_ofVector]
  simp [curve25519.encodeLittleEndian, Vector.toList_ofFn]
  rfl

private theorem bufKey_byte1 (r : List U8) :
    (Array.from_slice (Array.repeat 32#usize 0#u8)
      (bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice).2).val.getD 1 0#u8 = r.getD 1 0#u8 := by
  rw [Array.from_slice_val _ _ (by simp [bufFillBytes])]
  simp [bufFillBytes]

/-- On the buffer generator, the generated key pair has a private key whose byte 1 is byte 1 of
the buffer, and generation consumes 32 bytes. -/
private theorem buf_codeGenerate (hX : X25519SecretContract) (r : List U8) :
    ∃ (pubk : ECPub) (c : Key), codeGenerate bufRng bufCryptoRng r =
      (.ok (pubk, ⟨.DjbPrivateKey c⟩), r.drop 32) ∧ c.val.getD 1 0#u8 = r.getD 1 0#u8 := by
  have hbyte := bufKey_byte1 r
  have hfst := bufFill_fst r
  rcases hfb : bufFillBytes r (Array.repeat 32#usize 0#u8).to_slice with ⟨r₁, s⟩
  rw [hfb] at hbyte hfst
  dsimp only at hbyte hfst
  subst hfst
  let k : Key := Array.from_slice (Array.repeat 32#usize 0#u8) s
  obtain ⟨c, hc, -⟩ := clampIntegerContract.idem k
  obtain ⟨sec, hsec, hbytes⟩ := hX.1 c
  obtain ⟨pk, a, hpk, ha⟩ := hX.derive_total sec
  refine ⟨⟨.DjbPublicKey a⟩, c, ?_, (clamp_byte1 k c hc).trans hbyte⟩
  have hfill : bufCryptoRng.RngCoreInst.fill_bytes r (Array.repeat 32#usize 0#u8).to_slice =
      .ok (r.drop 32, s) := by
    rw [← hfb]; rfl
  have hgen : curve.KeyPair.generate bufRng bufCryptoRng r =
      .ok (⟨⟨.DjbPublicKey a⟩, ⟨.DjbPrivateKey c⟩⟩, r.drop 32) := by
    have h1 : curve.KeyPair.generate bufRng bufCryptoRng r =
        libsignal_core.curve.KeyPair.readClampDerive bufCryptoRng r :=
      libsignal_core.curve.KeyPair.generate_eq_readClampDerive bufRng bufCryptoRng r
    rw [h1]
    simp only [libsignal_core.curve.KeyPair.readClampDerive, hfill, Aeneas.Std.bind_ok,
      uncurry_apply_pair]
    simp only [k] at hc
    simp only [hc, Aeneas.Std.bind_ok, hsec, hpk, ha, hbytes]
  unfold codeGenerate
  rw [Copy.returnedOr_of_eq_ok (by rw [hgen]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
  rfl

/-- Two draw queries with encapsulation to `pk`, then a test of byte 1 of the second private
key. -/
def twoDrawAttack {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) (pk : PQPub) :
    GenFreshAdversary P where
  run := do
    let _ ← query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => true))
    let a ← query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => true))
    pure (privByte1Zero a.1)

theorem twoDrawAttack_bound {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) (pk : PQPub) :
    (twoDrawAttack P pk).run.IsQueryBoundP (· matches Sum.inr _) 2 := by
  simp [twoDrawAttack, isQueryBoundP_query_bind_iff]

private theorem sim_inr_true {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) {α : Type}
    (pk : PQPub) (wantEncaps : GenAns → Bool)
    (cont : GenAns × Option EncAns → OracleComp GenFreshSpec α) (r : List U8) :
    (simulateQ (AEAD.withUnif (genFreshImpl P true))
      (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run' r =
    (simulateQ (AEAD.withUnif (genFreshImpl P true))
      (cont (realStep P pk wantEncaps r).1)).run' (realStep P pk wantEncaps r).2 := by
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  have hq : ((AEAD.withUnif (genFreshImpl P true)) (Sum.inr (pk, wantEncaps))).run r =
      pure (realStep P pk wantEncaps r) := by
    simp only [AEAD.withUnif, QueryImpl.add_apply_inr]
    exact genFreshImpl_true_run P pk wantEncaps r
  simp only [StateT.run'_eq, StateT.run_bind, hq, pure_bind]

private theorem sim_inr_false {Msg C : Type} (P : Params (List U8) Msg C Unit Unit) {α : Type}
    (pk : PQPub) (wantEncaps : GenAns → Bool)
    (cont : GenAns × Option EncAns → OracleComp GenFreshSpec α) (R : List U8) :
    (simulateQ (AEAD.withUnif (genFreshImpl P false))
      (liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, wantEncaps))) >>= cont)).run' R =
    P.coins >>= fun r => (simulateQ (AEAD.withUnif (genFreshImpl P false))
      (cont (maskedDraw P pk wantEncaps r))).run' R := by
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  have hq : ((AEAD.withUnif (genFreshImpl P false)) (Sum.inr (pk, wantEncaps))).run R =
      (fun r => (maskedDraw P pk wantEncaps r, R)) <$> P.coins := by
    simp only [AEAD.withUnif, QueryImpl.add_apply_inr]
    exact genFreshImpl_false_run P pk wantEncaps R
  simp only [StateT.run'_eq, StateT.run_bind, hq, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, pure_bind]

private theorem bufCoins_one : bufCoins 1 = (fun b => [b]) <$> ($ᵗ U8 : ProbComp U8) := by
  simp [bufCoins, map_eq_bind_pure_comp]

private theorem prEvent_byte1_bufCoins :
    Pr{let r ← bufCoins 160}[r.getD 1 0#u8 = 0#u8] = (256 : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace U8 := ⊤
  have hm : Pr{let r ← bufCoins 160}[r.getD 1 0#u8 = 0#u8] =
      Pr{let b ← (fun r : List U8 => r.getD 1 0#u8) <$> bufCoins 160}[b = 0#u8] := by
    rw [prEvent_map]
  have hc : (fun r : List U8 => r.getD 1 0#u8) <$> bufCoins 160 = (do
      let _ ← ($ᵗ U8 : ProbComp U8)
      let b ← ($ᵗ U8 : ProbComp U8)
      let _ ← bufCoins 158
      pure b) := by
    rw [show (160 : ℕ) = 1 + (1 + 158) from rfl, bufCoins_add, bufCoins_add, bufCoins_one]
    simp only [map_bind, bind_map_left, bind_assoc, map_pure, pure_bind, List.singleton_append,
      List.getD_cons_succ, List.getD_cons_zero]
  rw [hm, hc, prEvent_eq_evalDist_singleton, OracleComp.evalDist_bind_const]
  have hin : 𝒟[(do
      let b ← ($ᵗ U8 : ProbComp U8)
      let _ ← bufCoins 158
      pure b)] = 𝒟[($ᵗ U8 : ProbComp U8)] := by
    conv_rhs => rw [← bind_pure ($ᵗ U8 : ProbComp U8)]
    exact evalDist_bind_congr _ _ _ fun b => OracleComp.evalDist_bind_const _ _
  rw [hin, SampleableType.evalDist_uniformSample_singleton, card_u8]
  norm_num

/-- **Two-draw attack.** `bufParams 160` satisfies the one-draw contract `CoinsDrawsUniform`, and
the two-draw adversary `twoDrawAttack` has generator advantage at least `255 / 256` on it: the
threaded world always outputs `true`, and the fresh world outputs `true` with probability
`1 / 256`. -/
theorem twoDrawAttack_advantage {Msg C : Type} (hX : X25519SecretContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hEncL : LibcruxKyberEncapsTotal)
    (hCtRef : LibcruxCiphertextAsRef)
    (ae : AEAD.Scheme ProbComp Msg Key (ECPub × ECPub × PQPub) C) (pqDist : ProbComp PQKeyPair)
    (pk : PQPub) (hpk : pk.key_data.data.length = 1568) :
    CoinsDrawsUniform (bufParams 160 ae pqDist) ∧
      255 / 256 ≤ genFreshAdvantage (bufParams 160 ae pqDist)
        (twoDrawAttack (bufParams 160 ae pqDist) pk) := by
  refine ⟨coinsDrawsUniform_buf 160 (by decide) ae pqDist, ?_⟩
  set P := bufParams 160 ae pqDist with hP
  have hcoins : P.coins = bufCoins 160 := rfl
  have hgenP : ∀ r, codeGenerate P.rngInst P.cryptoRngInst r = codeGenerate bufRng bufCryptoRng r :=
    fun _ => rfl
  have hencP : ∀ r, codeEncaps P.cryptoRngInst pk r = codeEncaps bufCryptoRng pk r := fun _ => rfl
  have hrun : (twoDrawAttack P pk).run =
      liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => true))) >>= fun _ =>
        liftM (OracleSpec.query (spec := GenFreshSpec) (Sum.inr (pk, fun _ => true))) >>= fun a =>
          pure (privByte1Zero a.1) := rfl
  -- The threaded world outputs `true` on every 160-byte buffer.
  have hreal : ∀ R₀ ∈ support (bufCoins 160),
      (simulateQ (AEAD.withUnif (genFreshImpl P true)) (twoDrawAttack P pk).run).run' R₀ =
        pure true := by
    intro R₀ hR₀
    have hlen : R₀.length = 160 := bufCoins_length hR₀
    obtain ⟨pubk, c, hg, -⟩ := buf_codeGenerate hX R₀
    have hys : (R₀.drop 32).take 128 ++ [] = R₀.drop 32 := by
      rw [List.append_nil]; exact List.take_of_length_le (by simp [hlen])
    have henc := (buf_encapsulate_append hPkFrom hEncL hCtRef pk ((R₀.drop 32).take 128) []
      (by simp [hlen])).2 hpk
    rw [hys] at henc
    obtain ⟨pubk₀, c₀, hg₀, hc₀⟩ := buf_codeGenerate hX []
    have hstep₁ : (realStep P pk (fun _ => true) R₀).2 = [] := by
      simp only [realStep, hgenP, hg, hencP, henc, ↓reduceIte]
    have hstep₂ : (realStep P pk (fun _ => true) []).1.1 =
        .ok (pubk₀, ⟨.DjbPrivateKey c₀⟩) := by
      simp only [realStep, hgenP, hg₀, ↓reduceIte]
    rw [hrun, sim_inr_true, sim_inr_true, hstep₁]
    simp only [List.getD_nil] at hc₀
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, hstep₂, privByte1Zero,
      hc₀, decide_true]
  -- The fresh world outputs whether byte 1 of the last fresh buffer is zero.
  have hideal : ∀ R₀,
      (simulateQ (AEAD.withUnif (genFreshImpl P false)) (twoDrawAttack P pk).run).run' R₀ =
        bufCoins 160 >>= fun _ => bufCoins 160 >>= fun r =>
          pure (decide (r.getD 1 0#u8 = 0#u8)) := by
    intro R₀
    rw [hrun, sim_inr_false, hcoins]
    refine bind_congr fun _ => ?_
    rw [sim_inr_false, hcoins]
    refine bind_congr fun r => ?_
    obtain ⟨pubk, c, hg, hcb⟩ := buf_codeGenerate hX r
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
    simp only [maskedDraw, codeAliceDraw, hgenP, hg, privByte1Zero, hcb]
  have h1 : 𝒟[GenFreshExp P (twoDrawAttack P pk) true] = 𝒟[(pure true : ProbComp Bool)] := by
    let _ : MeasurableSpace Bool := ⊤
    unfold GenFreshExp
    rw [hcoins]
    rw [evalDist_bind_congr_of_support _ _ (fun _ => pure true) fun R₀ hR₀ => by
      rw [hreal R₀ hR₀]]
    exact OracleComp.evalDist_bind_const _ _
  have h2 : 𝒟[GenFreshExp P (twoDrawAttack P pk) false] =
      𝒟[(fun r : List U8 => decide (r.getD 1 0#u8 = 0#u8)) <$> bufCoins 160] := by
    let _ : MeasurableSpace Bool := ⊤
    unfold GenFreshExp
    rw [hcoins]
    simp_rw [hideal]
    rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const, map_eq_bind_pure_comp]
    rfl
  have hp1 : Pr{let b ← GenFreshExp P (twoDrawAttack P pk) true}[b = true] = 1 := by
    let _ : MeasurableSpace Bool := ⊤
    rw [prEvent_eq_evalDist_singleton, h1, ← prEvent_eq_evalDist_singleton]
    simp
  have hp2 : Pr{let b ← GenFreshExp P (twoDrawAttack P pk) false}[b = true] = (256 : ℝ≥0∞)⁻¹ := by
    let _ : MeasurableSpace Bool := ⊤
    rw [prEvent_eq_evalDist_singleton, h2, ← prEvent_eq_evalDist_singleton, prEvent_map]
    simp only [decide_eq_true_eq]
    exact prEvent_byte1_bufCoins
  unfold genFreshAdvantage
  rw [hp1, hp2]
  have : ((256 : ℝ≥0∞)⁻¹).toReal = 1 / 256 := by norm_num
  rw [this, ENNReal.toReal_one]
  norm_num [abs_of_pos]

/-! ## Group 7: Unbounded-adversary inversion (`invertSPK`, `invertA`) -/

open Classical in
/-- Non-efficient inversion of Bob's signed prekey from a bundle `B`: picks a private key whose
pair lies in `support (codeOps P.withCodeKeygen).ecKeys`. -/
def invertSPK {Rand Msg C IdC IdK : Type} (P : Params Rand Msg C IdC IdK)
    (B : Bundle codeTypes) : ECPriv :=
  if h : ∃ sk : ECPriv, (B.signed, sk) ∈ support (codeOps P.withCodeKeygen).ecKeys then
    Classical.choose h
  else
    ⟨.DjbPrivateKey (Array.repeat 32#usize 0#u8)⟩

/-- Unbounded adversary that opens Bob's session, inverts Bob's signed prekey via `invertSPK`,
relays guarded messages within `honestBudget`, and returns the recovered pair as its state. -/
def invertA {Rand Msg C IdC IdK : Type} {m : Type → Type} {TK : Type}
    (P : Params Rand Msg C IdC IdK)
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    (w₀ : UMsg codeTypes C) : AKE.UAKE.Adversary proto where
  State := Option (ECPub × ECPriv)
  challenge _ _ := do
    let (sid, b?) ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr .openT)
    let found := match b? with
      | some (.bundle B) => some (B.signed, invertSPK P B)
      | _ => none
    let r₁ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepChallenge (fitGuard w₀ (b?.getD w₀))))
    let r₂ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepT sid (fitGuard w₀ (r₁.elim id fun _ => w₀))))
    let _ ← query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes C))
      (Sum.inr (.stepChallenge (fitGuard w₀ (r₂.elim id fun _ => w₀))))
    pure found
  post _ _ := pure false

/-- `invertA P w₀` stays within `honestBudget`. -/
theorem invertA_within {Rand Msg C IdC IdK : Type} {m : Type → Type} {TK : Type}
    (P : Params Rand Msg C IdC IdK)
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    (w₀ : UMsg codeTypes C) :
    (invertA P (proto := proto) w₀).Within honestBudget := by
  refine ⟨fun uk w => ?_, fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  simp only [invertA, honestBudget, AKE.UAKE.WithinPhase, bind_pure_comp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      not_true_eq_false, Order.lt_one_iff, or_true, ↓reduceIte, tsub_self, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_one_iff, or_self, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, Order.lt_two_iff, zero_le, or_self, ↓reduceIte,
      true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]
  · simp only [add_apply_inr, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff,
      Bool.false_eq_true, not_false_eq_true, lt_self_iff_false, or_false, ↓reduceIte, true_and]
    rintro ⟨sid, b⟩
    simp [isQueryBoundP_query_bind_iff]

/-- `invertA P w₀` sends only fitting code messages whenever `w₀` fits in memory. -/
theorem invertA_fitting {Rand Msg C IdC IdK : Type} {m : Type → Type} {TK : Type}
    (P : Params Rand Msg C IdC IdK)
    {proto : AKE.UAKE.Scheme m Key (AliceLT codeTypes Msg) TK (UMsg codeTypes C)}
    {w₀ : UMsg codeTypes C} (hw₀ : FitsInMemoryCode w₀) :
    (invertA P (proto := proto) w₀).SendsFittingCodeMessages := by
  refine ⟨fun uk w => ?_, fun _ _ => trivial⟩
  dsimp only [invertA]
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp, fun ⟨sid, b?⟩ => ?_⟩
  dsimp only
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp [fitGuard_fits hw₀], fun r₁ => ?_⟩
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨by simp [fitGuard_fits hw₀], fun r₂ => ?_⟩
  rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  exact ⟨by simp [fitGuard_fits hw₀], fun _ => trivial⟩

/-- Directly on `invertA`'s execution in `challengeSession`: whenever `(uk, tk)` comes from
`setup` with `tk.spkSig = .ok σS` and session `0` published its bundle (i.e. has non-empty
transcript), `invertA` outputs a state `some (tk.spk.1, sk)` whose pair `(tk.spk.1, sk)` lies in
`support (codeOps P.withCodeKeygen).ecKeys`. -/
theorem invertA_recovers_spk {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) (w₀ : UMsg codeTypes C)
    (R₀ : Rand) (uk : AliceLT codeTypes Msg) (tk : BobLT codeTypes) (σs : CodeShared Rand)
    (hsetup : ((uk, tk), σs) ∈ support (((uakeCode P prm msg hasOPK kind cc).setup).run ⟨R₀, []⟩))
    (σS : Slice U8) (hspkSig : tk.spkSig = .ok σS)
    (cr : AKE.UAKE.ChallengeResult (uakeCode P prm msg hasOPK kind cc))
    (aSt : Option (ECPub × ECPriv))
    (env : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc))
    (tk' : BobLT codeTypes) (σ' : CodeShared Rand)
    (hrun : ((cr, (aSt, env, tk')), σ') ∈
      support ((AKE.UAKE.challengeSession (codeLift Rand)
        (invertA P (proto := uakeCode P prm msg hasOPK kind cc) w₀) uk tk).run σs))
    (hpub : ∃ t, env.tSessions[0]? = some t ∧ t.transcript.entries ≠ []) :
    ∃ sk : ECPriv, aSt = some (tk.spk.1, sk) ∧
      (tk.spk.1, sk) ∈ support (codeOps P.withCodeKeygen).ecKeys := by
  have hcodeM_pure : ∀ {α : Type} (a : α) (σ : CodeShared Rand),
      (pure a : CodeM Rand α).run σ = pure (a, σ) := fun _ _ => rfl
  have hcodeM_lift : ∀ {α : Type} (x : CodeM Rand α)
      (e : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc)) (σ : CodeShared Rand),
      ((liftM x : StateT (AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc)) (CodeM Rand) α).run e).run σ =
        (do let (a, σ') ← x.run σ; pure ((a, e), σ')) := by
    intro α x e σ
    simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run_bind, StateT.run_pure]
  have hspk_mem : tk.spk ∈ support (codeOps P.withCodeKeygen).ecKeys := by
    dsimp only [uakeCode, uakeSim, codeHooks] at hsetup
    rw [StateT.run_lift] at hsetup
    erw [MonadAttach.mem_support_bind] at hsetup
    obtain ⟨⟨uk', tk'⟩, h1, h2⟩ := hsetup
    erw [MonadAttach.mem_support_pure] at h2
    obtain ⟨hpair, -⟩ := Prod.mk.inj h2
    obtain ⟨-, htk_eq⟩ := Prod.mk.inj hpair
    subst htk_eq
    erw [MonadAttach.mem_support_bind] at h1
    obtain ⟨ikA, -, h1⟩ := h1
    erw [MonadAttach.mem_support_bind] at h1
    obtain ⟨ikB, -, h1⟩ := h1
    erw [MonadAttach.mem_support_bind] at h1
    obtain ⟨spk, hspk_gen, h1⟩ := h1
    erw [MonadAttach.mem_support_bind] at h1
    obtain ⟨spkBytes, -, h1⟩ := h1
    erw [MonadAttach.mem_support_bind] at h1
    obtain ⟨sigS, -, h1⟩ := h1
    have hspk_eq : tk.spk = spk := by
      cases kind with
      | oneTime =>
        simp only [pure_bind] at h1
        erw [MonadAttach.mem_support_pure] at h1
        exact (Prod.mk.inj h1).2 ▸ rfl
      | lastResort =>
        simp only [bind_assoc] at h1
        erw [MonadAttach.mem_support_bind] at h1
        obtain ⟨_, -, h1⟩ := h1
        erw [MonadAttach.mem_support_bind] at h1
        obtain ⟨_, -, h1⟩ := h1
        erw [MonadAttach.mem_support_bind] at h1
        obtain ⟨_, -, h1⟩ := h1
        simp only [pure_bind] at h1
        erw [MonadAttach.mem_support_pure] at h1
        exact (Prod.mk.inj h1).2 ▸ rfl
    rw [hspk_eq]
    dsimp only [codeGenKey] at hspk_gen
    erw [MonadAttach.mem_support_bind] at hspk_gen
    obtain ⟨r₃, hr₃, hspk_gen⟩ := hspk_gen
    have hr₃' : r₃ ∈ support P.coins := mem_support_of_mem_liftM hr₃
    erw [MonadAttach.mem_support_bind] at hspk_gen
    obtain ⟨⟨kp, r₃'⟩, hkp, hspk_p⟩ := hspk_gen
    rw [mem_support_liftResult] at hkp
    erw [MonadAttach.mem_support_pure] at hspk_p
    subst hspk_p
    have hcg : codeGenerate P.rngInst P.cryptoRngInst r₃ = (.ok (ecRep kp), r₃') := by
      unfold codeGenerate
      rw [Copy.returnedOr_of_eq_ok (by rw [hkp]; simp [Aeneas.Std.bind_ok, pure_tc_eq]; rfl)]
    change ecRep kp ∈ support (ecRep <$> P.withCodeKeygen.ecKeygen)
    rw [MonadAttach.support_map]
    refine ⟨kp, ?_, rfl⟩
    change kp ∈ support ((fun r => _) <$> P.coins)
    rw [MonadAttach.support_map]
    refine ⟨r₃, hr₃', ?_⟩
    simp only [hcg]
    cases kp; rfl
  -- Trace `invertA.challenge` inside `challengeSession` to extract the bundle opened at session 0.
  unfold AKE.UAKE.challengeSession at hrun
  have hUinit : (uakeCode P prm msg hasOPK kind cc).U.init uk =
      pure (.waitForMsg (AliceState.start uk)) := rfl
  rw [hUinit, pure_bind, StateT.run_bind] at hrun
  erw [MonadAttach.mem_support_bind] at hrun
  obtain ⟨⟨⟨aSt₁, env₁⟩, σ₁⟩, hsim, hfin⟩ := hrun
  rw [StateT.run_bind] at hfin
  erw [MonadAttach.mem_support_bind] at hfin
  obtain ⟨⟨k0, σ₂⟩, _, hfin2⟩ := hfin
  rw [hcodeM_pure] at hfin2
  erw [MonadAttach.mem_support_pure] at hfin2
  obtain ⟨hres, -⟩ := Prod.mk.inj hfin2
  obtain ⟨-, hst_eq⟩ := Prod.mk.inj hres
  obtain ⟨haSt_eq, hrest_eq⟩ := Prod.mk.inj hst_eq
  obtain ⟨henv_eq, -⟩ := Prod.mk.inj hrest_eq
  subst haSt_eq henv_eq
  -- Unfold the 4 queries of `invertA.challenge`.
  dsimp only [invertA] at hsim
  simp only [HasQuery.instOfMonadLift_query, simulateQ_bind, StateT.run_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_pure]
    at hsim
  erw [MonadAttach.mem_support_bind] at hsim
  obtain ⟨⟨⟨⟨sid, b?⟩, envA⟩, σA⟩, hq1, hsim⟩ := hsim
  dsimp only at hsim
  simp only [HasQuery.instOfMonadLift_query, simulateQ_bind, StateT.run_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_pure]
    at hsim
  erw [MonadAttach.mem_support_bind] at hsim
  obtain ⟨⟨⟨r₁, envB⟩, σB⟩, hq2, hsim⟩ := hsim
  erw [MonadAttach.mem_support_bind] at hsim
  obtain ⟨⟨⟨r₂, envC⟩, σC⟩, hq3, hsim⟩ := hsim
  erw [MonadAttach.mem_support_bind] at hsim
  obtain ⟨⟨⟨r₃, envD⟩, σD⟩, hq4, hsim⟩ := hsim
  dsimp only at hsim
  erw [MonadAttach.mem_support_pure] at hsim
  obtain ⟨hfinal, -⟩ := Prod.mk.inj hsim
  obtain ⟨hfound_eq, henvD_eq⟩ := Prod.mk.inj hfinal
  subst hfound_eq henvD_eq
  -- Analyze query 1 (`.openT`): either `b? = some (.bundle B)` with `B.signed = tk.spk.1`,
  -- or `b? = none` with `envA.tSessions = [⟨.dead, ⟨[]⟩, none, false⟩]`.
  have hopImpl : ∀ (q : AKE.UAKE.Op (UMsg codeTypes C))
      (e : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc)) (σ : CodeShared Rand),
      ((AKE.UAKE.oracleImpl (codeLift Rand) (uakeCode P prm msg hasOPK kind cc) tk (Sum.inr q)).run e).run σ =
      ((AKE.UAKE.opImpl (uakeCode P prm msg hasOPK kind cc) tk q).run e).run σ := fun _ _ _ => rfl
  have hopen_cases :
      (∃ B, b? = some (.bundle B) ∧ B.signed = tk.spk.1) ∨
      (b? = none ∧ sid = 0 ∧ envA.tSessions = [⟨.dead, ⟨[]⟩, none, false⟩]) := by
    rw [hopImpl] at hq1
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', set, MonadStateOf.set,
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc] at hq1
    erw [MonadAttach.mem_support_bind] at hq1
    obtain ⟨⟨rinit', σA'⟩, hrinit', hq1'⟩ := hq1
    erw [MonadAttach.mem_support_pure] at hq1'
    obtain ⟨h1', -⟩ := Prod.mk.inj hq1'
    obtain ⟨hsb, henvA_eq⟩ := Prod.mk.inj h1'
    obtain ⟨hsid_eq, hb_eq⟩ := Prod.mk.inj hsb
    subst hsid_eq hb_eq henvA_eq
    dsimp only [uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient] at hrinit'
    rw [hspkSig] at hrinit'
    rw [StateT.run_bind] at hrinit'
    erw [MonadAttach.mem_support_bind] at hrinit'
    obtain ⟨⟨s?, σ'1⟩, _, hcase⟩ := hrinit'
    cases s? with
    | none =>
      rw [hcodeM_pure] at hcase
      erw [MonadAttach.mem_support_pure] at hcase
      obtain ⟨hri, -⟩ := Prod.mk.inj hcase
      dsimp only
      rw [hri]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | some sh =>
      rw [hcodeM_pure] at hcase
      erw [MonadAttach.mem_support_pure] at hcase
      obtain ⟨hri, -⟩ := Prod.mk.inj hcase
      dsimp only
      rw [hri]
      exact Or.inl ⟨bundleOf prm tk σS sh.1, rfl, rfl⟩
  -- Helper: `.stepChallenge` never modifies `tSessions`.
  have hstepCh_ts : ∀ (w : UMsg codeTypes C) (e₁ e₂ : AKE.UAKE.Env (uakeCode P prm msg hasOPK kind cc))
      (s₁ s₂ : CodeShared Rand) (ans : _),
      ((ans, e₂), s₂) ∈ support (((AKE.UAKE.oracleImpl (codeLift Rand)
        (uakeCode P prm msg hasOPK kind cc) tk (Sum.inr (.stepChallenge w))).run e₁).run s₁) →
      e₂.tSessions = e₁.tSessions := by
    intro w e₁ e₂ s₁ s₂ ans hq
    rw [hopImpl] at hq
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc] at hq
    by_cases hd : e₁.challengeDone
    · simp only [hd, ↓reduceIte, StateT.run_pure] at hq
      erw [MonadAttach.mem_support_pure] at hq
      exact congrArg AKE.UAKE.Env.tSessions (Prod.mk.inj (Prod.mk.inj hq).1).2
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM, monadLift,
        MonadLift.monadLift, stateT_run_lift', StateT.run_pure, pure_bind, bind_assoc] at hq
      erw [MonadAttach.mem_support_bind] at hq
      obtain ⟨⟨sr, s1'⟩, _, hrest⟩ := hq
      cases sr with
      | reject =>
        simp only [StateT.run_pure] at hrest
        erw [MonadAttach.mem_support_pure] at hrest
        exact congrArg AKE.UAKE.Env.tSessions (Prod.mk.inj (Prod.mk.inj hrest).1).2
      | acceptAndSend st' out done =>
        simp only [StateT.run_bind, set, MonadStateOf.set, stateT_run_set', pure_bind,
          StateT.run_pure] at hrest
        erw [MonadAttach.mem_support_pure] at hrest
        have he := (Prod.mk.inj (Prod.mk.inj hrest).1).2
        rw [he]
      | complete st' =>
        simp only [StateT.run_bind, set, MonadStateOf.set, stateT_run_set', pure_bind,
          StateT.run_pure] at hrest
        erw [MonadAttach.mem_support_pure] at hrest
        have he := (Prod.mk.inj (Prod.mk.inj hrest).1).2
        rw [he]
  rcases hopen_cases with ⟨B, rfl, hBsigned⟩ | ⟨rfl, rfl, hdead⟩
  · -- Published bundle case: `aSt = some (tk.spk.1, invertSPK P B)`.
    refine ⟨invertSPK P B, by dsimp only; rw [hBsigned]; rfl, ?_⟩
    have hex : ∃ sk : ECPriv, (B.signed, sk) ∈ support (codeOps P.withCodeKeygen).ecKeys :=
      ⟨tk.spk.2, hBsigned ▸ hspk_mem⟩
    have hinv : invertSPK P B = Classical.choose hex := by
      unfold invertSPK
      exact dite_eq_left hex
    rw [hinv, ← hBsigned]
    exact Classical.choose_spec hex
  · -- Dead session case contradicts `hpub`: `env.tSessions[0]` has empty transcript.
    have htsB : envB.tSessions = [⟨.dead, ⟨[]⟩, none, false⟩] :=
      (hstepCh_ts _ _ _ _ _ _ hq2).trans hdead
    have htsC : envC.tSessions = [⟨.dead, ⟨[]⟩, none, false⟩] := by
      rw [hopImpl] at hq3
      simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
        stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', StateT.run_pure,
        pure_bind, bind_assoc, htsB, List.getElem?_cons_zero] at hq3
      erw [MonadAttach.mem_support_bind] at hq3
      obtain ⟨⟨sr', s1''⟩, hstep, hrest⟩ := hq3
      dsimp only [uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient] at hstep
      rw [hcodeM_pure] at hstep
      erw [MonadAttach.mem_support_pure] at hstep
      obtain ⟨hsr', -⟩ := Prod.mk.inj hstep
      dsimp only at hrest
      rw [hsr'] at hrest
      simp only [StateT.run_pure] at hrest
      erw [MonadAttach.mem_support_pure] at hrest
      rw [(Prod.mk.inj (Prod.mk.inj hrest).1).2, htsB]
    have htsD : env.tSessions = [⟨.dead, ⟨[]⟩, none, false⟩] :=
      (hstepCh_ts _ _ _ _ _ _ hq4).trans htsC
    obtain ⟨t, ht, hne⟩ := hpub
    rw [htsD, List.getElem?_cons_zero] at ht
    injection ht with ht
    subst ht
    exact absurd rfl hne

/-- All premises of both headlines hold jointly for `invertA` and `honestBudget` at `toyP320`,
given the contracts on outside crates: the shared record for two draws, the KEM-only record with
`εpk = 1` and `δ = 1`, and the adversary premises. -/
theorem invertA_premises (d : libsignal_core.address.DeviceId) (hasOPK : Bool) (kind : PrekeyKind)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let prm := toyPrm d
    let cc := toyCC d
    let w₀ : UMsg codeTypes Unit := .confirmation ()
    let A := invertA toyP320 (proto := uakeCode toyP320 prm () hasOPK kind cc) w₀
    ExtractedContracts toyP320 prm (max 1 honestBudget.ch.challenges) ∧
    ExtractedKEMContracts toyP320 1 1 ∧
    A.SendsFittingCodeMessages ∧
    A.Within honestBudget ∧
    honestBudget.ch.steps + honestBudget.po.steps + 1 < 2 ^ 768 := by
  intro prm cc w₀ A
  obtain ⟨-, ⟨h1, h2, -, -, hβF⟩⟩ := jointSat_kem d hasOPK kind hX hXA hPkFrom hSkFrom hCtFrom
    hCtRef hCtRT hEncL hDecL hS H hH hUuid
  exact ⟨h1, h2, invertA_fitting toyP320 trivial, invertA_within toyP320 _, hβF⟩

/-! ## Group 8 (part 1): Selective AEAD `tagAE`, `compP`, `replayP`, and direct replay observations -/

/-- Parameterized completion/replay parameter family backed by `bufCoins 160`. -/
def compP {C : Type} (ae : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) : Params (List U8) Unit C Unit Unit :=
  bufParams 160 ae pqDist

/-- Selective Boolean AEAD: encrypts to `true`, decrypts `true` to `some ()` and `false` to `none`. -/
def tagAE : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) Bool where
  encrypt _ _ _ := pure true
  decrypt _ _ c := if c then some () else none

/-- `tagAE` is perfectly correct, proved via `AEAD.perfectlyCorrect_iff`. -/
theorem tagAE_perfectlyCorrect : AEAD.PerfectlyCorrect tagAE :=
  AEAD.perfectlyCorrect_iff.mpr fun _ _ m c hc => by
    cases m
    simp only [tagAE, MonadAttach.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    rfl

/-- Replay parameter instance carrying `C := Bool` and `tagAE`. -/
def replayP (pqDist : ProbComp PQKeyPair) : Params (List U8) Unit Bool Unit Unit :=
  compP tagAE pqDist

/-- Under `storeHooks` for `.lastResort`, delivering a valid initial message to session `0` and
replaying it to session `1` yields answers `(.inl (.confirmation true), .inr ())`, advances
session `0` to `.done`, leaves session `1` in `.awaiting`, and records `[rk]` in `used`. -/
theorem replay_second_session_rejected (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (uk : AliceLT codeTypes Unit) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (w : Wire codeTypes)
    (bv : BView codeTypes) (rk : ReplayKey) (R₀ : List U8)
    (tr₀ tr₁ : AKE.UAKE.Transcript (UMsg codeTypes Bool))
    (hbob : bobTry (codeOps (replayP pqDist).withCodeKeygen) prm tk s w = .ok (some bv))
    (hrk : replayKey w = some rk) :
    let proto := uakeSim prm (storeHooks (replayP pqDist) prm () false .lastResort)
    let env₀ : AKE.UAKE.Env proto :=
      ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
        [⟨.awaiting tk s (), tr₀, none, false⟩, ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
    let prog : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        ((UMsg codeTypes Bool ⊕ Unit) × (UMsg codeTypes Bool ⊕ Unit)) := do
      let a₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr (.stepT 0 (.initial w true))))
      let a₂ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr (.stepT 1 (.initial w true))))
      pure (a₁, a₂)
    ∀ p ∈ support (((simulateQ (AKE.UAKE.oracleImpl
        (ProbCompLift.ofMonadLift (StateT (CodeShared (List U8)) ProbComp)) proto tk)
        prog).run env₀).run ⟨R₀, []⟩),
      p.1.1 = (.inl (.confirmation true), .inr ()) ∧
      (match p.1.2.tSessions[0]? with | some t => (t.state matches .done _ _ _ _ _) | none => False) ∧
      (match p.1.2.tSessions[1]? with | some t => t.state = .awaiting tk s () | none => False) ∧
      p.2.used = [rk] := by
  intro proto env₀ prog p hp
  have hdec : (replayP pqDist).aead.decrypt bv.keys.chain (Protocols.Models.PQXDHGen.bobAD bv) true =
      some () := rfl
  have henc : (replayP pqDist).aead.encrypt bv.keys.pqr (Protocols.Models.PQXDHGen.bobAD bv) () =
      pure true := rfl
  let impl := AKE.UAKE.oracleImpl
    (ProbCompLift.ofMonadLift (StateT (CodeShared (List U8)) ProbComp)) proto tk
  have hstepT : ∀ (sid : ℕ) (m : UMsg codeTypes Bool) (e : AKE.UAKE.Env proto)
      (st : CodeShared (List U8)),
      ((impl (Sum.inr (.stepT sid m))).run e).run st =
      ((AKE.UAKE.opImpl proto tk (.stepT sid m)).run e).run st := fun _ _ _ _ => rfl
  let tr₀' : AKE.UAKE.Transcript (UMsg codeTypes Bool) :=
    ⟨tr₀.entries ++ [⟨.initial w true, 0⟩, ⟨.confirmation true, 1⟩]⟩
  let env₁ : AKE.UAKE.Env proto :=
    ⟨2, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
      [⟨.done tk s () bv (some rk), tr₀', some bv.keys.root, false⟩,
        ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
  have hq1 : ((impl (Sum.inr (.stepT 0 (.initial w true)))).run env₀).run ⟨R₀, []⟩ =
      pure ((.inl (.confirmation true), env₁), ⟨R₀, [rk]⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get',
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₀, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, hdec, henc, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, set, MonadStateOf.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.run_bind, stateT_run_get', stateT_run_set',
      stateT_run_modifyGet', StateT.run_pure, pure_bind, bind_assoc, ↓reduceIte, Option.any_some,
      List.not_mem_nil, decide_false, Bool.false_eq_true, Option.toList_some, List.nil_append,
      List.set_cons_zero, Option.join_some, AKE.UAKE.recordOne, List.append_assoc,
      List.cons_append]
    rfl
  have hq2 : ((impl (Sum.inr (.stepT 1 (.initial w true)))).run env₁).run ⟨R₀, [rk]⟩ =
      pure ((.inr (), env₁), ⟨R₀, [rk]⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, env₁, List.getElem?_cons_succ, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, StateT.run_bind, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, ↓reduceIte, Option.any_some, List.mem_singleton, decide_true]
    rfl
  dsimp only [prog] at hp
  change p ∈ support (((simulateQ impl _).run env₀).run ⟨R₀, []⟩) at hp
  erw [prob_simQ_query_bind, hq1, pure_bind, prob_simQ_query_bind, hq2, pure_bind] at hp
  simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
    Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Under `storeHooks` for `.lastResort`, delivering an invalid ciphertext (`false`) to session `0`
rejects without writing `used`, so delivering the genuine ciphertext (`true`) immediately afterward
accepts, transitions session `0` to `.done`, and writes `[rk]` to `used`. -/
theorem bad_then_genuine_accepted (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (uk : AliceLT codeTypes Unit) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (w : Wire codeTypes)
    (bv : BView codeTypes) (rk : ReplayKey) (R₀ : List U8)
    (tr₀ : AKE.UAKE.Transcript (UMsg codeTypes Bool))
    (hbob : bobTry (codeOps (replayP pqDist).withCodeKeygen) prm tk s w = .ok (some bv))
    (hrk : replayKey w = some rk) :
    let proto := uakeSim prm (storeHooks (replayP pqDist) prm () false .lastResort)
    let env₀ : AKE.UAKE.Env proto :=
      ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.awaiting tk s (), tr₀, none, false⟩]⟩
    let impl := AKE.UAKE.oracleImpl
      (ProbCompLift.ofMonadLift (StateT (CodeShared (List U8)) ProbComp)) proto tk
    ∀ p₁ ∈ support (((impl (Sum.inr (.stepT 0 (.initial w false)))).run env₀).run ⟨R₀, []⟩),
      p₁.1.1 = .inr () ∧ p₁.2.used = [] ∧
      ∀ p₂ ∈ support (((impl (Sum.inr (.stepT 0 (.initial w true)))).run p₁.1.2).run p₁.2),
        p₂.1.1 = .inl (.confirmation true) ∧
        (match p₂.1.2.tSessions[0]? with
          | some t => (t.state matches .done _ _ _ _ _) | none => False) ∧
        p₂.2.used = [rk] := by
  intro proto env₀ impl p₁ hp₁
  have hdecF : (replayP pqDist).aead.decrypt bv.keys.chain (Protocols.Models.PQXDHGen.bobAD bv) false =
      none := rfl
  have hdecT : (replayP pqDist).aead.decrypt bv.keys.chain (Protocols.Models.PQXDHGen.bobAD bv) true =
      some () := rfl
  have henc : (replayP pqDist).aead.encrypt bv.keys.pqr (Protocols.Models.PQXDHGen.bobAD bv) () =
      pure true := rfl
  have hstepT : ∀ (sid : ℕ) (m : UMsg codeTypes Bool) (e : AKE.UAKE.Env proto)
      (st : CodeShared (List U8)),
      ((impl (Sum.inr (.stepT sid m))).run e).run st =
      ((AKE.UAKE.opImpl proto tk (.stepT sid m)).run e).run st := fun _ _ _ _ => rfl
  have hq1 : ((impl (Sum.inr (.stepT 0 (.initial w false)))).run env₀).run ⟨R₀, []⟩ =
      pure ((.inr (), env₀), ⟨R₀, []⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, env₀, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, hdecF, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, StateT.run_bind, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, ↓reduceIte, Option.any_some, List.not_mem_nil, decide_false,
      Bool.false_eq_true]
    rfl
  rw [hq1, MonadAttach.support_pure, Set.mem_singleton_iff] at hp₁
  subst hp₁
  refine ⟨rfl, rfl, fun p₂ hp₂ => ?_⟩
  let tr₀' : AKE.UAKE.Transcript (UMsg codeTypes Bool) :=
    ⟨tr₀.entries ++ [⟨.initial w true, 0⟩, ⟨.confirmation true, 1⟩]⟩
  let env₁ : AKE.UAKE.Env proto :=
    ⟨2, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
      [⟨.done tk s () bv (some rk), tr₀', some bv.keys.root, false⟩]⟩
  have hq2 : ((impl (Sum.inr (.stepT 0 (.initial w true)))).run env₀).run ⟨R₀, []⟩ =
      pure ((.inl (.confirmation true), env₁), ⟨R₀, [rk]⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get',
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₀, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, hdecT, henc, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, set, MonadStateOf.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.run_bind, stateT_run_get', stateT_run_set',
      stateT_run_modifyGet', StateT.run_pure, pure_bind, bind_assoc, ↓reduceIte, Option.any_some,
      List.not_mem_nil, decide_false, Bool.false_eq_true, Option.toList_some, List.nil_append,
      List.set_cons_zero, Option.join_some, AKE.UAKE.recordOne, List.append_assoc,
      List.cons_append]
    rfl
  dsimp only at hp₂
  rw [hq2, MonadAttach.support_pure, Set.mem_singleton_iff] at hp₂
  subst hp₂
  exact ⟨rfl, rfl, rfl⟩

/-- Without the replay store (`threadedHooks`), delivering the same valid initial message to
session `0` and then to session `1` accepts in both sessions. -/
theorem noStore_accepts_replay (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (uk : AliceLT codeTypes Unit) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (w : Wire codeTypes)
    (bv : BView codeTypes) (R₀ : List U8)
    (tr₀ tr₁ : AKE.UAKE.Transcript (UMsg codeTypes Bool))
    (hbob : bobTry (codeOps (replayP pqDist).withCodeKeygen) prm tk s w = .ok (some bv)) :
    let proto := uakeSim prm (threadedHooks (replayP pqDist) prm () false .lastResort)
    let env₀ : AKE.UAKE.Env proto :=
      ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
        [⟨.awaiting tk s (), tr₀, none, false⟩, ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
    let prog : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        ((UMsg codeTypes Bool ⊕ Unit) × (UMsg codeTypes Bool ⊕ Unit)) := do
      let a₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr (.stepT 0 (.initial w true))))
      let a₂ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr (.stepT 1 (.initial w true))))
      pure (a₁, a₂)
    ∀ p ∈ support (((simulateQ (AKE.UAKE.oracleImpl
        (ProbCompLift.ofMonadLift (StateT (List U8) ProbComp)) proto tk)
        prog).run env₀).run R₀),
      p.1.1 = (.inl (.confirmation true), .inl (.confirmation true)) ∧
      (match p.1.2.tSessions[0]? with | some t => (t.state matches .done _ _ _ _ _) | none => False) ∧
      (match p.1.2.tSessions[1]? with | some t => (t.state matches .done _ _ _ _ _) | none => False) := by
  intro proto env₀ prog p hp
  have hdec : (replayP pqDist).aead.decrypt bv.keys.chain (Protocols.Models.PQXDHGen.bobAD bv) true =
      some () := rfl
  have henc : (replayP pqDist).aead.encrypt bv.keys.pqr (Protocols.Models.PQXDHGen.bobAD bv) () =
      pure true := rfl
  let impl := AKE.UAKE.oracleImpl
    (ProbCompLift.ofMonadLift (StateT (List U8) ProbComp)) proto tk
  have hstepT : ∀ (sid : ℕ) (m : UMsg codeTypes Bool) (e : AKE.UAKE.Env proto)
      (st : List U8),
      ((impl (Sum.inr (.stepT sid m))).run e).run st =
      ((AKE.UAKE.opImpl proto tk (.stepT sid m)).run e).run st := fun _ _ _ _ => rfl
  let tr₀' : AKE.UAKE.Transcript (UMsg codeTypes Bool) :=
    ⟨tr₀.entries ++ [⟨.initial w true, 0⟩, ⟨.confirmation true, 1⟩]⟩
  let tr₁' : AKE.UAKE.Transcript (UMsg codeTypes Bool) :=
    ⟨tr₁.entries ++ [⟨.initial w true, 2⟩, ⟨.confirmation true, 3⟩]⟩
  let env₁ : AKE.UAKE.Env proto :=
    ⟨2, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
      [⟨.done tk s () bv (), tr₀', some bv.keys.root, false⟩,
        ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
  let env₂ : AKE.UAKE.Env proto :=
    ⟨4, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
      [⟨.done tk s () bv (), tr₀', some bv.keys.root, false⟩,
        ⟨.done tk s () bv (), tr₁', some bv.keys.root, false⟩]⟩
  have hq1 : ((impl (Sum.inr (.stepT 0 (.initial w true)))).run env₀).run R₀ =
      pure ((.inl (.confirmation true), env₁), R₀) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get',
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₀, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, threadedHooks]
    simp only [hbob, hdec, henc, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      set, MonadStateOf.set, stateT_run_set', StateT.run_bind, StateT.run_pure, pure_bind,
      bind_assoc, List.set_cons_zero, Option.join_some, AKE.UAKE.recordOne, List.append_assoc,
      List.cons_append, List.nil_append]
    rfl
  have hq2 : ((impl (Sum.inr (.stepT 1 (.initial w true)))).run env₁).run R₀ =
      pure ((.inl (.confirmation true), env₂), R₀) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get',
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₁, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, threadedHooks]
    simp only [hbob, hdec, henc, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      set, MonadStateOf.set, stateT_run_set', StateT.run_bind, StateT.run_pure, pure_bind,
      bind_assoc, List.set_cons_succ, List.set_cons_zero, Option.join_some, AKE.UAKE.recordOne,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  dsimp only [prog] at hp
  change p ∈ support (((simulateQ impl _).run env₀).run R₀) at hp
  erw [prob_simQ_query_bind, hq1, pure_bind, prob_simQ_query_bind, hq2, pure_bind] at hp
  simp only [simulateQ_pure, StateT.run_pure, MonadAttach.support_pure,
    Set.mem_singleton_iff] at hp
  subst hp
  exact ⟨rfl, rfl, rfl⟩

/-- Cross-stage replay rejection: accepting in session `0` during `challenge`, transitioning
`challengeDone := true` while preserving `used` (as in `finalizePartnered`), and replaying to
session `1` in `post` rejects with `.inr ()` and leaves session `1` in `.awaiting`. -/
theorem replay_cross_stage_rejected (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (uk : AliceLT codeTypes Unit) (tk : BobLT codeTypes)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes) (w : Wire codeTypes)
    (bv : BView codeTypes) (rk : ReplayKey) (R₀ : List U8)
    (tr₀ tr₁ : AKE.UAKE.Transcript (UMsg codeTypes Bool))
    (hbob : bobTry (codeOps (replayP pqDist).withCodeKeygen) prm tk s w = .ok (some bv))
    (hrk : replayKey w = some rk) :
    let proto := uakeSim prm (storeHooks (replayP pqDist) prm () false .lastResort)
    let env₀ : AKE.UAKE.Env proto :=
      ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
        [⟨.awaiting tk s (), tr₀, none, false⟩, ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
    let impl := AKE.UAKE.oracleImpl
      (ProbCompLift.ofMonadLift (StateT (CodeShared (List U8)) ProbComp)) proto tk
    ∀ p₁ ∈ support (((impl (Sum.inr (.stepT 0 (.initial w true)))).run env₀).run ⟨R₀, []⟩),
      let envPost : AKE.UAKE.Env proto := { p₁.1.2 with challengeDone := true }
      ∀ p₂ ∈ support (((impl (Sum.inr (.stepT 1 (.initial w true)))).run envPost).run p₁.2),
        p₂.1.1 = .inr () ∧
        (match p₂.1.2.tSessions[1]? with | some t => t.state = .awaiting tk s () | none => False) ∧
        p₂.2.used = [rk] := by
  intro proto env₀ impl p₁ hp₁ envPost p₂ hp₂
  have hdec : (replayP pqDist).aead.decrypt bv.keys.chain (Protocols.Models.PQXDHGen.bobAD bv) true =
      some () := rfl
  have henc : (replayP pqDist).aead.encrypt bv.keys.pqr (Protocols.Models.PQXDHGen.bobAD bv) () =
      pure true := rfl
  have hstepT : ∀ (sid : ℕ) (m : UMsg codeTypes Bool) (e : AKE.UAKE.Env proto)
      (st : CodeShared (List U8)),
      ((impl (Sum.inr (.stepT sid m))).run e).run st =
      ((AKE.UAKE.opImpl proto tk (.stepT sid m)).run e).run st := fun _ _ _ _ => rfl
  let tr₀' : AKE.UAKE.Transcript (UMsg codeTypes Bool) :=
    ⟨tr₀.entries ++ [⟨.initial w true, 0⟩, ⟨.confirmation true, 1⟩]⟩
  let env₁ : AKE.UAKE.Env proto :=
    ⟨2, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
      [⟨.done tk s () bv (some rk), tr₀', some bv.keys.root, false⟩,
        ⟨.awaiting tk s (), tr₁, none, false⟩]⟩
  have hq1 : ((impl (Sum.inr (.stepT 0 (.initial w true)))).run env₀).run ⟨R₀, []⟩ =
      pure ((.inl (.confirmation true), env₁), ⟨R₀, [rk]⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get',
      stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₀, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, hdec, henc, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, set, MonadStateOf.set, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.run_bind, stateT_run_get', stateT_run_set',
      stateT_run_modifyGet', StateT.run_pure, pure_bind, bind_assoc, ↓reduceIte, Option.any_some,
      List.not_mem_nil, decide_false, Bool.false_eq_true, Option.toList_some, List.nil_append,
      List.set_cons_zero, Option.join_some, AKE.UAKE.recordOne, List.append_assoc,
      List.cons_append]
    rfl
  rw [hq1, MonadAttach.support_pure, Set.mem_singleton_iff] at hp₁
  subst hp₁
  have hq2 : ((impl (Sum.inr (.stepT 1 (.initial w true)))).run envPost).run ⟨R₀, [rk]⟩ =
      pure ((.inr (), envPost), ⟨R₀, [rk]⟩) := by
    rw [hstepT]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, envPost, env₁, List.getElem?_cons_succ, List.getElem?_cons_zero]
    dsimp only [proto, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, storeHooks]
    simp only [hbob, hrk, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, StateT.run_bind, stateT_run_get', StateT.run_pure,
      pure_bind, bind_assoc, ↓reduceIte, Option.any_some, List.mem_singleton, decide_true]
    rfl
  dsimp only at hp₂
  rw [hq2, MonadAttach.support_pure, Set.mem_singleton_iff] at hp₂
  subst hp₂
  exact ⟨rfl, rfl, rfl⟩

/-! ## Shared Gate C honest-run helpers for Groups 3, 8 (part 2), and 9 -/

private theorem prEvent_liftM_bind_const {α β : Type} (mx : ProbComp α)
    (my : RustOracleComp unifSpec β) (q : β → Prop) :
    Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= fun _ => my}[q y] =
      Pr{let y ← my}[q y] := by
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    ExceptT.evalDist_eq_comap_ok, ExceptT.evalDist_eq_comap_ok]
  congr 2
  simp only [ExceptT.run_bind, ExceptT.run_liftM, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, pure_bind]
  exact OracleComp.evalDist_bind_const mx my.run

private theorem le_prEvent_liftM_bind {α β : Type} (mx : ProbComp α)
    (f : α → RustOracleComp unifSpec β) (q : β → Prop) (my : RustOracleComp unifSpec Bool)
    (h : ∀ a ∈ support mx, Pr{let b ← my}[b = true] ≤ Pr{let y ← f a}[q y]) :
    Pr{let b ← my}[b = true] ≤
      Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= f}[q y] := by
  rw [← prEvent_liftM_bind_const mx my (· = true)]
  exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun a ha =>
    h a (mem_support_of_mem_liftM ha)

private theorem prEvent_liftM_bind_mono {α β γ : Type} (mx : ProbComp α)
    (f : α → RustOracleComp unifSpec β) (g : α → RustOracleComp unifSpec γ)
    (p : β → Prop) (q : γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let x ← f a}[p x] ≤ Pr{let y ← g a}[q y]) :
    Pr{let x ← (liftM mx : RustOracleComp unifSpec α) >>= f}[p x] ≤
      Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= g}[q y] :=
  prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun a ha =>
    h a (mem_support_of_mem_liftM ha)

private theorem prEvent_liftM_bind_congr {α β : Type} (mx : ProbComp α)
    (f g : α → RustOracleComp unifSpec β) (q : β → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[q y] = Pr{let y ← g a}[q y]) :
    Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= f}[q y] =
      Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= g}[q y] :=
  le_antisymm
    (prEvent_liftM_bind_mono mx f g q q fun a ha => (h a ha).le)
    (prEvent_liftM_bind_mono mx g f q q fun a ha => (h a ha).ge)

private theorem prEvent_pure_decide_le_pure {β : Type} (P : Prop) [Decidable P]
    (y : β) (Q : β → Prop) (h : P → Q y) :
    Pr{let b ← (pure (decide P) : RustOracleComp unifSpec Bool)}[b = true] ≤
      Pr{let x ← (pure y : RustOracleComp unifSpec β)}[Q x] := by
  have hp : ∀ {γ : Type} (a : γ) (p : γ → Prop) [Decidable (p a)],
      Pr{let x ← (pure a : RustOracleComp unifSpec γ)}[p x] = if p a then 1 else 0 := by
    intro γ a p _
    let _ : MeasurableSpace γ := ⊤
    have : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete, ExceptT.evalDist_apply, ExceptT.run_pure, evalDist_pure,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hpa : p a
    · simp [hpa]
    · simp [hpa]
  classical
  rw [hp, hp]
  by_cases hP : P
  · simp [hP, h hP]
  · simp [hP]

private theorem prEvent_liftM_bind_const_le_pure {α β : Type} (mx : ProbComp α)
    (f : α → RustOracleComp unifSpec β) (q : β → Prop) (c : Prop) [Decidable c]
    (h : ∀ a ∈ support mx,
      Pr{let b ← (pure (decide c) : RustOracleComp unifSpec Bool)}[b = true] ≤
        Pr{let y ← f a}[q y]) :
    Pr{let b ← (pure (decide c) : RustOracleComp unifSpec Bool)}[b = true] ≤
      Pr{let y ← (liftM mx : RustOracleComp unifSpec α) >>= f}[q y] :=
  le_prEvent_liftM_bind mx f q (pure (decide c)) h

private theorem aliceStep_of_aliceSteps_some {Rand : Type} (E : EntryPoints Rand)
    (rng : rand.rng.Rng Rand) (crng : rand_core_1.CryptoRng Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (ikpA : Answer IdKeyPair) (stored : Answer (Option state.session.SessionRecord))
    (B : state.bundle.PreKeyBundle) (R : Rand) (a : AliceView Rand)
    (h : aliceSteps E rng crng addrA addrB trusted ikpA stored B R = .ok (some a)) :
    ∃ r', aliceStep E rng crng addrA addrB trusted ikpA stored B R = .ok (.ok a, r') := by
  unfold aliceSteps at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨⟨v, r'⟩, hstep, hv⟩ := h
  cases v with
  | error e => simp [Except.toOption, pure_tc_eq] at hv
  | ok a' =>
    simp [Except.toOption, pure_tc_eq] at hv
    subst hv
    exact ⟨r', hstep⟩

private theorem bobStep_of_bobSteps_some {Rand : Type} (E : EntryPoints Rand)
    (addrA addrB : libsignal_core.address.ProtocolAddress) (trusted : Answer Bool)
    (S : BobStores) (m : protocol.PreKeySignalMessage) (record : state.session.SessionRecord)
    (b : BobView) (h : bobSteps E addrA addrB trusted S m record = .ok (some b)) :
    ∃ rec', bobStep E addrA addrB trusted S m record = .ok (.ok (some b), rec') := by
  unfold bobSteps at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨⟨v, rec'⟩, hstep, hv⟩ := h
  cases v with
  | error e => simp [Except.toOption, pure_tc_eq] at hv
  | ok opt =>
    cases opt with
    | none => simp [Except.toOption, pure_tc_eq] at hv
    | some b' =>
      simp [Except.toOption, pure_tc_eq] at hv
      subst hv
      exact ⟨rec', hstep⟩

private theorem result_ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = Result.ok b) :
    a = b :=
  congrArg (fun r => returnedOr r a) h

private theorem model_aliceStep_params {t : Types} (o : Ops t) (a b : t.Addr)
    (ik : EC t) (B : Bundle t) (ek : EC t) (enc : Ans t (t.Bytes × t.CT)) (av : AView t)
    (h : (Protocols.Models.PQXDHGen.aliceStep o a b (.ok true) (.ok ik) (.ok none) B (.ok ek) enc).1 =
      .ok av) :
    av.params.identity = ik ∧ av.params.base = ek ∧ av.params.remote = B.identity ∧
    av.params.signed = B.signed ∧ av.params.one = B.one ∧ av.params.ratchet = B.signed ∧
    av.params.kyber = B.kyber ∧
    ∃ km, (Protocols.Models.PQXDHGen.aliceCore o av.params enc).1 = .ok (av.keys, av.ct, km) := by
  by_cases h₁ : o.verify B.identity (o.encodeEC B.signed) B.signedSig = true
  swap
  · simp only [ExceptT.stM_eq, Protocols.Models.PQXDHGen.aliceStep,
      liftExcept, h₁, Bool.false_eq_true, ↓reduceIte,
      bind_pure_comp, ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h
    cases h
  by_cases h₂ : o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true
  swap
  · simp only [ExceptT.stM_eq, Protocols.Models.PQXDHGen.aliceStep,
      liftExcept, h₁, ↓reduceIte, h₂, Bool.false_eq_true,
      bind_pure_comp, ExceptT.map_mk, pure_bind, ExceptT.bind_throw, ExceptT.run_throw] at h
    cases h
  rcases hacc : o.account ik.1 a B.identity b with e | self
  · simp only [ExceptT.stM_eq, Protocols.Models.PQXDHGen.aliceStep,
      liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
      ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h
    cases h
  simp only [ExceptT.stM_eq, Protocols.Models.PQXDHGen.aliceStep,
    liftExcept, h₁, ↓reduceIte, h₂, bind_pure_comp,
    ExceptT.map_mk, pure_bind, hacc, ExceptT.bind_throw] at h
  generalize hx : Protocols.Models.PQXDHGen.aliceCore o _ enc = x at h
  obtain ⟨r, st⟩ := x
  rcases r with e | ⟨keys, ct, km⟩
  · cases h
  · injection h with h'
    subst h'
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, km, by rw [hx]⟩

private theorem mk_bind_ok_fix {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (a : α) (r' : σ) (h : f r = (.ok a, r')) :
    (ExceptT.mk f >>= k).run r = (k a).run r' := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

private theorem mk_bind_error_fix {σ ε α β : Type} (f : σ → Except ε α × σ)
    (k : α → ExceptT ε (StateM σ) β) (r : σ) (e : ε) (r' : σ) (h : f r = (.error e, r')) :
    (ExceptT.mk f >>= k).run r = (.error e, r') := by
  simp only [ExceptT.run_bind, ExceptT.run_mk]
  change StateT.bind (σ := σ) (m := Id) (α := Except ε α) f _ r = _
  simp only [StateT.bind, h]
  rfl

private theorem liftExcept_ok_fix {σ ε α : Type} (a : α) :
    (liftExcept (.ok a : Except ε α) : ExceptT ε (StateM σ) α) = pure a := rfl

private theorem set_bind_run_fix {σ ε β : Type} (s s' : σ)
    (k : Unit → ExceptT ε (StateM σ) β) :
    ((set s' : ExceptT ε (StateM σ) Unit) >>= k).run s = (k ()).run s' := rfl

private theorem run_liftExcept_bind_fix {σ ε α β : Type} (x : Except ε α)
    (k : α → ExceptT ε (StateM σ) β) (K : α → Except ε β) (r : σ)
    (hk : ∀ a, (k a).run r = (K a, r)) :
    (liftExcept x >>= k).run r = (x >>= K, r) := by
  cases x with
  | error e => rfl
  | ok a => rw [liftExcept_ok_fix, pure_bind, hk]; rfl

private theorem run_mapM_liftExcept_fix {σ ε α β γ : Type} (f : α → Except ε β) (o : Option α)
    (k : Option β → ExceptT ε (StateM σ) γ) (K : Option β → Except ε γ) (r : σ)
    (hk : ∀ a, (k a).run r = (K a, r)) :
    (o.mapM (fun i => liftExcept (f i)) >>= k).run r = (o.mapM f >>= K, r) := by
  cases o with
  | none => simp only [Option.mapM_none, pure_bind, hk]
  | some i =>
    cases h : f i with
    | error e => simp [Option.mapM_some, h]; rfl
    | ok b => simp [Option.mapM_some, h, liftExcept_ok_fix, hk]

private theorem model_bobStep_params {t : Types} (o : Ops t) (a b : t.Addr)
    (s : Protocols.Models.PQXDHGen.Stores t) (m : Wire t) (r : t.Record) (bv : BView t)
    (ik : EC t) (sp : EC t) (kp : PQ t) (op : Option (EC t)) (kid : t.Id) (ct : t.CT)
    (hi : s.identity = .ok ik) (hsp : s.signed m.signedId = .ok sp)
    (hpay : m.payload = some (kid, ct)) (hkp : s.kyber kid = .ok kp)
    (hop : m.oneId.mapM s.one = .ok op)
    (h : (Protocols.Models.PQXDHGen.bobStep o a b (.ok true) s m r).1 = .ok (some bv)) :
    bv.params.identity = ik ∧ bv.params.signed = sp ∧ bv.params.one = op ∧
    bv.params.kyber = kp ∧ bv.params.remote = m.identity ∧ bv.params.base = m.base ∧
    bv.params.ct = ct ∧
    ∃ km, Protocols.Models.PQXDHGen.bobCore o bv.params = .ok (bv.keys, km) := by
  have hE : Protocols.Models.PQXDHGen.bobStep o a b (.ok true) s m r =
      match o.reuse m r with
      | (.error e, r') => (.error e, r')
      | (.ok true, r') => (.ok none, r')
      | (.ok false, r') =>
        (if o.preKyber m.version then .error o.oldVersion else
          (do
            let sp' ← s.signed m.signedId
            let kid' ← Protocols.Models.PQXDHGen.orError o.missingKyberId (m.payload.map Prod.fst)
            let kp' ← s.kyber kid'
            let ct' ← Protocols.Models.PQXDHGen.orError o.missingCiphertext (m.payload.map Prod.snd)
            let op' ← m.oneId.mapM s.one
            let ik' ← s.identity
            let self ← o.account ik'.1 b m.identity a
            let p : Protocols.Models.PQXDHGen.BParams t :=
              ⟨ik', sp', op', kp', m.identity, m.base, ct', self⟩
            let (keys, _) ← Protocols.Models.PQXDHGen.bobCore o p
            pure (some ⟨p, keys⟩) : Except t.Err (Option (BView t))), r') := by
    rcases hr : o.reuse m r with ⟨e | _ | _, r'⟩
    · unfold Protocols.Models.PQXDHGen.bobStep
      simp only [liftExcept_ok_fix, pure_bind, ite_true]
      exact mk_bind_error_fix _ _ _ _ _ hr
    · unfold Protocols.Models.PQXDHGen.bobStep
      simp only [liftExcept_ok_fix, pure_bind, ite_true]
      rw [mk_bind_ok_fix _ _ _ _ _ hr]
      simp only [Bool.false_eq_true, ite_false]
      cases o.preKyber m.version
      · simp only [Bool.false_eq_true, ite_false]
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_mapM_liftExcept_fix _ _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        refine run_liftExcept_bind_fix _ _ _ _ (fun _ => ?_)
        rfl
      · rfl
    · unfold Protocols.Models.PQXDHGen.bobStep
      simp only [liftExcept_ok_fix, pure_bind, ite_true]
      rw [mk_bind_ok_fix _ _ _ _ _ hr]
      rfl
  rw [hE] at h
  rcases hr : o.reuse m r with ⟨e | ru, r'⟩
  · simp [hr] at h
  · cases ru with
    | true => simp [hr] at h
    | false =>
      simp only [hr] at h
      by_cases hv : o.preKyber m.version = true
      · simp [hv] at h
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, hsp, hpay, Option.map_some,
          Protocols.Models.PQXDHGen.orError, hkp, hop, hi, Except.bind_ok] at h
        rcases ha : o.account ik.1 b m.identity a with e | self
        · simp [ha] at h
        · simp only [ha, Except.bind_ok] at h
          rcases hc : Protocols.Models.PQXDHGen.bobCore o
            ⟨ik, sp, op, kp, m.identity, m.base, ct, self⟩ with e | ⟨keys, km⟩
          · simp [hc] at h
          · simp only [hc, Except.bind_ok, Except.pure_apply, Except.ok.injEq,
              Option.some.injEq] at h
            subst h
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, km, hc⟩

private theorem aliceCore_km_eq_bobCore_km {C : Type}
    (ae : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (ikA ikB spk ekA : ECKeyPair) (opk : Option ECKeyPair) (pq : PQKeyPair)
    (ss ss' ct : Slice U8) (selfA selfB : Bool)
    (hikA : ECKeyPairValid ikA) (hikB : ECKeyPairValid ikB)
    (hspk : ECKeyPairValid spk) (hekA : ECKeyPairValid ekA)
    (hopk : ∀ k ∈ opk, ECKeyPairValid k)
    (hdec : kem.KeySecret.decapsulate pq.secret_key ct = .ok (.Ok ss'))
    (hss : ss' = ss)
    (keysA keysB : Keys codeTypes) (ct' : Slice U8)
    (kmA kmB : Protocols.Models.PQXDHGen.KM codeTypes)
    (pA : Protocols.Models.PQXDHGen.AParams codeTypes)
    (pB : Protocols.Models.PQXDHGen.BParams codeTypes)
    (hpA : pA = ⟨ecRep ikA, ecRep ekA, ikB.public_key, spk.public_key,
      opk.map (·.public_key), spk.public_key, pq.public_key, selfA⟩)
    (hpB : pB = ⟨ecRep ikB, ecRep spk, opk.map ecRep, pqRep pq,
      ikA.public_key, ekA.public_key, ct, selfB⟩)
    (hA : (Protocols.Models.PQXDHGen.aliceCore (codeOps (compP ae pqDist).withCodeKeygen) pA
      (.ok (ss, ct))).1 = .ok (keysA, ct', kmA))
    (hB : Protocols.Models.PQXDHGen.bobCore (codeOps (compP ae pqDist).withCodeKeygen) pB =
      .ok (keysB, kmB)) :
    kmA = kmB := by
  subst hpA hpB hss
  let o := codeOps (compP ae pqDist).withCodeKeygen
  have hSymm := Copy.code_agreeSymm_of_agreement (compP ae pqDist).withCodeKeygen
    (agreementDerived_of_contracts hX hXA)
  obtain ⟨d1, -, hd1A, hd1B⟩ := hSymm (ecRep ikA) (ecRep spk) hikA hspk
  obtain ⟨d2, -, hd2A, hd2B⟩ := hSymm (ecRep ekA) (ecRep ikB) hekA hikB
  obtain ⟨d3, -, hd3A, hd3B⟩ := hSymm (ecRep ekA) (ecRep spk) hekA hspk
  dsimp only [ecRep] at hd1A hd1B hd2A hd2B hd3A hd3B
  have hdecO : (codeOps (compP ae pqDist).withCodeKeygen).decaps pq.secret_key ct = .ok ss' := by
    change Protocols.PQXDH.returnedOr (answerExcept <$> kem.KeySecret.decapsulate pq.secret_key ct) _ = _
    rw [hdec]
    have hmap : (answerExcept <$> (Result.ok (.Ok ss') : Result (Answer (Slice U8)))) =
        Result.ok (.ok ss') := by
      rw [← bind_pure_comp, bind_tc_eq, Aeneas.Std.bind_ok, pure_tc_eq]
      rfl
    rw [hmap]
    rfl
  have hcan : (codeOps (compP ae pqDist).withCodeKeygen).canonical ekA.public_key = true := by
    by_contra hnc
    simp only [Protocols.Models.PQXDHGen.bobCore, hnc, Bool.false_eq_true, ↓reduceIte,
      throw, throwThe, MonadExceptOf.throw] at hB
    change Except.error _ = _ at hB
    cases hB
  cases opk with
  | none =>
    have hA' : (Protocols.Models.PQXDHGen.aliceCore o
        ⟨ecRep ikA, ecRep ekA, ikB.public_key, spk.public_key, none, spk.public_key,
          pq.public_key, selfA⟩ (.ok (ss', ct))).1 =
        (o.derive d1 d2 d3 none ss').bind fun keys => .ok (keys, ct, (d1, d2, d3, none, ss')) := by
      unfold Protocols.Models.PQXDHGen.aliceCore
      dsimp only [o, ecRep]
      simp only [hd1A, hd2A, hd3A, Option.mapM_none, liftExcept_ok_fix, pure_bind]
      cases hder : (codeOps (compP ae pqDist).withCodeKeygen).derive d1 d2 d3 none ss' <;> rfl
    change (Protocols.Models.PQXDHGen.aliceCore o
        ⟨ecRep ikA, ecRep ekA, ikB.public_key, spk.public_key, none, spk.public_key,
          pq.public_key, selfA⟩ (.ok (ss', ct))).1 = .ok (keysA, ct', kmA) at hA
    rw [hA'] at hA
    dsimp only [o] at hA
    cases hdA : (codeOps (compP ae pqDist).withCodeKeygen).derive d1 d2 d3 none ss' with
    | error e =>
      rw [hdA] at hA
      cases hA
    | ok kA =>
      rw [hdA] at hA
      change Except.ok (kA, ct, (d1, d2, d3, none, ss')) = Except.ok (keysA, ct', kmA) at hA
      injection hA with hA'
      have hkmA : (d1, d2, d3, none, ss') = kmA := congrArg (fun p => p.2.2) hA'
      rw [← hkmA]
      unfold Protocols.Models.PQXDHGen.bobCore at hB
      dsimp only [ecRep, pqRep, Option.map, Option.mapM] at hB
      rw [if_pos hcan] at hB
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hd1B, hd2B, hd3B, hdecO, hdA] at hB
      injection hB with hB'
      exact congrArg Prod.snd hB'
  | some k =>
    obtain ⟨d4, -, hd4A, hd4B⟩ := hSymm (ecRep ekA) (ecRep k) hekA (hopk k (by simp))
    dsimp only [ecRep] at hd4A hd4B
    have hA' : (Protocols.Models.PQXDHGen.aliceCore o
        ⟨ecRep ikA, ecRep ekA, ikB.public_key, spk.public_key, some k.public_key, spk.public_key,
          pq.public_key, selfA⟩ (.ok (ss', ct))).1 =
        (o.derive d1 d2 d3 (some d4) ss').bind fun keys =>
          .ok (keys, ct, (d1, d2, d3, some d4, ss')) := by
      unfold Protocols.Models.PQXDHGen.aliceCore
      dsimp only [o, ecRep]
      simp only [hd1A, hd2A, hd3A, liftExcept_ok_fix, pure_bind]
      have hmap4 : Option.mapM
          (fun x => (liftExcept ((codeOps (compP ae pqDist).withCodeKeygen).agree ekA.private_key x) :
            ExceptT codeTypes.Err (StateM Protocols.Models.PQXDHGen.AliceExit) codeTypes.Bytes))
          (some k.public_key) = pure (some d4) := by
        dsimp only [Option.mapM]
        rw [hd4A]
        rfl
      rw [hmap4, pure_bind]
      cases hder : (codeOps (compP ae pqDist).withCodeKeygen).derive d1 d2 d3 (some d4) ss' <;> rfl
    change (Protocols.Models.PQXDHGen.aliceCore o
        ⟨ecRep ikA, ecRep ekA, ikB.public_key, spk.public_key, some k.public_key, spk.public_key,
          pq.public_key, selfA⟩ (.ok (ss', ct))).1 = .ok (keysA, ct', kmA) at hA
    rw [hA'] at hA
    dsimp only [o] at hA
    cases hdA : (codeOps (compP ae pqDist).withCodeKeygen).derive d1 d2 d3 (some d4) ss' with
    | error e =>
      rw [hdA] at hA
      cases hA
    | ok kA =>
      rw [hdA] at hA
      change Except.ok (kA, ct, (d1, d2, d3, some d4, ss')) = Except.ok (keysA, ct', kmA) at hA
      injection hA with hA'
      have hkmA : (d1, d2, d3, some d4, ss') = kmA := congrArg (fun p => p.2.2) hA'
      rw [← hkmA]
      unfold Protocols.Models.PQXDHGen.bobCore at hB
      dsimp only [ecRep, pqRep, Option.map, Option.mapM] at hB
      rw [if_pos hcan] at hB
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
        hd1B, hd2B, hd3B, hd4B, hdecO, hdA] at hB
      injection hB with hB'
      exact congrArg Prod.snd hB'

private theorem returnedOr_answerExcept_map_ok {α : Type} {x : Result (Answer α)} {a : α}
    (fb : Except error.SignalProtocolError α) (h : x = .ok (.Ok a)) :
    returnedOr (answerExcept <$> x) fb = .ok a := by
  rw [h]
  have hm : (answerExcept <$> (Result.ok (.Ok a) : Result (Answer α))) = Result.ok (.ok a) := by
    rw [← bind_pure_comp, bind_tc_eq, Aeneas.Std.bind_ok, pure_tc_eq]
    rfl
  rw [hm]
  rfl

open Classical in
/-- Shared per-draw Gate C witness: for any honest EC/PQ/signature draw and Alice generator state
`R₀`, produces the extracted prekey records, successful `aliceStep` and `bobStep` views, the model
`bobTry` witness, the `replayKey`, and `aliceSid = bobSid` whenever Kyber decapsulation recovers
the encapsulated secret. -/
private theorem honest_code_draw_ok {C : Type}
    (ae : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (ikA ikB spk : ECKeyPair) (opk : Option ECKeyPair) (pq : PQKeyPair)
    (σ₁ σ₂ : Slice U8) (lr : Option (PQ codeTypes × Ans codeTypes (Slice U8)))
    (R₀ : List U8)
    (hikA : ECKeyPairValid ikA) (hikB : ECKeyPairValid ikB)
    (hspk : ECKeyPairValid spk) (hspkC : ECKeyPairClamped spk)
    (hopk : ∀ k ∈ opk, ECKeyPairValid k) (hopkC : ∀ k ∈ opk, ECKeyPairClamped k)
    (hpq : PQKeyPairShape pq)
    (hσ₁ : ∃ (s : Slice U8) (r r' : List U8),
      libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : List U8),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₂, r')) :
    let P := compP ae pqDist
    let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
    let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, lr⟩
    let s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes := ⟨opk.map ecRep, pqRep pq, σ₂⟩
    let B : Bundle codeTypes := bundleOf prm tk σ₁ s
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord)
      (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord)
      (a : AliceView (List U8)) (b : BobView) (ss ss' : Slice U8)
      (rec' : state.session.SessionRecord),
      state.signed_prekey.GenericSignedPreKey.new.default state.signedRecordInst
        (prm.idEC tk.spk.1) cc.tsS ⟨tk.spk.1, tk.spk.2⟩ σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default state.kyberRecordInst
        (prm.idPQ s.pq.1) cc.tsK ⟨s.pq.1, s.pq.2⟩ s.pqSig = .ok kpr ∧
      (match s.opk with
       | none => Result.ok none
       | some k => some <$> state.prekey.PreKeyRecord.new (prm.idEC k.1) ⟨k.1, k.2⟩) = .ok opr ∧
      FitsInMemoryCode (C := C) (.bundle B) ∧
      Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
        (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
        (.Ok none) (bundleFrom cc B) R₀ = .ok (.ok a, a.r') ∧
      curve.KeyPair.generate bufRng bufCryptoRng R₀ = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate bufCryptoRng pq.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pq.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints (List U8)) prm.a prm.b
        (.Ok true) (codeStores prm tk s (spr, kpr, opr))
        (wireFrom (wireOf prm B (aliceRep a))) (codeOps P.withCodeKeygen).fresh =
        .ok (.ok (some b), rec') ∧
      bobTry (codeOps P.withCodeKeygen) prm tk s (wireOf prm B (aliceRep a)) =
        .ok (some (bobRep b)) ∧
      replayKey (wireOf prm B (aliceRep a)) =
        some (prm.idPQ pq.public_key, prm.idEC spk.public_key, a.ekA.public_key) ∧
      (ss' = ss →
        ∃ sid,
          Protocols.Models.PQXDHGen.UAKE.aliceSid (codeOps P.withCodeKeygen)
            (.done uk (aliceRep a) (codeEncaps bufCryptoRng B.kyber a.r₁).1 ()) = some sid ∧
          Protocols.Models.PQXDHGen.UAKE.bobSid (codeOps P.withCodeKeygen)
            (.done tk s () (bobRep b) ()) = some sid) := by
  intro P uk tk s B
  let c : CallerInputs :=
    { ikA := ikA
      ikB := ikB
      spkB := spk
      opkB := opk
      addrA := prm.a
      addrB := prm.b
      registrationIdA := prm.tail.1
      registrationIdB := cc.regIdB
      deviceIdB := cc.deviceIdB
      signedPreKeyId := prm.idEC spk.public_key
      kyberPreKeyId := prm.idPQ pq.public_key
      preKeyId := (opk.map fun k => prm.idEC k.public_key).getD 0#u32
      messageVersion := prm.version
      signalMessage := prm.tail.2.1
      serialized := prm.tail.2.2 }
  have hBfrom : bundleFrom cc B = honestBundle c pq σ₁ σ₂ := by
    cases opk <;> rfl
  have hBrep : bundleRep (honestBundle c pq σ₁ σ₂) = B := by
    rw [← hBfrom]
    exact bundleRep_bundleFrom cc B
  have hBfit : FitsInMemoryCode (C := C) (.bundle B) := by
    show pq.public_key.key_data.data.length < Usize.max
    rw [hpq.2.2.1]
    exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
      (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
  obtain ⟨spr, kpr, opr, hnewS, hnewK, hnewO, hDS, hDK, hDO⟩ :=
    honestRecordWitness c cc.tsS cc.tsK pq σ₁ σ₂ hspkC hopkC hpq
  obtain ⟨a, fresh, b, ss, ss', spr', kpr', opr', hnewS', hnewK', hnewO',
      hAsteps, hgen, henc, hdec, hfresh, hBsteps, -, -⟩ :=
    callerSteps_joint_ok (agreementDerived_of_contracts hX hXA) (derivedCanonical_of_contracts hX)
      (kyberEncapsBackend_of_libcrux hPkFrom hEncL hCtRef)
      (kyberDecaps_of_libcrux hSkFrom hCtFrom hDecL) hS.signVerify
      (generateTotal_of_contracts hX) H hH bufRng bufCryptoRng (fun _ => True)
      rngTotal_buf rngTotal_buf c cc.tsS cc.tsK pq σ₁ σ₂ R₀
      hikA hikB hspk hopk hspkC hopkC hpq hσ₁ hσ₂ hver trivial
      (isSameAccount_returns hUuid _ _ _ _ hAddr.1 hAddr.2)
      (isSameAccount_returns hUuid _ _ _ _ hAddr.2 hAddr.1)
  have hspr_eq : spr' = spr := by simpa using hnewS'.symm.trans hnewS
  have hkpr_eq : kpr' = kpr := by simpa using hnewK'.symm.trans hnewK
  have hopr_eq : opr' = opr := by simpa using hnewO'.symm.trans hnewO
  subst spr' kpr' opr'
  have hO_match : (match s.opk with
      | none => Result.ok none
      | some k => some <$> state.prekey.PreKeyRecord.new (prm.idEC k.1) ⟨k.1, k.2⟩) = .ok opr := by
    cases opk with
    | none =>
      simp only [s, c, Option.mapM, Option.map_none, pure_tc_eq] at hnewO ⊢
      exact hnewO
    | some k =>
      simp only [s, c, ecRep, Option.mapM, Option.map_some, Option.getD_some] at hnewO ⊢
      exact hnewO
  obtain ⟨sA, hAstep⟩ := aliceStep_of_aliceSteps_some _ _ _ _ _ _ _ _ _ _ a hAsteps
  have hAref := aliceStep_refines P.withCodeKeygen prm.a prm.b (.Ok true)
    (.Ok (identityKeyPairOf ikA)) (.Ok none) (honestBundle c pq σ₁ σ₂) R₀
  have hAext := hAref.1 _ hAstep
  obtain ⟨hekA_eq, -, hr'_eq⟩ := hAref.2 a sA hAstep
  subst hr'_eq
  have hcg : codeGenerate bufRng bufCryptoRng R₀ = (.ok (ecRep a.ekA), a.r₁) := by
    unfold codeGenerate
    exact Copy.returnedOr_of_eq_ok (by rw [hgen]; simp [Aeneas.Std.bind_ok, pure_tc_eq])
  have hce : codeEncaps bufCryptoRng pq.public_key a.r₁ =
      (.ok (ss, a.agreement.kyber_ciphertext), a.r') := by
    unfold codeEncaps
    exact Copy.returnedOr_of_eq_ok (by rw [henc]; simp [Aeneas.Std.bind_ok, pure_tc_eq, answerExcept])
  have hz1 : (codeAliceDraw P.withCodeKeygen pq.public_key R₀).1 = .ok (ecRep a.ekA) := by
    simp [codeAliceDraw, P, compP, bufParams, Params.withCodeKeygen, hcg]
  have hz2 : (codeAliceDraw P.withCodeKeygen pq.public_key R₀).2 =
      .ok (ss, a.agreement.kyber_ciphertext) := by
    simp [codeAliceDraw, P, compP, bufParams, Params.withCodeKeygen, hcg, hce]
  have hAmodel : (Protocols.Models.PQXDHGen.aliceStep (codeOps P.withCodeKeygen) prm.a prm.b
      (.ok true) (.ok (ecRep ikA)) (.ok none) B (.ok (ecRep a.ekA))
      (.ok (ss, a.agreement.kyber_ciphertext))).1 = .ok (aliceRep a) := by
    have h1 : (Except.map aliceRep (.ok a : Except error.SignalProtocolError (AliceView (List U8)))) =
        (Protocols.Models.PQXDHGen.aliceStep (codeOps P.withCodeKeygen) prm.a prm.b
          (answerExcept (.Ok true)) ((answerExcept (.Ok (identityKeyPairOf ikA))).map idRep)
          (answerExcept (.Ok none)) (bundleRep (honestBundle c pq σ₁ σ₂))
          (codeAliceDraw P.withCodeKeygen (honestBundle c pq σ₁ σ₂).kyber_pre_key.public_key R₀).1
          (codeAliceDraw P.withCodeKeygen (honestBundle c pq σ₁ σ₂).kyber_pre_key.public_key R₀).2).1 :=
      hAext.1
    have hpk : (honestBundle c pq σ₁ σ₂).kyber_pre_key.public_key = pq.public_key := rfl
    rw [hBrep, hpk, hz1, hz2] at h1
    dsimp only [answerExcept, Except.map, idRep, identityKeyOf, ecRep] at h1
    exact h1.symm
  obtain ⟨hpA_id, hpA_base, hpA_rem, hpA_spk, hpA_one, hpA_rat, hpA_kyb, kmA, hAcore⟩ :=
    model_aliceStep_params (codeOps P.withCodeKeygen) prm.a prm.b (ecRep ikA) B (ecRep a.ekA)
      (.ok (ss, a.agreement.kyber_ciphertext)) (aliceRep a) hAmodel
  have hwire : wireFrom (wireOf prm B (aliceRep a)) =
      honestMessage c (honestBundle c pq σ₁ σ₂) a.ekA a.agreement.kyber_ciphertext := by
    have hbase : (aliceRep a).params.base.1 = a.ekA.public_key := by rw [hpA_base]; rfl
    have hid : (aliceRep a).params.identity.1 = ikA.public_key := by rw [hpA_id]; rfl
    have hct : (aliceRep a).ct = a.agreement.kyber_ciphertext := rfl
    cases opk <;>
      (dsimp only [wireFrom, wireOf, honestMessage, honestBundle, B, bundleOf, s, tk, c,
        identityKeyOf, ecRep, pqRep]; rw [hbase, hid, hct]; rfl)
  have hstores : codeStores prm tk s (spr, kpr, opr) =
      honestBobStores c (honestBundle c pq σ₁ σ₂) spr kpr opr := by
    cases opk with
    | none =>
      cases opr with
      | none =>
        dsimp only [codeStores, honestBobStores, honestBundle, tk, s, c, ecRep, pqRep]
        congr 1
        · funext i; by_cases hi : i = prm.idEC spk.public_key <;> simp [hi]
        · funext i; by_cases hi : i = prm.idPQ pq.public_key <;> simp [hi]
      | some _ => exact absurd hDO (by simp)
    | some k =>
      cases opr with
      | none => exact absurd hDO (by simp)
      | some r =>
        dsimp only [codeStores, honestBobStores, honestBundle, tk, s, c, ecRep, pqRep,
          Option.map_some, Option.getD_some]
        congr 1
        · funext i; by_cases hi : i = prm.idEC spk.public_key <;> simp [hi]
        · funext i; by_cases hi : i = prm.idPQ pq.public_key <;> simp [hi]
        · funext i
          dsimp only [ecRep, Option.map, Option.getD]
          by_cases h1 : i = prm.idEC k.public_key
          · erw [if_pos h1]; erw [if_pos h1.symm]
          · erw [if_neg h1]; erw [if_neg (Ne.symm h1)]
  have hfresh_eq : (codeOps P.withCodeKeygen).fresh = fresh := by
    have hnf : state.session.SessionRecord.new_fresh = .ok (codeOps P.withCodeKeygen).fresh := rfl
    exact result_ok_inj (hnf.symm.trans hfresh)
  obtain ⟨rec', hBstep⟩ := bobStep_of_bobSteps_some _ _ _ _ _ _ _ b hBsteps
  have hBstep' : Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints (List U8)) prm.a prm.b
      (.Ok true) (codeStores prm tk s (spr, kpr, opr))
      (wireFrom (wireOf prm B (aliceRep a))) (codeOps P.withCodeKeygen).fresh =
      .ok (.ok (some b), rec') := by
    rw [hstores, hwire, hfresh_eq]
    exact hBstep
  have hSrep : storesRep (codeStores prm tk s (spr, kpr, opr)) =
      storesOf (codeOps P.withCodeKeygen) prm tk s := by
    dsimp only [storesRep, storesOf, codeStores]
    congr 1
    · funext i
      by_cases h1 : i = prm.idEC tk.spk.1
      · erw [if_pos h1]; erw [if_pos h1]
        change Except.map ecRep (returnedOr (answerExcept <$> _) _) = Except.ok tk.spk
        erw [returnedOr_answerExcept_map_ok _ hDS]; rfl
      · erw [if_neg h1]; erw [if_neg h1]; rfl
    · funext i
      by_cases h1 : i = prm.idPQ s.pq.1
      · erw [if_pos h1]; erw [if_pos h1]
        change Except.map pqRep (returnedOr (answerExcept <$> _) _) = Except.ok s.pq
        erw [returnedOr_answerExcept_map_ok _ hDK]; rfl
      · erw [if_neg h1]; erw [if_neg h1]; rfl
    · funext i
      cases opk with
      | none =>
        cases opr with
        | none => rfl
        | some _ => exact absurd hDO (by simp)
      | some k =>
        cases opr with
        | none => exact absurd hDO (by simp)
        | some r =>
          change (Except.map ecRep do
              let r' ← answerExcept (if i = prm.idEC k.public_key then core.result.Result.Ok r
                else core.result.Result.Err error.SignalProtocolError.InvalidPreKeyId)
              returnedOr (answerExcept <$> state.prekey.PreKeyRecord.key_pair r')
                (.error .InvalidKeyAgreement)) =
            (if i = prm.idEC k.public_key then Except.ok (ecRep k)
              else Except.error (codeOps P.withCodeKeygen).unknownOne)
          split_ifs with h1
          · change Except.map ecRep (returnedOr (answerExcept <$> _) _) = Except.ok (ecRep k)
            rw [returnedOr_answerExcept_map_ok _ hDO]; rfl
          · rfl
  have hwireRep : wireRep (wireFrom (wireOf prm B (aliceRep a))) = wireOf prm B (aliceRep a) :=
    wireRep_wireFrom _
  have hBtry : bobTry (codeOps P.withCodeKeygen) prm tk s (wireOf prm B (aliceRep a)) =
      .ok (some (bobRep b)) := by
    have hBref := bobStep_refines P.withCodeKeygen prm.a prm.b (.Ok true)
      (codeStores prm tk s (spr, kpr, opr)) (wireFrom (wireOf prm B (aliceRep a)))
      (codeOps P.withCodeKeygen).fresh _ hBstep'
    have h1 := congrArg Prod.fst hBref
    rw [hSrep, hwireRep] at h1
    exact h1.symm
  have hrk : replayKey (wireOf prm B (aliceRep a)) =
      some (prm.idPQ pq.public_key, prm.idEC spk.public_key, a.ekA.public_key) := by
    have hbase : (aliceRep a).params.base.1 = a.ekA.public_key := by rw [hpA_base]; rfl
    dsimp only [replayKey, wireOf, B, bundleOf, s, tk, ecRep, pqRep]
    rw [hbase]
    rfl
  refine ⟨spr, kpr, opr, a, b, ss, ss', rec', hnewS, hnewK, hO_match, hBfit, ?_, hgen, henc, hdec,
    hBstep', hBtry, hrk, ?_⟩
  · have hdec_id : decide (B.identity = uk.pin) = true := decide_eq_true_eq.mpr rfl
    rw [hdec_id, hBfrom]
    exact hAstep
  · intro hss
    have hekA_valid : ECKeyPairValid a.ekA := by
      have hG := generateTotal_of_contracts hX bufRng bufCryptoRng (fun _ => True)
        rngTotal_buf rngTotal_buf R₀ trivial
      rw [hgen, WP.spec_ok] at hG
      exact hG.1
    have hS_id : (storesOf (codeOps P.withCodeKeygen) prm tk s).identity = .ok (ecRep ikB) := rfl
    have hS_sp : (storesOf (codeOps P.withCodeKeygen) prm tk s).signed
        (wireOf prm B (aliceRep a)).signedId = .ok (ecRep spk) := by
      dsimp only [storesOf, wireOf, B, bundleOf, tk]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hS_kp : (storesOf (codeOps P.withCodeKeygen) prm tk s).kyber (prm.idPQ pq.public_key) =
        .ok (pqRep pq) := by
      dsimp only [storesOf, s]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hS_op : (wireOf prm B (aliceRep a)).oneId.mapM
        (storesOf (codeOps P.withCodeKeygen) prm tk s).one = .ok (opk.map ecRep) := by
      cases opk with
      | none => rfl
      | some k =>
        change some <$> (if prm.idEC k.public_key = prm.idEC k.public_key then
            Except.ok (ecRep k) else Except.error (codeOps P.withCodeKeygen).unknownOne) =
          Except.ok (some (ecRep k))
        split_ifs with h
        · rfl
        · exact absurd rfl h
    obtain ⟨hpB_id, hpB_sp, hpB_op, hpB_kp, hpB_rem, hpB_base, hpB_ct, kmB, hBcore⟩ :=
      model_bobStep_params (codeOps P.withCodeKeygen) prm.a prm.b
        (storesOf (codeOps P.withCodeKeygen) prm tk s)
        (wireOf prm B (aliceRep a)) (codeOps P.withCodeKeygen).fresh (bobRep b)
        (ecRep ikB) (ecRep spk) (pqRep pq) (opk.map ecRep) (prm.idPQ pq.public_key)
        a.agreement.kyber_ciphertext hS_id hS_sp rfl hS_kp hS_op hBtry
    have hpA_eq : (aliceRep a).params =
        ⟨ecRep ikA, ecRep a.ekA, ikB.public_key, spk.public_key,
          opk.map (·.public_key), spk.public_key, pq.public_key, (aliceRep a).params.sameAccount⟩ := by
      cases hp : (aliceRep a).params
      rw [hp] at hpA_id hpA_base hpA_rem hpA_spk hpA_one hpA_rat hpA_kyb
      dsimp only at hpA_id hpA_base hpA_rem hpA_spk hpA_one hpA_rat hpA_kyb
      have hone_eq : B.one = opk.map (·.public_key) := by cases opk <;> rfl
      rw [hpA_id, hpA_base, hpA_rem, hpA_spk, hpA_one, hone_eq, hpA_rat, hpA_kyb]
      rfl
    have hpB_eq : (bobRep b).params =
        ⟨ecRep ikB, ecRep spk, opk.map ecRep, pqRep pq,
          ikA.public_key, a.ekA.public_key, a.agreement.kyber_ciphertext,
          (bobRep b).params.sameAccount⟩ := by
      have hidW : (wireOf prm B (aliceRep a)).identity = ikA.public_key := by
        dsimp only [wireOf]; rw [hpA_id]; rfl
      have hbaseW : (wireOf prm B (aliceRep a)).base = a.ekA.public_key := by
        dsimp only [wireOf]; rw [hpA_base]; rfl
      cases hp : (bobRep b).params
      rw [hp] at hpB_id hpB_sp hpB_op hpB_kp hpB_rem hpB_base hpB_ct
      dsimp only at hpB_id hpB_sp hpB_op hpB_kp hpB_rem hpB_base hpB_ct
      rw [hpB_id, hpB_sp, hpB_op, hpB_kp, hpB_rem, hidW, hpB_base, hbaseW, hpB_ct]
    have hkm_eq : kmA = kmB :=
      aliceCore_km_eq_bobCore_km ae pqDist hX hXA ikA ikB spk a.ekA opk pq ss ss'
        a.agreement.kyber_ciphertext _ _ hikA hikB hspk hekA_valid hopk hdec hss
        (aliceRep a).keys (bobRep b).keys (aliceRep a).ct kmA kmB
        (aliceRep a).params (bobRep b).params hpA_eq hpB_eq hAcore hBcore
    have had_eq : Protocols.Models.PQXDHGen.aliceAD (aliceRep a) =
        Protocols.Models.PQXDHGen.bobAD (bobRep b) := by
      rw [Protocols.Models.PQXDHGen.aliceAD, Protocols.Models.PQXDHGen.bobAD, hpA_eq, hpB_eq]
      rfl
    have hce_B : (codeEncaps bufCryptoRng B.kyber a.r₁).1 = .ok (ss, a.agreement.kyber_ciphertext) :=
      congrArg Prod.fst hce
    refine ⟨(Protocols.Models.PQXDHGen.aliceAD (aliceRep a), kmA), ?_, ?_⟩
    · dsimp only [Protocols.Models.PQXDHGen.UAKE.aliceSid]
      rw [hce_B]
      erw [hAcore]; rfl
    · dsimp only [Protocols.Models.PQXDHGen.UAKE.bobSid]
      rw [hBcore, had_eq, hkm_eq]; rfl

/-! ## Group 3: Completion (`okAE`, `completionExp`, `codeCompletes`, `codeCompletes_pos`) and Group 9 (`honest_partners`, `unsent_not_partner`) -/

/-- Trivial accepting AEAD over `codeTypes`: encrypts to `()` and always decrypts to `some ()`. -/
def okAE : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) Unit where
  encrypt _ _ _ := pure ()
  decrypt _ _ _ := some ()

/-- `okAE` is perfectly correct, proved via `AEAD.perfectlyCorrect_iff`. -/
theorem okAE_perfectlyCorrect : AEAD.PerfectlyCorrect okAE :=
  AEAD.perfectlyCorrect_iff.mpr fun _ _ m _ _ => by
    cases m
    rfl

/-- Honest completion experiment for `uakeCode`: draws Alice's initial generator state `R₀` from
`P.coins`, runs `setup` and `challengeSession` against `guardedHonestA (.confirmation default)`
starting from an empty replay store, and returns whether Alice's challenge session output a key. -/
def completionExp {Rand Msg C IdC IdK : Type} [DecidableEq Msg] [Inhabited C]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    RustOracleComp unifSpec Bool := do
  let R₀ ← (liftM P.coins : RustOracleComp unifSpec Rand)
  (do
    let (uk, tk) ← (uakeCode P prm msg hasOPK kind cc).setup
    let (cr, _) ← AKE.UAKE.challengeSession (codeLift Rand)
      (guardedHonestA (proto := uakeCode P prm msg hasOPK kind cc) (.confirmation default))
      uk tk
    pure cr.K0.isSome).run' ⟨R₀, []⟩

/-- Full honest challenge-stage run at `compP okAE pqDist`, returning both the challenge result and
the final environment so completion and partnering can be read from the same execution. -/
def honestCodeRun (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    RustOracleComp unifSpec
      (AKE.UAKE.ChallengeResult (uakeCode (compP okAE pqDist) prm () hasOPK kind cc) ×
        AKE.UAKE.Env (uakeCode (compP okAE pqDist) prm () hasOPK kind cc)) := do
  let P := compP okAE pqDist
  let R₀ ← (liftM P.coins : RustOracleComp unifSpec (List U8))
  (do
    let (uk, tk) ← (uakeCode P prm () hasOPK kind cc).setup
    let (cr, (_, env, _)) ← AKE.UAKE.challengeSession (codeLift (List U8))
      (guardedHonestA (proto := uakeCode P prm () hasOPK kind cc) (.confirmation ()))
      uk tk
    pure (cr, env)).run' ⟨R₀, []⟩

private theorem codeGenKey_eval (r : List U8) (kp : ECKeyPair) (r' : List U8)
    (hgen : curve.KeyPair.generate bufRng bufCryptoRng r = .ok (kp, r')) :
    (do
      let (kp', _) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng r)
      pure (ecRep kp') : RustOracleComp unifSpec (EC codeTypes)) = pure (ecRep kp) := by
  rw [hgen, liftResult_ok, pure_bind]
  rfl

private theorem codeSignAns_eval (sk : ECPriv) (bs : Slice U8) (r : List U8)
    (σ : Slice U8) (r' : List U8)
    (hsig : curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r = .ok (.Ok σ, r')) :
    (do
      let (res, _) ← liftResult (curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r)
      match res with
      | .Ok σ' => pure (.ok σ')
      | .Err e => do
          let e' ← liftResult (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e)
          pure (.error e') : RustOracleComp unifSpec (Ans codeTypes (Slice U8))) = pure (.ok σ) := by
  rw [hsig, liftResult_ok, pure_bind]

private theorem codeGenKey_buf_eq (pqDist : ProbComp PQKeyPair) {C : Type}
    (ae : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) C)
    (hX : X25519SecretContract) (r : List U8) :
    ∃ kp : ECKeyPair, ∃ r' : List U8,
      curve.KeyPair.generate bufRng bufCryptoRng r = .ok (kp, r') ∧
      ECKeyPairValid kp ∧ ECKeyPairClamped kp := by
  obtain ⟨⟨kp, r'⟩, hgen, hval, -⟩ := exists_ok_of_spec
    (generateTotal_of_contracts hX bufRng bufCryptoRng (fun _ => True)
      rngTotal_buf rngTotal_buf r trivial)
  exact ⟨kp, r', hgen, hval, generate_clamped hX bufRng bufCryptoRng r r' kp hgen⟩

private theorem codeSignAns_buf_eq (hST : SignTotal) (sk : ECPriv) (bs : Slice U8) (r : List U8) :
    ∃ σ : Slice U8, ∃ r' : List U8,
      curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r = .ok (.Ok σ, r') := by
  obtain ⟨⟨res, r'⟩, hsig, ⟨σ, hres, -⟩, -⟩ := exists_ok_of_spec
    (hST bufCryptoRng bufRng (fun _ => True) rngTotal_buf rngTotal_buf sk bs r trivial)
  subst hres
  exact ⟨σ, r', hsig⟩

private theorem kem_correctness_unfold {C : Type}
    (ae : AEAD.Scheme ProbComp Unit Key (ECPub × ECPub × PQPub) C)
    (pqDist : ProbComp PQKeyPair) :
    KEMScheme.correctnessExperiment (kyberKemAfterGenerate (compP ae pqDist).withCodeKeygen) =
      ((liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= fun pq =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun R₀ =>
        do
          let (_, r₁) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng R₀)
          let (res, _) ← liftResult (kem.KeyPublic.encapsulate bufCryptoRng pq.public_key r₁)
          match res with
          | .Ok (ss, ct) =>
              match ← liftResult (kem.KeySecret.decapsulate pq.secret_key ct) with
              | .Ok ss' => pure (decide (ss' = ss))
              | .Err _ => pure false
          | .Err _ => pure false) := by
  simp only [KEMScheme.correctnessExperiment, kyberKemAfterGenerate, kyberKem, kyberEncapsOn,
    compP, bufParams, Params.withCodeKeygen, bind_assoc, pure_bind]
  apply rust_bind_congr; intro pq
  apply rust_bind_congr; intro R₀
  apply rust_bind_congr; intro ⟨_, r₁⟩
  apply rust_bind_congr; intro ⟨res, _⟩
  cases res with
  | Err _ => simp
  | Ok p =>
    rcases p with ⟨ss, ct⟩
    simp only [bind_assoc, pure_bind]
    apply rust_bind_congr; intro res'
    cases res' with
    | Err _ => simp
    | Ok ss' => simp [eq_comm]

/-- Post-`.openT` continuation of `challengeSession` against `guardedHonestA` at `compP okAE pqDist`:
runs queries 2–4 (`stepChallenge`, `stepT`, `stepChallenge`) and reads `U.output`. -/
private def honestAfterOpenT (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (tk : BobLT codeTypes)
    (o : ℕ × Option (UMsg codeTypes Unit))
    (env : AKE.UAKE.Env (uakeCode (compP okAE pqDist) prm () hasOPK kind cc))
    (st : CodeShared (List U8)) :
    RustOracleComp unifSpec
      (AKE.UAKE.ChallengeResult (uakeCode (compP okAE pqDist) prm () hasOPK kind cc) ×
        AKE.UAKE.Env (uakeCode (compP okAE pqDist) prm () hasOPK kind cc)) :=
  let proto := uakeCode (compP okAE pqDist) prm () hasOPK kind cc
  let impl := AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk
  let rest : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit)) Unit := do
    let r₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
      (Sum.inr (.stepChallenge (fitGuard (.confirmation ()) (o.2.getD (.confirmation ()))))))
    let r₂ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
      (Sum.inr (.stepT o.1 (fitGuard (.confirmation ()) (r₁.elim id fun _ => .confirmation ())))))
    let _ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
      (Sum.inr (.stepChallenge (fitGuard (.confirmation ()) (r₂.elim id fun _ => .confirmation ())))))
    pure ()
  do
    let ((_, env'), st') ← ((simulateQ impl rest).run env).run st
    let (K0, _) ← (Option.join <$> proto.U.output env'.challenge.state).run st'
    pure (⟨K0, env'.challenge.transcript, env'.tSessions.map (·.transcript)⟩, env')

private theorem honest_challengeSession_peel (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (uk : AliceLT codeTypes Unit) (tk : BobLT codeTypes) (R₀ : List U8) :
    let proto := uakeCode (compP okAE pqDist) prm () hasOPK kind cc
    ((do
      let (cr, (_, env, _)) ← AKE.UAKE.challengeSession (codeLift (List U8))
        (guardedHonestA (proto := proto) (.confirmation ())) uk tk
      pure (cr, env)).run' ⟨R₀, []⟩) =
      ((AKE.UAKE.opImpl proto tk .openT).run
        ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ >>= fun p =>
        honestAfterOpenT pqDist prm hasOPK kind cc tk p.1.1 p.1.2 p.2 := by
  intro proto
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  unfold AKE.UAKE.challengeSession
  have hUi : proto.U.init uk = pure (.waitForMsg (AliceState.start uk)) := rfl
  rw [hUi, pure_bind]
  dsimp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
    AKE.UAKE.recordOpt, guardedHonestA]
  rw [StateT.run_bind]
  simp only [HasQuery.instOfMonadLift_query, simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
  apply rust_bind_congr; intro ⟨⟨⟨sid, b?⟩, env⟩, st⟩
  dsimp only [honestAfterOpenT]
  apply rust_bind_congr; intro ⟨⟨_, env'⟩, st'⟩
  simp only [StateT.run_map, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply]
  apply rust_bind_congr; intro ⟨k, st''⟩
  rfl

/-- Deterministic evaluation of queries 2–4 and `U.output` for the real `uakeCode` scheme
starting from the post-`.openT` environment, given a Gate C per-draw witness. -/
private theorem honest_after_openT_eval (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (ikA ikB spk : ECKeyPair) (opk : Option ECKeyPair) (pq : PQKeyPair)
    (σ₁ σ₂ : Slice U8) (lr : Option (PQ codeTypes × Ans codeTypes (Slice U8)))
    (R₀ : List U8)
    (hikA : ECKeyPairValid ikA) (hikB : ECKeyPairValid ikB)
    (hspk : ECKeyPairValid spk) (hspkC : ECKeyPairClamped spk)
    (hopk : ∀ k ∈ opk, ECKeyPairValid k) (hopkC : ∀ k ∈ opk, ECKeyPairClamped k)
    (hpq : PQKeyPairShape pq)
    (hσ₁ : ∃ (s : Slice U8) (r r' : List U8),
      libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₁, r'))
    (hσ₂ : ∃ (s : Slice U8) (r r' : List U8),
      kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₂, r')) :
    let P := compP okAE pqDist
    let proto := uakeCode P prm () hasOPK kind cc
    let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
    let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, lr⟩
    let s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes := ⟨opk.map ecRep, pqRep pq, σ₂⟩
    let B : Bundle codeTypes := bundleOf prm tk σ₁ s
    ∃ (spr : state.signed_prekey.SignedPreKeyRecord)
      (kpr : state.kyber_prekey.KyberPreKeyRecord)
      (opr : Option state.prekey.PreKeyRecord)
      (cr : AKE.UAKE.ChallengeResult proto) (env : AKE.UAKE.Env proto)
      (a : AliceView (List U8)) (ss ss' : Slice U8),
      state.signed_prekey.GenericSignedPreKey.new.default state.signedRecordInst
        (prm.idEC spk.public_key) cc.tsS spk σ₁ = .ok spr ∧
      state.signed_prekey.GenericSignedPreKey.new.default state.kyberRecordInst
        (prm.idPQ pq.public_key) cc.tsK pq σ₂ = .ok kpr ∧
      (match opk with
       | none => (pure none : RustOracleComp unifSpec (Option state.prekey.PreKeyRecord))
       | some k => some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC k.public_key) k)) =
        pure opr ∧
      curve.KeyPair.generate bufRng bufCryptoRng R₀ = .ok (a.ekA, a.r₁) ∧
      kem.KeyPublic.encapsulate bufCryptoRng pq.public_key a.r₁ =
        .ok (.Ok (ss, a.agreement.kyber_ciphertext), a.r') ∧
      kem.KeySecret.decapsulate pq.secret_key a.agreement.kyber_ciphertext = .ok (.Ok ss') ∧
      honestAfterOpenT pqDist prm hasOPK kind cc tk (0, some (.bundle B))
        ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
          [⟨.awaiting tk s (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩
        ⟨R₀, []⟩ = pure (cr, env) ∧
      cr.K0.isSome = true ∧
      (ss' = ss →
        AKE.UAKE.authPartnered (codePartnering P prm () hasOPK kind cc)
          env.challenge.state cr.challengeTr env.tSessions) := by
  intro P proto uk tk s B
  obtain ⟨spr, kpr, opr, a, b, ss, ss', rec', hnewS, hnewK, hnewO, hBfit, hAstep, hgen, henc,
      hdec, hBstep, -, hrk, hpart⟩ :=
    honest_code_draw_ok okAE pqDist prm cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL
      hS H hH hUuid hAddr hver ikA ikB spk opk pq σ₁ σ₂ lr R₀
      hikA hikB hspk hspkC hopk hopkC hpq hσ₁ hσ₂
  let h : BobRecords := (spr, kpr, opr)
  let w : Wire codeTypes := wireOf prm B (aliceRep a)
  let encA : Ans codeTypes (Slice U8 × Slice U8) := (codeEncaps bufCryptoRng B.kyber a.r₁).1
  let rk : Option ReplayKey := replayKey w
  let usedF : List ReplayKey := if kind = .lastResort then rk.toList else []
  let impl := AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk
  have hopImpl : ∀ (q : AKE.UAKE.Op (UMsg codeTypes Unit)) (e : AKE.UAKE.Env proto)
      (st : CodeShared (List U8)),
      ((impl (Sum.inr q)).run e).run st = ((AKE.UAKE.opImpl proto tk q).run e).run st :=
    fun _ _ _ => rfl
  let trB₀ : AKE.UAKE.Transcript (UMsg codeTypes Unit) := ⟨[⟨.bundle B, 0⟩]⟩
  let env₁ : AKE.UAKE.Env proto :=
    ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.awaiting tk s h, trB₀, none, false⟩]⟩
  let trA₁ : AKE.UAKE.Transcript (UMsg codeTypes Unit) := ⟨[⟨.bundle B, 1⟩, ⟨.initial w (), 2⟩]⟩
  let env₂ : AKE.UAKE.Env proto :=
    ⟨3, ⟨.sent uk (aliceRep a) encA none, trA₁⟩, false, [⟨.awaiting tk s h, trB₀, none, false⟩]⟩
  let trB₁ : AKE.UAKE.Transcript (UMsg codeTypes Unit) :=
    ⟨[⟨.bundle B, 0⟩, ⟨.initial w (), 3⟩, ⟨.confirmation (), 4⟩]⟩
  let env₃ : AKE.UAKE.Env proto :=
    ⟨5, ⟨.sent uk (aliceRep a) encA none, trA₁⟩, false,
      [⟨.done tk s h (bobRep b) rk, trB₁, some (some (bobRep b).keys.root), false⟩]⟩
  let trA₂ : AKE.UAKE.Transcript (UMsg codeTypes Unit) :=
    ⟨[⟨.bundle B, 1⟩, ⟨.initial w (), 2⟩, ⟨.confirmation (), 5⟩]⟩
  let env₄ : AKE.UAKE.Env proto :=
    ⟨6, ⟨.done uk (aliceRep a) encA none, trA₂⟩, true,
      [⟨.done tk s h (bobRep b) rk, trB₁, some (some (bobRep b).keys.root), false⟩]⟩
  let cr : AKE.UAKE.ChallengeResult proto :=
    ⟨some (aliceRep a).keys.root, trA₂, [trB₁]⟩
  have hO_lift : (match opk with
      | none => (pure none : RustOracleComp unifSpec (Option state.prekey.PreKeyRecord))
      | some k => some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC k.public_key) k)) =
      pure opr := by
    cases opk with
    | none =>
      have h0 : Result.ok none = Result.ok opr := hnewO
      have ho : opr = none := result_ok_inj h0.symm
      subst ho; rfl
    | some k =>
      have h0 : (some <$> state.prekey.PreKeyRecord.new (prm.idEC k.public_key) k) = .ok opr := hnewO
      rw [← bind_pure_comp, bind_tc_eq, bind_eq_ok_iff] at h0
      obtain ⟨r, hr, ho⟩ := h0
      have ho' : some r = opr := result_ok_inj (by simpa [pure_tc_eq] using ho)
      subst ho'
      dsimp only
      rw [hr, liftResult_ok, map_pure]
  have hfg1 : fitGuard (.confirmation ()) ((some (.bundle B)).getD (.confirmation ())) = .bundle B :=
    fitGuard_eq_self hBfit
  have hAstep' : Protocols.PQXDH.aliceStep EntryPoints.extracted bufRng bufCryptoRng prm.a prm.b
      (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
      (.Ok none) (bundleFrom cc B) R₀ = .ok (.ok a, a.r') := hAstep
  have hBstep' : Protocols.PQXDH.bobStep (EntryPoints.extracted : EntryPoints (List U8)) prm.a prm.b
      (.Ok true) (codeStores prm tk s h) (wireFrom w) (codeOps P.withCodeKeygen).fresh =
      .ok (.ok (some b), rec') := hBstep
  have hq2 : ((impl (Sum.inr (.stepChallenge (.bundle B)))).run env₁).run ⟨R₀, []⟩ =
      pure ((.inl (.initial w ()), env₂), ⟨a.r', []⟩) := by
    rw [hopImpl]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
      stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₁,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.initiator, codeHooks]
    simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get', stateT_run_set',
      StateT.run_pure, pure_bind, bind_assoc]
    rw [show Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
        (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
        (.Ok none) (bundleFrom cc B) R₀ = .ok (.ok a, a.r') from hAstep']
    simp only [liftResult_ok, pure_bind, P, compP, bufParams, okAE, liftM_pure,
      AKE.UAKE.recordOne, List.nil_append, List.cons_append]
    rfl
  have hq3 : ((impl (Sum.inr (.stepT 0 (.initial w ())))).run env₂).run ⟨a.r', []⟩ =
      pure ((.inl (.confirmation ()), env₃), ⟨a.r', usedF⟩) := by
    rw [hopImpl]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
      stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₂,
      List.getElem?_cons_zero]
    dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, codeHooks]
    simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
      get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get', stateT_run_set',
      StateT.run_pure, pure_bind, bind_assoc]
    rw [hBstep']
    by_cases hk : kind = .lastResort
    · simp only [hk, ↓reduceIte, liftResult_ok, pure_bind, StateT.run_bind, liftM, monadLift,
        MonadLift.monadLift, stateT_run_lift', get, MonadStateOf.get, getThe, set,
        MonadStateOf.set, modify, modifyGet, MonadStateOf.modifyGet, stateT_run_get',
        stateT_run_set', stateT_run_modifyGet', StateT.run_pure, bind_assoc, hrk,
        Option.any_some, List.not_mem_nil, decide_false, Bool.false_eq_true, P, compP,
        bufParams, okAE, liftM_pure, List.nil_append, List.set_cons_zero, AKE.UAKE.recordOne,
        List.append_assoc, List.cons_append, usedF, rk]
      rfl
    · simp only [hk, ↓reduceIte, liftResult_ok, pure_bind, StateT.run_bind, liftM, monadLift,
        MonadLift.monadLift, stateT_run_lift', StateT.run_pure, bind_assoc, P, compP, bufParams,
        okAE, liftM_pure, List.set_cons_zero, AKE.UAKE.recordOne, List.append_assoc,
        List.cons_append, usedF, rk]
      rfl
  have hq4 : ((impl (Sum.inr (.stepChallenge (.confirmation ())))).run env₃).run ⟨a.r', usedF⟩ =
      pure ((.inr (), env₄), ⟨a.r', usedF⟩) := by
    rw [hopImpl]
    simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
      stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₃,
      Bool.false_eq_true, ↓reduceIte]
    dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.initiator, codeHooks]
    simp only [StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc, P, compP, bufParams,
      okAE, ↓reduceIte, AKE.UAKE.recordOne, List.append_assoc, List.cons_append]
    rfl
  have hUout : proto.U.output (.done uk (aliceRep a) encA none) =
      pure (some (some (aliceRep a).keys.root)) := rfl
  have hstepQ : ∀ {β : Type} (q : AKE.UAKE.Op (UMsg codeTypes Unit))
      (k : (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit)).Range (Sum.inr q) →
        OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit)) β)
      (e : AKE.UAKE.Env proto) (st : CodeShared (List U8)),
      ((simulateQ impl (liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit)) (Sum.inr q)) >>= k)).run e).run st =
      ((impl (Sum.inr q)).run e).run st >>= fun p => ((simulateQ impl (k p.1.1)).run p.1.2).run p.2 :=
    fun q k e st => by
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
  have hafter : honestAfterOpenT pqDist prm hasOPK kind cc tk (0, some (.bundle B)) env₁ ⟨R₀, []⟩ =
      pure (cr, env₄) := by
    dsimp only [honestAfterOpenT]
    have hsim : ((simulateQ impl (do
        let r₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
          (Sum.inr (.stepChallenge (fitGuard (.confirmation ()) ((some (.bundle B)).getD (.confirmation ()))))))
        let r₂ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
          (Sum.inr (.stepT 0 (fitGuard (.confirmation ()) (r₁.elim id fun _ => .confirmation ())))))
        let _ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Unit))
          (Sum.inr (.stepChallenge (fitGuard (.confirmation ()) (r₂.elim id fun _ => .confirmation ())))))
        pure ())).run env₁).run ⟨R₀, []⟩ = pure (((), env₄), ⟨a.r', usedF⟩) := by
      rw [hfg1, hstepQ, hq2, pure_bind]
      dsimp only [Sum.elim, id, fitGuard]
      rw [hstepQ, hq3, pure_bind]
      dsimp only [Sum.elim, id, fitGuard]
      rw [hstepQ, hq4, pure_bind]
      simp only [simulateQ_pure, StateT.run_pure]
    change (((simulateQ impl _).run env₁).run ⟨R₀, []⟩ >>= _) = _
    rw [hsim]
    simp only [pure_bind, env₄, hUout, map_pure, StateT.run_pure, Option.join_some,
      List.map_cons, List.map_nil]
    rfl
  refine ⟨spr, kpr, opr, cr, env₄, a, ss, ss', hnewS, hnewK, hO_lift, hgen, henc, hdec,
    hafter, rfl, ?_⟩
  intro hss
  refine ⟨⟨.done tk s h (bobRep b) rk, trB₁, some (some (bobRep b).keys.root), false⟩,
    List.mem_singleton_self _, ⟨(bobRep b).keys.root, rfl⟩, ?_, 5, 4, rfl, rfl, by decide⟩
  exact hpart hss

/-- Unfold `honestCodeRun` for `kind = .lastResort`. -/
private theorem honest_code_run_unfold_lastResort (pqDist : ProbComp PQKeyPair)
    (prm : UParams codeTypes) (hasOPK : Bool) (cc : CodeConsts)
    (hX : X25519SecretContract) (hST : SignTotal) :
    let P := compP okAE pqDist
    let proto := uakeCode P prm () hasOPK .lastResort cc
    let hgen_ok := codeGenKey_buf_eq pqDist okAE hX
    let hsign_ok := codeSignAns_buf_eq hST
    honestCodeRun pqDist prm hasOPK .lastResort cc =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun R₀ =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rA =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rB =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rS =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rSig1 =>
        (liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= fun pq =>
        let ikA := (hgen_ok rA).choose
        let ikB := (hgen_ok rB).choose
        let spk := (hgen_ok rS).choose
        let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
        let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
        let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
        do
          let pkBytes ← encodeKEM pq.public_key
          let σ₂ ← codeSignAns P ikB.private_key pkBytes
          let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, some (pqRep pq, σ₂)⟩
          ((AKE.UAKE.opImpl proto tk .openT).run
            ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ >>= fun p =>
            honestAfterOpenT pqDist prm hasOPK .lastResort cc tk p.1.1 p.1.2 p.2) := by
  intro P proto hgen_ok hsign_ok
  have hcodeGen_eq : codeGenKey P =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (kp, _) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng r)
          pure (ecRep kp)) := rfl
  have hcodeSign_eq : ∀ sk bs, codeSignAns P sk bs =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (res, _) ← liftResult (curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r)
          match res with
          | .Ok σ => pure (.ok σ)
          | .Err e => do
              let e' ← liftResult (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e)
              pure (.error e')) := by
    intro sk bs
    simp only [codeSignAns, signBytes, bind_assoc]; rfl
  unfold honestCodeRun
  have hsetup : proto.setup = StateT.lift (do
      let ikA ← codeGenKey P
      let ikB ← codeGenKey P
      let spk ← codeGenKey P
      let spkBytes ← encodeEC spk.1
      let σspk ← codeSignAns P ikB.2 spkBytes
      let kp ← liftM pqDist
      let pkBytes ← encodeKEM kp.public_key
      let σ ← codeSignAns P ikB.2 pkBytes
      pure (({ ik := ikA, pin := ikB.1, msg := () } : AliceLT codeTypes Unit),
        ({ ik := ikB, spk := spk, spkSig := σspk, lr := some (pqRep kp, σ) } : BobLT codeTypes))) := by
    dsimp only [proto, uakeCode, uakeSim, codeHooks, P, compP]
    simp only [pure_bind]
    rfl
  change ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= _) = _
  apply rust_bind_congr; intro R₀
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [hsetup]
  simp only [stateT_run_lift', bind_assoc, pure_bind]
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rA
  obtain ⟨rA', hA_gen, -, -⟩ := (hgen_ok rA).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rA _ rA' hA_gen) _).trans ?_
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rB
  obtain ⟨rB', hB_gen, -, -⟩ := (hgen_ok rB).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rB _ rB' hB_gen) _).trans ?_
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rS
  obtain ⟨rS', hS_gen, -, -⟩ := (hgen_ok rS).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rS _ rS' hS_gen) _).trans ?_
  have hs1 : libsignal_core.curve.PublicKey.serialize (hgen_ok rS).choose.public_key =
      .ok (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
        (hgen_ok rS).choose.public_key)).choose :=
    (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
      (hgen_ok rS).choose.public_key)).choose_spec.1
  have henc1 : encodeEC (ecRep (hgen_ok rS).choose).1 =
      pure (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
        (hgen_ok rS).choose.public_key)).choose :=
    (congrArg liftResult hs1).trans (liftResult_ok _)
  refine (rust_bind_eval_step henc1 _).trans ?_
  refine (rust_bind_left_assoc (hcodeSign_eq _ _) _).trans ?_
  apply rust_bind_congr; intro rSig1
  obtain ⟨rSig1', hSig1⟩ := (hsign_ok (hgen_ok rB).choose.private_key _ rSig1).choose_spec
  dsimp only [ecRep]
  refine (rust_bind_eval_step (codeSignAns_eval _ _ rSig1 _ rSig1' hSig1) _).trans ?_
  change ((liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= _) = _
  apply rust_bind_congr; intro pq
  apply rust_bind_congr; intro pkBytes
  apply rust_bind_congr; intro σ₂
  have hpeel := honest_challengeSession_peel pqDist prm hasOPK .lastResort cc
    ⟨ecRep (hgen_ok rA).choose, (hgen_ok rB).choose.public_key, ()⟩
    ⟨ecRep (hgen_ok rB).choose, ecRep (hgen_ok rS).choose,
      .ok (hsign_ok (hgen_ok rB).choose.private_key
        (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
          (hgen_ok rS).choose.public_key)).choose rSig1).choose,
      some (pqRep pq, σ₂)⟩ R₀
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, ecRep, proto, P] at hpeel ⊢
  convert hpeel <;> rfl

/-- Unfold `honestCodeRun` for `kind = .oneTime`. -/
private theorem honest_code_run_unfold_oneTime (pqDist : ProbComp PQKeyPair)
    (prm : UParams codeTypes) (hasOPK : Bool) (cc : CodeConsts)
    (hX : X25519SecretContract) (hST : SignTotal) :
    let P := compP okAE pqDist
    let proto := uakeCode P prm () hasOPK .oneTime cc
    let hgen_ok := codeGenKey_buf_eq pqDist okAE hX
    let hsign_ok := codeSignAns_buf_eq hST
    honestCodeRun pqDist prm hasOPK .oneTime cc =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun R₀ =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rA =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rB =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rS =>
        (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rSig1 =>
        let ikA := (hgen_ok rA).choose
        let ikB := (hgen_ok rB).choose
        let spk := (hgen_ok rS).choose
        let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
        let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
        let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
        let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, none⟩
        ((AKE.UAKE.opImpl proto tk .openT).run
          ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ >>= fun p =>
          honestAfterOpenT pqDist prm hasOPK .oneTime cc tk p.1.1 p.1.2 p.2) := by
  intro P proto hgen_ok hsign_ok
  have hcodeGen_eq : codeGenKey P =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (kp, _) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng r)
          pure (ecRep kp)) := rfl
  have hcodeSign_eq : ∀ sk bs, codeSignAns P sk bs =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (res, _) ← liftResult (curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r)
          match res with
          | .Ok σ => pure (.ok σ)
          | .Err e => do
              let e' ← liftResult (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e)
              pure (.error e')) := by
    intro sk bs
    simp only [codeSignAns, signBytes, bind_assoc]; rfl
  unfold honestCodeRun
  have hsetup : proto.setup = StateT.lift (do
      let ikA ← codeGenKey P
      let ikB ← codeGenKey P
      let spk ← codeGenKey P
      let spkBytes ← encodeEC spk.1
      let σspk ← codeSignAns P ikB.2 spkBytes
      pure (({ ik := ikA, pin := ikB.1, msg := () } : AliceLT codeTypes Unit),
        ({ ik := ikB, spk := spk, spkSig := σspk, lr := none } : BobLT codeTypes))) := by
    dsimp only [proto, uakeCode, uakeSim, codeHooks, P, compP]
    simp only [pure_bind]
    rfl
  change ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= _) = _
  apply rust_bind_congr; intro R₀
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [hsetup]
  simp only [stateT_run_lift', bind_assoc, pure_bind]
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rA
  obtain ⟨rA', hA_gen, -, -⟩ := (hgen_ok rA).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rA _ rA' hA_gen) _).trans ?_
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rB
  obtain ⟨rB', hB_gen, -, -⟩ := (hgen_ok rB).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rB _ rB' hB_gen) _).trans ?_
  refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
  apply rust_bind_congr; intro rS
  obtain ⟨rS', hS_gen, -, -⟩ := (hgen_ok rS).choose_spec
  refine (rust_bind_eval_step (codeGenKey_eval rS _ rS' hS_gen) _).trans ?_
  have hs1 : libsignal_core.curve.PublicKey.serialize (hgen_ok rS).choose.public_key =
      .ok (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
        (hgen_ok rS).choose.public_key)).choose :=
    (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
      (hgen_ok rS).choose.public_key)).choose_spec.1
  have henc1 : encodeEC (ecRep (hgen_ok rS).choose).1 =
      pure (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
        (hgen_ok rS).choose.public_key)).choose :=
    (congrArg liftResult hs1).trans (liftResult_ok _)
  refine (rust_bind_eval_step henc1 _).trans ?_
  refine (rust_bind_left_assoc (hcodeSign_eq _ _) _).trans ?_
  apply rust_bind_congr; intro rSig1
  obtain ⟨rSig1', hSig1⟩ := (hsign_ok (hgen_ok rB).choose.private_key _ rSig1).choose_spec
  dsimp only [ecRep]
  refine (rust_bind_eval_step (codeSignAns_eval _ _ rSig1 _ rSig1' hSig1) _).trans ?_
  have hpeel := honest_challengeSession_peel pqDist prm hasOPK .oneTime cc
    ⟨ecRep (hgen_ok rA).choose, (hgen_ok rB).choose.public_key, ()⟩
    ⟨ecRep (hgen_ok rB).choose, ecRep (hgen_ok rS).choose,
      .ok (hsign_ok (hgen_ok rB).choose.private_key
        (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
          (hgen_ok rS).choose.public_key)).choose rSig1).choose,
      none⟩ R₀
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure, ecRep, proto, P] at hpeel ⊢
  convert hpeel <;> rfl

/-- Unified joint-distribution lower bound on `honestCodeRun`: with probability at least `1 - δ`,
Alice's challenge session outputs a key AND is authentication-partnered with Bob's completed
responder session (with Bob's accept time `4 ≤ 5`). Proved directly from Gate C theorems without
conditioning on `pq` and without any deferred lemma. -/
private theorem honest_code_run_bound (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (δ : ℝ≥0) (hδ : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen δ) :
    1 - (δ : ℝ≥0∞) ≤
      Pr{let p ← honestCodeRun pqDist prm hasOPK kind cc}[
        p.1.K0.isSome = true ∧
        AKE.UAKE.authPartnered (codePartnering (compP okAE pqDist) prm () hasOPK kind cc)
          p.2.challenge.state p.1.challengeTr p.2.tSessions] := by
  let P := compP okAE pqDist
  have hkem : 1 - (δ : ℝ≥0∞) ≤
      Pr{let b ← KEMScheme.correctnessExperiment (kyberKemAfterGenerate P.withCodeKeygen)}[b = true] := by
    have h1 := KEMScheme.one_sub_le_probOutput_of_deltaCorrect hδ
    rw [rustRuntime_evalDist_true] at h1
    exact h1
  refine hkem.trans ?_
  have hST : SignTotal := hS.signTotal
  let hgen_ok := codeGenKey_buf_eq pqDist okAE hX
  let hsign_ok := codeSignAns_buf_eq hST
  have hcodeGen_eq : codeGenKey P =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (kp, _) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng r)
          pure (ecRep kp)) := rfl
  have hcodeSign_eq : ∀ sk bs, codeSignAns P sk bs =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (res, _) ← liftResult (curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r)
          match res with
          | .Ok σ => pure (.ok σ)
          | .Err e => do
              let e' ← liftResult (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e)
              pure (.error e')) := by
    intro sk bs
    simp only [codeSignAns, signBytes, bind_assoc]
    rfl
  have hkem_body : ∀ (pq : PQKeyPair) (R₀ : List U8) (ekA : ECKeyPair) (r₁ r' : List U8)
      (ss ct ss' : Slice U8),
      curve.KeyPair.generate bufRng bufCryptoRng R₀ = .ok (ekA, r₁) →
      kem.KeyPublic.encapsulate bufCryptoRng pq.public_key r₁ = .ok (.Ok (ss, ct), r') →
      kem.KeySecret.decapsulate pq.secret_key ct = .ok (.Ok ss') →
      (do
        let (_, r₁') ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng R₀)
        let (res, _) ← liftResult (kem.KeyPublic.encapsulate bufCryptoRng pq.public_key r₁')
        match res with
        | .Ok (ss₀, ct₀) =>
            match ← liftResult (kem.KeySecret.decapsulate pq.secret_key ct₀) with
            | .Ok ss₀' => pure (decide (ss₀' = ss₀))
            | .Err _ => pure false
        | .Err _ => pure false : RustOracleComp unifSpec Bool) =
      pure (decide (ss' = ss)) := by
    intro pq R₀ ekA r₁ r' ss ct ss' hg he hd
    simp only [hg, he, hd, liftResult_ok, pure_bind]
  cases kind with
  | lastResort =>
    let proto := uakeCode P prm () hasOPK .lastResort cc
    let Q : AKE.UAKE.ChallengeResult proto × AKE.UAKE.Env proto → Prop := fun p =>
      p.1.K0.isSome = true ∧
      AKE.UAKE.authPartnered (codePartnering P prm () hasOPK .lastResort cc)
        p.2.challenge.state p.1.challengeTr p.2.tSessions
    rw [honest_code_run_unfold_lastResort pqDist prm hasOPK cc hX hST]
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rA _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rB _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rS _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rSig1 _ => ?_
    let ikA := (hgen_ok rA).choose
    obtain ⟨rA', hA_gen, hikA, -⟩ := (hgen_ok rA).choose_spec
    let ikB := (hgen_ok rB).choose
    obtain ⟨rB', hB_gen, hikB, -⟩ := (hgen_ok rB).choose_spec
    let spk := (hgen_ok rS).choose
    obtain ⟨rS', hS_gen, hspk, hspkC⟩ := (hgen_ok rS).choose_spec
    let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
    have hs1 : libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s1 :=
      (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose_spec.1
    let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
    obtain ⟨rSig1', hSig1⟩ := (hsign_ok ikB.private_key s1 rSig1).choose_spec
    have hσ₁ : ∃ s r r', libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₁, r') := ⟨s1, rSig1, rSig1', hs1, hSig1⟩
    let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
    rw [kem_correctness_unfold okAE pqDist, prEvent_liftM_bind_liftM_swap]
    refine prEvent_liftM_bind_mono (bufCoins 160) _ _ _ Q fun R₀ _ => ?_
    refine prEvent_liftM_bind_mono pqDist _ _ _ Q fun pq hpq_mem => ?_
    have hpq : PQKeyPairShape pq := hPQ pq hpq_mem
    have hlen : pq.public_key.key_data.data.length < Usize.max := by
      rw [hpq.2.2.1]
      exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
        (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
    obtain ⟨s2, hs2, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key hlen)
    have henc2 : encodeKEM pq.public_key = pure s2 := by
      dsimp only [encodeKEM]; rw [hs2, liftResult_ok]
    rw [rust_bind_eval_step henc2, rust_bind_left_assoc (hcodeSign_eq _ _)]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rSig2 _ => ?_
    obtain ⟨σ₂, rSig2', hSig2⟩ := hsign_ok ikB.private_key s2 rSig2
    have hσ₂ : ∃ s r r',
        kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₂, r') := ⟨s2, rSig2, rSig2', hs2, hSig2⟩
    rw [rust_bind_eval_step (codeSignAns_eval _ _ rSig2 σ₂ rSig2' hSig2)]
    let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, some (pqRep pq, .ok σ₂)⟩
    cases hasOPK with
    | false =>
      obtain ⟨spr, kpr, opr, cr, env, a, ss, ss', hnewS, hnewK, hO_lift, hgen, henc, hdec,
          hafter, hK0, hpart⟩ :=
        honest_after_openT_eval pqDist prm false .lastResort cc hX hXA hPkFrom hSkFrom
          hCtFrom hCtRef hEncL hDecL hS H hH hUuid hAddr hver ikA ikB spk none pq σ₁ σ₂
          (some (pqRep pq, .ok σ₂)) R₀ hikA hikB hspk hspkC (by simp) (by simp) hpq hσ₁ hσ₂
      have hopr_none : opr = none := rust_pure_inj hO_lift.symm
      subst hopr_none
      have hop : ((AKE.UAKE.opImpl proto tk .openT).run
          ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ =
          pure (((0, some (.bundle (bundleOf prm tk σ₁ ⟨none, pqRep pq, σ₂⟩))),
            ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
              [⟨.awaiting tk ⟨none, pqRep pq, σ₂⟩ (spr, kpr, none),
                ⟨[⟨.bundle (bundleOf prm tk σ₁ ⟨none, pqRep pq, σ₂⟩), 0⟩]⟩, none, false⟩]⟩),
            ⟨R₀, []⟩) := by
        simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
          stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
          stateT_run_get', stateT_run_set', pure_bind, bind_assoc]
        dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, codeHooks,
          tk, ecRep, pqRep]
        simp only [Bool.false_eq_true, ↓reduceIte, stateT_run_lift', StateT.run_bind,
          StateT.run_pure, pure_bind, hnewS, hnewK, liftResult_ok,
          AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.recordOpt,
          List.length_nil]
        rfl
      rw [hkem_body pq R₀ a.ekA a.r₁ a.r' ss a.agreement.kyber_ciphertext ss' hgen henc hdec]
      dsimp only
      dsimp only [proto, P, uk, tk, ikA, ikB, spk, s1, σ₁, hgen_ok, hsign_ok] at hop hafter
      erw [hop, pure_bind, hafter]
      exact prEvent_pure_decide_le_pure (ss' = ss) (cr, env) Q (fun h => ⟨hK0, hpart h⟩)
    | true =>
      have hop_pull : ((AKE.UAKE.opImpl proto tk .openT).run
          ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ =
          ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rO =>
            let opk := (hgen_ok rO).choose
            do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂)
              let opr ← some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC opk.public_key) opk)
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨some (ecRep opk), pqRep pq, σ₂⟩
              let B := bundleOf prm tk σ₁ sO
              pure (((0, some (.bundle B)),
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩),
                ⟨R₀, []⟩)) := by
        simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
          stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
          stateT_run_get', stateT_run_set', pure_bind, bind_assoc]
        dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, codeHooks,
          tk, ecRep, pqRep]
        simp only [↓reduceIte, stateT_run_lift', StateT.run_bind, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
        apply rust_bind_congr; intro rO
        obtain ⟨rO', hO_gen, -, -⟩ := (hgen_ok rO).choose_spec
        refine (rust_bind_eval_step (codeGenKey_eval rO _ rO' hO_gen) _).trans ?_
        simp only [AKE.UAKE.Party.InitResult.state,
          AKE.UAKE.Party.InitResult.opening, AKE.UAKE.recordOpt, List.length_nil]
        rfl
      dsimp only
      dsimp only [proto, P, uk, tk, ikA, ikB, spk, s1, σ₁, hgen_ok, hsign_ok] at hop_pull
      erw [rust_bind_left_assoc hop_pull]
      refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rO _ => ?_
      let opk := (hgen_ok rO).choose
      obtain ⟨rO', hO_gen, hopkV, hopkC⟩ := (hgen_ok rO).choose_spec
      obtain ⟨spr, kpr, opr, cr, env, a, ss, ss', hnewS, hnewK, hO_lift, hgen, henc, hdec,
          hafter, hK0, hpart⟩ :=
        honest_after_openT_eval pqDist prm true .lastResort cc hX hXA hPkFrom hSkFrom
          hCtFrom hCtRef hEncL hDecL hS H hH hUuid hAddr hver ikA ikB spk (some opk) pq σ₁ σ₂
          (some (pqRep pq, .ok σ₂)) R₀ hikA hikB hspk hspkC
          (fun k hk => by simp at hk; subst hk; exact hopkV)
          (fun k hk => by simp at hk; subst hk; exact hopkC) hpq hσ₁ hσ₂
      rw [hkem_body pq R₀ a.ekA a.r₁ a.r' ss a.agreement.kyber_ciphertext ss' hgen henc hdec]
      dsimp only [uk, tk, ikA, ikB, spk, s1, σ₁, opk, hgen_ok, hsign_ok] at hnewS hnewK hO_lift hafter
      simp only [bind_assoc, hnewS, hnewK, liftResult_ok, pure_bind]
      erw [rust_bind_eval_step hO_lift, pure_bind, hafter]
      exact prEvent_pure_decide_le_pure (ss' = ss) (cr, env) Q (fun h => ⟨hK0, hpart h⟩)
  | oneTime =>
    let proto := uakeCode P prm () hasOPK .oneTime cc
    let Q : AKE.UAKE.ChallengeResult proto × AKE.UAKE.Env proto → Prop := fun p =>
      p.1.K0.isSome = true ∧
      AKE.UAKE.authPartnered (codePartnering P prm () hasOPK .oneTime cc)
        p.2.challenge.state p.1.challengeTr p.2.tSessions
    rw [honest_code_run_unfold_oneTime pqDist prm hasOPK cc hX hST]
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rA _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rB _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rS _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rSig1 _ => ?_
    let ikA := (hgen_ok rA).choose
    obtain ⟨rA', hA_gen, hikA, -⟩ := (hgen_ok rA).choose_spec
    let ikB := (hgen_ok rB).choose
    obtain ⟨rB', hB_gen, hikB, -⟩ := (hgen_ok rB).choose_spec
    let spk := (hgen_ok rS).choose
    obtain ⟨rS', hS_gen, hspk, hspkC⟩ := (hgen_ok rS).choose_spec
    let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
    have hs1 : libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s1 :=
      (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose_spec.1
    let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
    obtain ⟨rSig1', hSig1⟩ := (hsign_ok ikB.private_key s1 rSig1).choose_spec
    have hσ₁ : ∃ s r r', libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₁, r') := ⟨s1, rSig1, rSig1', hs1, hSig1⟩
    let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
    rw [kem_correctness_unfold okAE pqDist, prEvent_liftM_bind_liftM_swap]
    let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, none⟩
    have hop_ot : ∀ R₀ : List U8,
        ((AKE.UAKE.opImpl proto tk .openT).run
          ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩).run ⟨R₀, []⟩ =
          ((if hasOPK then (some <$> (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)))
            else pure none) >>= fun rO? =>
           (liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= fun pq =>
           do
             let pkBytes ← encodeKEM pq.public_key
             let σ₂ ← codeSignAns P ikB.private_key pkBytes
             match σ₂ with
             | .error _ =>
               pure (((0, none),
                 ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩),
                 ⟨R₀, []⟩)
             | .ok σ₂' =>
               let opk? : Option ECKeyPair := rO?.map fun rO => (hgen_ok rO).choose
               do
                 let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                   state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
                 let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                   state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
                 let opr ← match opk? with
                   | none => pure none
                   | some k => some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC k.public_key) k)
                 let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                   ⟨opk?.map ecRep, pqRep pq, σ₂'⟩
                 let B := bundleOf prm tk σ₁ sO
                 pure (((0, some (.bundle B)),
                   ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                     [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩),
                   ⟨R₀, []⟩)) := by
      intro R₀
      simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
        stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
        stateT_run_get', stateT_run_set', pure_bind, bind_assoc]
      dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient, codeHooks,
        tk, ecRep, pqRep]
      cases hasOPK with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, stateT_run_lift', StateT.run_bind,
          StateT.run_pure, bind_assoc, pure_bind]
        apply rust_bind_congr; intro pq
        apply rust_bind_congr; intro pkBytes
        apply rust_bind_congr; intro σ₂
        cases σ₂ with
        | error _ =>
          simp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
            AKE.UAKE.recordOpt, List.nil_append, List.length_nil]
          rfl
        | ok σ₂' =>
          simp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
            AKE.UAKE.recordOpt, List.nil_append, List.length_nil, bind_assoc, pure_bind]
          rfl
      | true =>
        simp only [↓reduceIte, stateT_run_lift', StateT.run_bind, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine (rust_bind_left_assoc hcodeGen_eq _).trans ?_
        apply rust_bind_congr; intro rO
        obtain ⟨rO', hO_gen, -, -⟩ := (hgen_ok rO).choose_spec
        refine (rust_bind_eval_step (codeGenKey_eval rO _ rO' hO_gen) _).trans ?_
        apply rust_bind_congr; intro pq
        apply rust_bind_congr; intro pkBytes
        apply rust_bind_congr; intro σ₂
        cases σ₂ with
        | error _ =>
          simp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
            AKE.UAKE.recordOpt, List.nil_append, List.length_nil]
          rfl
        | ok σ₂' =>
          simp only [AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening,
            AKE.UAKE.recordOpt, List.nil_append, List.length_nil, bind_assoc, pure_bind]
          rfl
    have hfinish_ot : ∀ (opk? : Option ECKeyPair)
        (hopkV : ∀ k ∈ opk?, ECKeyPairValid k) (hopkC : ∀ k ∈ opk?, ECKeyPairClamped k)
        (R₀ : List U8) (pq : PQKeyPair) (hpq : PQKeyPairShape pq),
        Pr{let b ← (do
          let (_, r₁) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng R₀)
          let (res, _) ← liftResult (kem.KeyPublic.encapsulate bufCryptoRng pq.public_key r₁)
          match res with
          | .Ok (ss, ct) =>
              match ← liftResult (kem.KeySecret.decapsulate pq.secret_key ct) with
              | .Ok ss' => pure (decide (ss' = ss))
              | .Err _ => pure false
          | .Err _ => pure false : RustOracleComp unifSpec Bool)}[b = true] ≤
        Pr{let p ← (do
          let pkBytes ← encodeKEM pq.public_key
          let σ₂ ← codeSignAns P ikB.private_key pkBytes
          match σ₂ with
          | .error _ =>
            honestAfterOpenT pqDist prm hasOPK .oneTime cc tk (0, none)
              ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩ ⟨R₀, []⟩
          | .ok σ₂' =>
            do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
              let opr ← match opk? with
                | none => pure none
                | some k => some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC k.public_key) k)
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨opk?.map ecRep, pqRep pq, σ₂'⟩
              let B := bundleOf prm tk σ₁ sO
              honestAfterOpenT pqDist prm hasOPK .oneTime cc tk (0, some (.bundle B))
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩
                ⟨R₀, []⟩)}[Q p] := by
      intro opk? hopkV hopkC R₀ pq hpq
      have hlen : pq.public_key.key_data.data.length < Usize.max := by
        rw [hpq.2.2.1]
        exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
          (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
      obtain ⟨s2, hs2, -⟩ := exists_ok_of_spec
        (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key hlen)
      have henc2 : encodeKEM pq.public_key = pure s2 := by
        dsimp only [encodeKEM]; rw [hs2, liftResult_ok]
      rw [rust_bind_eval_step henc2, rust_bind_left_assoc (hcodeSign_eq _ _)]
      refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rSig2 _ => ?_
      obtain ⟨σ₂', rSig2', hSig2⟩ := hsign_ok ikB.private_key s2 rSig2
      have hσ₂ : ∃ s r r',
          kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key = .ok s ∧
          curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
            .ok (.Ok σ₂', r') := ⟨s2, rSig2, rSig2', hs2, hSig2⟩
      rw [rust_bind_eval_step (codeSignAns_eval _ _ rSig2 σ₂' rSig2' hSig2)]
      obtain ⟨spr, kpr, opr, cr, env, a, ss, ss', hnewS, hnewK, hO_lift, hgen, henc, hdec,
          hafter, hK0, hpart⟩ :=
        honest_after_openT_eval pqDist prm hasOPK .oneTime cc hX hXA hPkFrom hSkFrom
          hCtFrom hCtRef hEncL hDecL hS H hH hUuid hAddr hver ikA ikB spk opk? pq σ₁ σ₂'
          none R₀ hikA hikB hspk hspkC hopkV hopkC hpq hσ₁ hσ₂
      rw [hkem_body pq R₀ a.ekA a.r₁ a.r' ss a.agreement.kyber_ciphertext ss' hgen henc hdec]
      simp only [hnewS, hnewK, liftResult_ok, pure_bind]
      cases opk? with
      | none =>
        have hopr : opr = none := rust_pure_inj hO_lift.symm
        subst hopr
        dsimp only [uk, tk]
        erw [hafter]
        exact prEvent_pure_decide_le_pure (ss' = ss) (cr, env) Q (fun h => ⟨hK0, hpart h⟩)
      | some k =>
        dsimp only [uk, tk]
        erw [rust_bind_eval_step hO_lift, hafter]
        exact prEvent_pure_decide_le_pure (ss' = ss) (cr, env) Q (fun h => ⟨hK0, hpart h⟩)
    dsimp only [proto, P, uk, tk, ikA, ikB, spk, s1, σ₁, hgen_ok, hsign_ok] at hop_ot
    dsimp only
    refine prEvent_liftM_bind_mono (bufCoins 160) _ _ _ Q fun R₀ _ => ?_
    rw [rust_bind_left_assoc (hop_ot R₀)]
    cases hasOPK with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Option.map_none]
      refine le_trans ?_ (le_of_eq (prEvent_rust_bind_assoc _ _ _ Q).symm)
      refine prEvent_liftM_bind_mono pqDist _ _ _ Q fun pq hpq_mem => ?_
      have hrw : ((do
            let pkBytes ← encodeKEM pq.public_key
            let σ₂ ← codeSignAns P ikB.private_key pkBytes
            match σ₂ with
            | .error _ =>
              pure (((0, none),
                ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩),
                ⟨R₀, []⟩)
            | .ok σ₂' => do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨Option.map ecRep none, pqRep pq, σ₂'⟩
              let B := bundleOf prm tk σ₁ sO
              pure (((0, some (.bundle B)),
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, none), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩),
                ⟨R₀, []⟩)) >>= fun p =>
              honestAfterOpenT pqDist prm false .oneTime cc tk p.1.1 p.1.2 p.2) =
          (do
            let pkBytes ← encodeKEM pq.public_key
            let σ₂ ← codeSignAns P ikB.private_key pkBytes
            match σ₂ with
            | .error _ =>
              honestAfterOpenT pqDist prm false .oneTime cc tk (0, none)
                ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩ ⟨R₀, []⟩
            | .ok σ₂' => do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
              let opr ← pure none
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨Option.map ecRep none, pqRep pq, σ₂'⟩
              let B := bundleOf prm tk σ₁ sO
              honestAfterOpenT pqDist prm false .oneTime cc tk (0, some (.bundle B))
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩
                ⟨R₀, []⟩) := by
        simp only [bind_assoc]
        apply rust_bind_congr; intro pkBytes
        apply rust_bind_congr; intro σ₂
        cases σ₂ <;> simp only [bind_assoc, pure_bind]
      dsimp only [P, uk, tk, ikA, ikB, spk, s1, σ₁, hgen_ok, hsign_ok] at hrw
      erw [hrw]
      exact hfinish_ot none (by simp) (by simp) R₀ pq (hPQ pq hpq_mem)
    | true =>
      simp only [↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply]
      refine le_trans ?_ (le_of_eq (prEvent_rust_bind_assoc _ _ _ Q).symm)
      simp only [pure_bind, Option.map_some]
      refine le_prEvent_liftM_bind (bufCoins 160) _ Q _ fun rO _ => ?_
      refine le_trans ?_ (le_of_eq (prEvent_rust_bind_assoc _ _ _ Q).symm)
      let opk := (hgen_ok rO).choose
      obtain ⟨rO', hO_gen, hopkV, hopkC⟩ := (hgen_ok rO).choose_spec
      refine prEvent_liftM_bind_mono pqDist _ _ _ Q fun pq hpq_mem => ?_
      have hrw : ((do
            let pkBytes ← encodeKEM pq.public_key
            let σ₂ ← codeSignAns P ikB.private_key pkBytes
            match σ₂ with
            | .error _ =>
              pure (((0, none),
                ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩),
                ⟨R₀, []⟩)
            | .ok σ₂' => do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
              let opr ← some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC opk.public_key) opk)
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨Option.map ecRep (some opk), pqRep pq, σ₂'⟩
              let B := bundleOf prm tk σ₁ sO
              pure (((0, some (.bundle B)),
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩),
                ⟨R₀, []⟩)) >>= fun p =>
              honestAfterOpenT pqDist prm true .oneTime cc tk p.1.1 p.1.2 p.2) =
          (do
            let pkBytes ← encodeKEM pq.public_key
            let σ₂ ← codeSignAns P ikB.private_key pkBytes
            match σ₂ with
            | .error _ =>
              honestAfterOpenT pqDist prm true .oneTime cc tk (0, none)
                ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.dead, ⟨[]⟩, none, false⟩]⟩ ⟨R₀, []⟩
            | .ok σ₂' => do
              let spr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.signedRecordInst (prm.idEC spk.public_key) cc.tsS spk σ₁)
              let kpr ← liftResult (state.signed_prekey.GenericSignedPreKey.new.default
                state.kyberRecordInst (prm.idPQ pq.public_key) cc.tsK pq σ₂')
              let opr ← some <$> liftResult (state.prekey.PreKeyRecord.new (prm.idEC opk.public_key) opk)
              let sO : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes :=
                ⟨Option.map ecRep (some opk), pqRep pq, σ₂'⟩
              let B := bundleOf prm tk σ₁ sO
              honestAfterOpenT pqDist prm true .oneTime cc tk (0, some (.bundle B))
                ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk sO (spr, kpr, opr), ⟨[⟨.bundle B, 0⟩]⟩, none, false⟩]⟩
                ⟨R₀, []⟩) := by
        simp only [bind_assoc]
        apply rust_bind_congr; intro pkBytes
        apply rust_bind_congr; intro σ₂
        cases σ₂ <;> simp only [bind_assoc, pure_bind]
      dsimp only [P, uk, tk, ikA, ikB, spk, s1, σ₁, opk, hgen_ok, hsign_ok] at hrw
      erw [hrw]
      exact hfinish_ot (some opk)
        (fun k hk => by simp at hk; subst hk; exact hopkV)
        (fun k hk => by simp at hk; subst hk; exact hopkC)
        R₀ pq (hPQ pq hpq_mem)

/-- **Group 3 (`codeCompletes`):** under the headline contracts and `KyberDeltaCorrectAfterGenerate`,
`completionExp (compP okAE pqDist)` completes with probability at least `1 - δ`. Proved directly
over the joint `(pq, R₀)` distribution using Gate C theorems only. -/
theorem codeCompletes (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (δ : ℝ≥0) (hδ : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen δ) :
    1 - (δ : ℝ≥0∞) ≤
      rustRuntime.evalDist (completionExp (compP okAE pqDist) prm () hasOPK kind cc) {true} := by
  rw [rustRuntime_evalDist_true]
  have hcomp : completionExp (compP okAE pqDist) prm () hasOPK kind cc =
      (fun p => p.1.K0.isSome) <$> honestCodeRun pqDist prm hasOPK kind cc := by
    unfold completionExp honestCodeRun
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [hcomp, prEvent_map]
  exact (honest_code_run_bound pqDist prm hasOPK kind cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL hS H hH hUuid hAddr hver hPQ δ hδ).trans
    (prEvent_mono _ _ _ fun _ h => h.1)

/-- **Group 3 (`codeCompletes_pos`):** when `δ < 1`, the completion probability is strictly
positive. -/
theorem codeCompletes_pos (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (δ : ℝ≥0) (hδ : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen δ)
    (hδ_lt : (δ : ℝ) < 1) :
    0 < (rustRuntime.evalDist (completionExp (compP okAE pqDist) prm () hasOPK kind cc) {true}).toReal := by
  have hle := codeCompletes pqDist prm hasOPK kind cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL hS H hH hUuid hAddr hver hPQ δ hδ
  have hne : rustRuntime.evalDist (completionExp (compP okAE pqDist) prm () hasOPK kind cc) {true} ≠ ⊤ := by
    rw [rustRuntime_evalDist_true]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hreal := ENNReal.toReal_mono hne hle
  have hδ1 : (δ : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast hδ_lt.le
  rw [ENNReal.toReal_sub_of_le hδ1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal] at hreal
  linarith

/-- **Group 9 (`honest_partners`):** on the honest run at `compP okAE pqDist`, with probability at
least `1 - δ`, Alice's challenge session completes and is authentication-partnered under
`codePartnering` with Bob's completed responder session, with Bob's accept time no later than
Alice's. -/
theorem honest_partners (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (δ : ℝ≥0) (hδ : KyberDeltaCorrectAfterGenerate (compP okAE pqDist).withCodeKeygen δ) :
    1 - (δ : ℝ≥0∞) ≤
      Pr{let p ← honestCodeRun pqDist prm hasOPK kind cc}[
        p.1.K0.isSome = true ∧
        AKE.UAKE.authPartnered (codePartnering (compP okAE pqDist) prm () hasOPK kind cc)
          p.2.challenge.state p.1.challengeTr p.2.tSessions] :=
  honest_code_run_bound pqDist prm hasOPK kind cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef
    hEncL hDecL hS H hH hUuid hAddr hver hPQ δ hδ

/-- **Group 9 (`unsent_not_partner`):** under `codePartnering`, an uncompleted responder session
(`.awaiting` or `.dead`) or uncompleted initiator session (`.start` or `.sent`) is never a partner,
and completed sessions with distinct associated data are not partners. -/
theorem unsent_not_partner {Rand Msg C IdC IdK : Type} [DecidableEq Msg]
    (P : Params Rand Msg C IdC IdK) (prm : UParams codeTypes) (msg : Msg)
    (hasOPK : Bool) (kind : PrekeyKind) (cc : CodeConsts) :
    let π := codePartnering P prm msg hasOPK kind cc
    (∀ sa tk s h, ¬ π.partner sa (.awaiting tk s h)) ∧
    (∀ sa, ¬ π.partner sa .dead) ∧
    (∀ uk sb, ¬ π.partner (.start uk) sb) ∧
    (∀ uk av enc g sb, ¬ π.partner (.sent uk av enc g) sb) ∧
    (∀ uk av enc gA tk s h bv gB,
      Protocols.Models.PQXDHGen.aliceAD av ≠ Protocols.Models.PQXDHGen.bobAD bv →
      ¬ π.partner (.done uk av enc gA) (.done tk s h bv gB)) := by
  intro π
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sa tk s h ⟨sid, _, hB⟩
    simp [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapB,
      Protocols.Models.PQXDHGen.UAKE.bobSid] at hB
  · intro sa ⟨sid, _, hB⟩
    simp [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapB,
      Protocols.Models.PQXDHGen.UAKE.bobSid] at hB
  · intro uk sb ⟨sid, hA, _⟩
    simp [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapA,
      Protocols.Models.PQXDHGen.UAKE.aliceSid] at hA
  · intro uk av enc g sb ⟨sid, hA, _⟩
    simp [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapA,
      Protocols.Models.PQXDHGen.UAKE.aliceSid] at hA
  · intro uk av enc gA tk s h bv gB hne ⟨sid, hA, hB⟩
    simp only [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapA,
      Protocols.Models.PQXDHGen.UAKE.aliceSid, Option.map_eq_some_iff] at hA
    simp only [Protocols.Models.PQXDHGen.UAKE.EnvMap.mapB,
      Protocols.Models.PQXDHGen.UAKE.bobSid, Option.map_eq_some_iff] at hB
    obtain ⟨rA, -, hsidA⟩ := hA
    obtain ⟨rB, -, hsidB⟩ := hB
    have heq : (Protocols.Models.PQXDHGen.aliceAD av, rA.2.2) =
        (Protocols.Models.PQXDHGen.bobAD bv, rB.2) := hsidA.trans hsidB.symm
    exact hne (congrArg Prod.fst heq)

/-! ## Group 8 (part 2): Supported two-session last-resort replay setup trace (`replay_trace_supported`) -/

open Classical in
/-- Two-session last-resort setup and Alice-initiation trace at `replayP pqDist`: starts from
`⟨R₀, []⟩`, runs `setup`, opens two responder sessions via `.openT`, runs Alice's step to produce
`.initial w true`, and returns the resulting session inputs when both sessions are `.awaiting` on
the same `BobSession` with `used = []`. -/
def replaySetupTrace (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes) (cc : CodeConsts) :
    RustOracleComp unifSpec
      (Option (AliceLT codeTypes Unit × BobLT codeTypes ×
        Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes × Wire codeTypes ×
        List U8 × ℕ × ℕ ×
        AKE.UAKE.Transcript (UMsg codeTypes Bool) ×
        AKE.UAKE.Transcript (UMsg codeTypes Bool))) := do
  let P := replayP pqDist
  let proto := uakeCode P prm () false .lastResort cc
  let R₀ ← (liftM P.coins : RustOracleComp unifSpec (List U8))
  (do
    let (uk, tk) ← proto.setup
    let rU ← proto.U.init uk
    let (trU, clk) := AKE.UAKE.recordOpt ⟨[]⟩ rU.opening 0
    let env₀ : AKE.UAKE.Env proto := ⟨clk, ⟨rU.state, trU⟩, false, []⟩
    let prog : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        ((ℕ × Option (UMsg codeTypes Bool)) × (ℕ × Option (UMsg codeTypes Bool)) ×
          (UMsg codeTypes Bool ⊕ Unit)) := do
      let o₀ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr .openT))
      let o₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr .openT))
      let r₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
        (Sum.inr (.stepChallenge (fitGuard (.confirmation true) (o₀.2.getD (.confirmation true))))))
      pure (o₀, o₁, r₁)
    let ((o₀, o₁, r₁), env) ← (simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk) prog).run env₀
    let st ← get
    match env.tSessions[o₀.1]?, env.tSessions[o₁.1]?, r₁ with
    | some t₀, some t₁, .inl (.initial w true) =>
        match t₀.state, t₁.state with
        | .awaiting _ s₀ _, .awaiting _ s₁ _ =>
            if st.used = [] ∧ s₀ = s₁ then
              pure (some (uk, tk, s₀, w, st.gen, o₀.1, o₁.1, t₀.transcript, t₁.transcript))
            else pure none
        | _, _ => pure none
    | _, _, _ => pure none).run' ⟨R₀, []⟩

open Classical in
/-- **Group 8 (`replay_trace_supported`):** starting from an empty replay store under
`replayP pqDist` (`kind = .lastResort`, `hasOPK = false`, completion hypotheses with `δ < 1`),
opening two sessions via `.openT` (`sid₀ = 0 ≠ 1 = sid₁`, both `.awaiting tk s ()`, `used = []`)
and running Alice's step reaches with probability `≥ 1 - δ > 0` an event satisfying both
`bobTry … = .ok (some bv)` and `replayKey w = some rk`, witnessing non-vacuity of all four replay
theorems. -/
theorem replay_trace_supported (pqDist : ProbComp PQKeyPair) (prm : UParams codeTypes)
    (cc : CodeConsts)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hS : SignatureContracts) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) (hAddr : AddressFitsInMemory prm.a ∧ AddressFitsInMemory prm.b)
    (hver : prm.version ≠ protocol.CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION)
    (hPQ : ∀ kp ∈ support pqDist, PQKeyPairShape kp)
    (δ : ℝ≥0) (hδ : KyberDeltaCorrectAfterGenerate (replayP pqDist).withCodeKeygen δ)
    (hδ_lt : (δ : ℝ) < 1) :
    let Good := fun res =>
      match res with
      | none => False
      | some (uk, tk, s, w, R₁, sid₀, sid₁, tr₀, tr₁) =>
          sid₀ = 0 ∧ sid₁ = 1 ∧ sid₀ ≠ sid₁ ∧
          ∃ bv rk,
            bobTry (codeOps (replayP pqDist).withCodeKeygen) prm tk s w = .ok (some bv) ∧
            replayKey w = some rk ∧
            (∀ p ∈ support (((simulateQ (AKE.UAKE.oracleImpl
                (ProbCompLift.ofMonadLift (StateT (CodeShared (List U8)) ProbComp))
                (uakeSim prm (storeHooks (replayP pqDist) prm () false .lastResort)) tk)
                (do
                  let a₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec codeTypes.Key (UMsg codeTypes Bool))
                    (Sum.inr (.stepT 0 (.initial w true))))
                  let a₂ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec codeTypes.Key (UMsg codeTypes Bool))
                    (Sum.inr (.stepT 1 (.initial w true))))
                  pure (a₁, a₂))).run
                ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
                  [⟨.awaiting tk s (), tr₀, none, false⟩, ⟨.awaiting tk s (), tr₁, none, false⟩]⟩).run
                ⟨R₁, []⟩),
              p.1.1 = (.inl (.confirmation true), .inr ()) ∧ p.2.used = [rk])
    1 - (δ : ℝ≥0∞) ≤ Pr{let x ← replaySetupTrace pqDist prm cc}[Good x] ∧
    0 < (Pr{let x ← replaySetupTrace pqDist prm cc}[Good x]).toReal ∧
    ∃ x ∈ support (replaySetupTrace pqDist prm cc), Good x := by
  intro Good
  let P := replayP pqDist
  let proto := uakeCode P prm () false .lastResort cc
  have hgen_ok : ∀ r : List U8,
      ∃ (kp : ECKeyPair) (r' : List U8),
        curve.KeyPair.generate bufRng bufCryptoRng r = .ok (kp, r') ∧
        ECKeyPairValid kp ∧ ECKeyPairClamped kp :=
    codeGenKey_buf_eq pqDist tagAE hX
  have hsign_ok : ∀ sk bs r,
      ∃ (σ : Slice U8) (r' : List U8),
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r = .ok (.Ok σ, r') :=
    codeSignAns_buf_eq hS.signTotal
  have hcodeGen_eq : codeGenKey P =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (kp, _) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng r)
          pure (ecRep kp)) := rfl
  have hcodeSign_eq : ∀ sk bs, codeSignAns P sk bs =
      ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun r =>
        do
          let (res, _) ← liftResult (curve.PrivateKey.calculate_signature bufCryptoRng bufRng sk bs r)
          match res with
          | .Ok σ => pure (.ok σ)
          | .Err e => do
              let e' ← liftResult (error.SignalProtocolError.Insts.CoreConvertFromCurveError.from e)
              pure (.error e')) := by
    intro sk bs
    simp only [codeSignAns, signBytes, bind_assoc]; rfl
  have hbound : 1 - (δ : ℝ≥0∞) ≤ Pr{let x ← replaySetupTrace pqDist prm cc}[Good x] := by
    have hkem : 1 - (δ : ℝ≥0∞) ≤
        Pr{let b ← KEMScheme.correctnessExperiment (kyberKemAfterGenerate P.withCodeKeygen)}[b = true] := by
      have h1 := KEMScheme.one_sub_le_probOutput_of_deltaCorrect hδ
      rw [rustRuntime_evalDist_true] at h1
      exact h1
    refine hkem.trans ?_
    have htrace_unfold : replaySetupTrace pqDist prm cc =
        ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun R₀ =>
         (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rA =>
         (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rB =>
         (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rS =>
         (liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= fun rSig1 =>
         (liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= fun pq =>
         let ikA := (hgen_ok rA).choose
         let ikB := (hgen_ok rB).choose
         let spk := (hgen_ok rS).choose
         let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
         let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
         let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
         do
           let pkBytes ← encodeKEM pq.public_key
           let σ₂ ← codeSignAns P ikB.private_key pkBytes
           let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, some (pqRep pq, σ₂)⟩
           (do
             let rU ← proto.U.init uk
             let (trU, clk) := AKE.UAKE.recordOpt ⟨[]⟩ rU.opening 0
             let env₀ : AKE.UAKE.Env proto := ⟨clk, ⟨rU.state, trU⟩, false, []⟩
             let prog : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
                 ((ℕ × Option (UMsg codeTypes Bool)) × (ℕ × Option (UMsg codeTypes Bool)) ×
                   (UMsg codeTypes Bool ⊕ Unit)) := do
               let o₀ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
                 (Sum.inr .openT))
               let o₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
                 (Sum.inr .openT))
               let r₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
                 (Sum.inr (.stepChallenge (fitGuard (.confirmation true) (o₀.2.getD (.confirmation true))))))
               pure (o₀, o₁, r₁)
             let ((o₀, o₁, r₁), env) ← (simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk) prog).run env₀
             let st ← get
             match env.tSessions[o₀.1]?, env.tSessions[o₁.1]?, r₁ with
             | some t₀, some t₁, .inl (.initial w true) =>
                 match t₀.state, t₁.state with
                 | .awaiting _ s₀ _, .awaiting _ s₁ _ =>
                     if st.used = [] ∧ s₀ = s₁ then
                       pure (some (uk, tk, s₀, w, st.gen, o₀.1, o₁.1, t₀.transcript, t₁.transcript))
                     else pure none
                 | _, _ => pure none
             | _, _, _ => pure none).run' ⟨R₀, []⟩) := by
      unfold replaySetupTrace
      change ((liftM (bufCoins 160) : RustOracleComp unifSpec (List U8)) >>= _) = _
      apply rust_bind_congr; intro R₀
      simp only [StateT.run'_eq, StateT.run_bind, map_bind]
      dsimp only [uakeCode, uakeSim, codeHooks]
      simp only [stateT_run_lift', bind_assoc, pure_bind]
      have hcg : codeGenKey (replayP pqDist) = _ := hcodeGen_eq
      refine (rust_bind_left_assoc hcg _).trans ?_
      apply rust_bind_congr; intro rA
      obtain ⟨rA', hA_gen, -, -⟩ := (hgen_ok rA).choose_spec
      refine (rust_bind_eval_step (codeGenKey_eval rA _ rA' hA_gen) _).trans ?_
      refine (rust_bind_left_assoc hcg _).trans ?_
      apply rust_bind_congr; intro rB
      obtain ⟨rB', hB_gen, -, -⟩ := (hgen_ok rB).choose_spec
      refine (rust_bind_eval_step (codeGenKey_eval rB _ rB' hB_gen) _).trans ?_
      refine (rust_bind_left_assoc hcg _).trans ?_
      apply rust_bind_congr; intro rS
      obtain ⟨rS', hS_gen, -, -⟩ := (hgen_ok rS).choose_spec
      refine (rust_bind_eval_step (codeGenKey_eval rS _ rS' hS_gen) _).trans ?_
      have hs1 : libsignal_core.curve.PublicKey.serialize (hgen_ok rS).choose.public_key =
          .ok (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
            (hgen_ok rS).choose.public_key)).choose :=
        (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
          (hgen_ok rS).choose.public_key)).choose_spec.1
      have henc1 : encodeEC (ecRep (hgen_ok rS).choose).1 =
          pure (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec
            (hgen_ok rS).choose.public_key)).choose :=
        (congrArg liftResult hs1).trans (liftResult_ok _)
      refine (rust_bind_eval_step henc1 _).trans ?_
      have hcs : ∀ sk bs, codeSignAns (replayP pqDist) sk bs = _ := hcodeSign_eq
      refine (rust_bind_left_assoc (hcs _ _) _).trans ?_
      apply rust_bind_congr; intro rSig1
      obtain ⟨rSig1', hSig1⟩ := (hsign_ok (hgen_ok rB).choose.private_key _ rSig1).choose_spec
      dsimp only [ecRep]
      refine (rust_bind_eval_step (codeSignAns_eval _ _ rSig1 _ rSig1' hSig1) _).trans ?_
      change ((liftM pqDist : RustOracleComp unifSpec PQKeyPair) >>= _) = _
      apply rust_bind_congr; intro pq
      apply rust_bind_congr; intro pkBytes
      apply rust_bind_congr; intro σ₂
      rfl
    rw [htrace_unfold]
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Good _ fun rA _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Good _ fun rB _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Good _ fun rS _ => ?_
    rw [prEvent_liftM_bind_liftM_swap]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Good _ fun rSig1 _ => ?_
    have hkem_u : KEMScheme.correctnessExperiment (kyberKemAfterGenerate P.withCodeKeygen) = _ :=
      kem_correctness_unfold tagAE pqDist
    rw [hkem_u]
    rw [prEvent_liftM_bind_liftM_swap]
    refine prEvent_liftM_bind_mono (bufCoins 160) _ _ _ Good fun R₀ _ => ?_
    refine prEvent_liftM_bind_mono pqDist _ _ _ Good fun pq hpq_mem => ?_
    have hpq : PQKeyPairShape pq := hPQ pq hpq_mem
    have hlen : pq.public_key.key_data.data.length < Usize.max := by
      rw [hpq.2.2.1]
      exact Nat.lt_of_lt_of_le (by decide : 1568 < 1600)
        (nat_le_usize_max_of_le_u32 (by simp [U32.max]; scalar_tac))
    obtain ⟨s2, hs2, -⟩ := exists_ok_of_spec
      (kem.Key.serialize_spec kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key hlen)
    have henc2 : encodeKEM pq.public_key = pure s2 := by
      dsimp only [encodeKEM]; rw [hs2, liftResult_ok]
    rw [rust_bind_eval_step henc2, rust_bind_left_assoc (hcodeSign_eq _ _)]
    refine le_prEvent_liftM_bind (bufCoins 160) _ Good _ fun rSig2 _ => ?_
    let ikA := (hgen_ok rA).choose
    obtain ⟨rA', hA_gen, hikA, -⟩ := (hgen_ok rA).choose_spec
    let ikB := (hgen_ok rB).choose
    obtain ⟨rB', hB_gen, hikB, -⟩ := (hgen_ok rB).choose_spec
    let spk := (hgen_ok rS).choose
    obtain ⟨rS', hS_gen, hspk, hspkC⟩ := (hgen_ok rS).choose_spec
    let s1 := (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose
    have hs1 : libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s1 :=
      (exists_ok_of_spec (libsignal_core.curve.PublicKey.serialize_spec spk.public_key)).choose_spec.1
    let σ₁ := (hsign_ok ikB.private_key s1 rSig1).choose
    obtain ⟨rSig1', hSig1⟩ := (hsign_ok ikB.private_key s1 rSig1).choose_spec
    have hσ₁ : ∃ s r r', libsignal_core.curve.PublicKey.serialize spk.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₁, r') := ⟨s1, rSig1, rSig1', hs1, hSig1⟩
    obtain ⟨σ₂, rSig2', hSig2⟩ := hsign_ok ikB.private_key s2 rSig2
    have hσ₂ : ∃ s r r',
        kem.Key.serialize kem.Public.Insts.Libsignal_protocolKemKeyKind pq.public_key = .ok s ∧
        curve.PrivateKey.calculate_signature bufCryptoRng bufRng ikB.private_key s r =
          .ok (.Ok σ₂, r') := ⟨s2, rSig2, rSig2', hs2, hSig2⟩
    rw [rust_bind_eval_step (codeSignAns_eval _ _ rSig2 σ₂ rSig2' hSig2)]
    obtain ⟨spr, kpr, opr, a, b, ss, ss', rec', hnewS, hnewK, hnewO, hBfit, hAstep, hgen, henc,
        hdec, -, hBtry, hrk, -⟩ :=
      honest_code_draw_ok tagAE pqDist prm cc hX hXA hPkFrom hSkFrom hCtFrom hCtRef hEncL hDecL
        hS H hH hUuid hAddr hver ikA ikB spk none pq σ₁ σ₂
        (some (pqRep pq, .ok σ₂)) R₀ hikA hikB hspk hspkC (by simp) (by simp) hpq hσ₁ hσ₂
    have hopr_none : opr = none := by
      have h0 : Result.ok none = Result.ok opr := hnewO
      exact result_ok_inj h0.symm
    subst hopr_none
    -- Evaluate both the KEM body and the deterministic 3-query trace.
    have hkem_pt : (do
          let (_, r₁) ← liftResult (curve.KeyPair.generate bufRng bufCryptoRng R₀)
          let (res, _) ← liftResult (kem.KeyPublic.encapsulate bufCryptoRng pq.public_key r₁)
          match res with
          | .Ok (ss₀, ct₀) =>
              match ← liftResult (kem.KeySecret.decapsulate pq.secret_key ct₀) with
              | .Ok ss₀' => pure (decide (ss₀' = ss₀))
              | .Err _ => pure false
          | .Err _ => pure false : RustOracleComp unifSpec Bool) =
        pure (decide (ss' = ss)) := by
      simp only [hgen, henc, hdec, liftResult_ok, pure_bind]
    rw [hkem_pt]
    let uk : AliceLT codeTypes Unit := ⟨ecRep ikA, ikB.public_key, ()⟩
    let tk : BobLT codeTypes := ⟨ecRep ikB, ecRep spk, .ok σ₁, some (pqRep pq, .ok σ₂)⟩
    let s : Protocols.Models.PQXDHGen.UAKE.BobSession codeTypes := ⟨none, pqRep pq, σ₂⟩
    let h : BobRecords := (spr, kpr, none)
    let B : Bundle codeTypes := bundleOf prm tk σ₁ s
    let w : Wire codeTypes := wireOf prm B (aliceRep a)
    let encA : Ans codeTypes (Slice U8 × Slice U8) := (codeEncaps bufCryptoRng B.kyber a.r₁).1
    let trB₀ : AKE.UAKE.Transcript (UMsg codeTypes Bool) := ⟨[⟨.bundle B, 0⟩]⟩
    let trB₁ : AKE.UAKE.Transcript (UMsg codeTypes Bool) := ⟨[⟨.bundle B, 1⟩]⟩
    let trA₁ : AKE.UAKE.Transcript (UMsg codeTypes Bool) := ⟨[⟨.bundle B, 2⟩, ⟨.initial w true, 3⟩]⟩
    let env₀ : AKE.UAKE.Env proto := ⟨0, ⟨AliceState.start uk, ⟨[]⟩⟩, false, []⟩
    let env₁ : AKE.UAKE.Env proto :=
      ⟨1, ⟨AliceState.start uk, ⟨[]⟩⟩, false, [⟨.awaiting tk s h, trB₀, none, false⟩]⟩
    let env₂ : AKE.UAKE.Env proto :=
      ⟨2, ⟨AliceState.start uk, ⟨[]⟩⟩, false,
        [⟨.awaiting tk s h, trB₀, none, false⟩, ⟨.awaiting tk s h, trB₁, none, false⟩]⟩
    let env₃ : AKE.UAKE.Env proto :=
      ⟨4, ⟨.sent uk (aliceRep a) encA none, trA₁⟩, false,
        [⟨.awaiting tk s h, trB₀, none, false⟩, ⟨.awaiting tk s h, trB₁, none, false⟩]⟩
    have hfg1 : fitGuard (.confirmation true) ((some (.bundle B)).getD (.confirmation true)) = .bundle B :=
      fitGuard_eq_self hBfit
    have hstepQ : ∀ {β : Type} (q : AKE.UAKE.Op (UMsg codeTypes Bool))
        (k : (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool)).Range (Sum.inr q) →
          OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool)) β)
        (e : AKE.UAKE.Env proto) (st : CodeShared (List U8)),
        ((simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk)
          (liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool)) (Sum.inr q)) >>= k)).run e).run st =
        ((AKE.UAKE.opImpl proto tk q).run e).run st >>= fun p =>
          ((simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk) (k p.1.1)).run p.1.2).run p.2 :=
      fun q k e st => by
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind]; rfl
    have hnewS' : state.signed_prekey.GenericSignedPreKey.new.default state.signedRecordInst
        (prm.idEC spk.public_key) cc.tsS spk σ₁ = .ok spr := hnewS
    have hnewK' : state.signed_prekey.GenericSignedPreKey.new.default state.kyberRecordInst
        (prm.idPQ pq.public_key) cc.tsK pq σ₂ = .ok kpr := hnewK
    have hq1 : ((AKE.UAKE.opImpl proto tk .openT).run env₀).run ⟨R₀, []⟩ =
        pure (((0, some (.bundle B)), env₁), ⟨R₀, []⟩) := by
      simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
        stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
        stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₀]
      dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient,
        codeHooks, tk, ecRep, pqRep]
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_run_lift', StateT.run_bind, StateT.run_pure,
        pure_bind, bind_assoc, hnewS', hnewK', liftResult_ok, AKE.UAKE.Party.InitResult.state,
        AKE.UAKE.Party.InitResult.opening, AKE.UAKE.recordOpt, List.nil_append, List.length_nil]
      rfl
    have hq2 : ((AKE.UAKE.opImpl proto tk .openT).run env₁).run ⟨R₀, []⟩ =
        pure (((1, some (.bundle B)), env₂), ⟨R₀, []⟩) := by
      simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
        stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
        stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₁]
      dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.recipient,
        codeHooks, tk, ecRep, pqRep]
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_run_lift', StateT.run_bind, StateT.run_pure,
        pure_bind, bind_assoc, hnewS', hnewK', liftResult_ok, AKE.UAKE.Party.InitResult.state,
        AKE.UAKE.Party.InitResult.opening, AKE.UAKE.recordOpt, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil]
      rfl
    have hAstep' : Protocols.PQXDH.aliceStep EntryPoints.extracted bufRng bufCryptoRng prm.a prm.b
        (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
        (.Ok none) (bundleFrom cc B) R₀ = .ok (.ok a, a.r') := hAstep
    have hq3 : ((AKE.UAKE.opImpl proto tk (.stepChallenge (.bundle B))).run env₂).run ⟨R₀, []⟩ =
        pure ((.inl (.initial w true), env₃), ⟨a.r', []⟩) := by
      simp only [AKE.UAKE.opImpl, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
        stateT_run_lift', get, MonadStateOf.get, getThe, set, MonadStateOf.set,
        stateT_run_get', stateT_run_set', StateT.run_pure, pure_bind, bind_assoc, env₂,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [proto, uakeCode, uakeSim, Protocols.Models.PQXDHGen.UAKE.initiator, codeHooks]
      simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, stateT_run_lift',
        get, MonadStateOf.get, getThe, set, MonadStateOf.set, stateT_run_get', stateT_run_set',
        StateT.run_pure, pure_bind, bind_assoc]
      rw [show Protocols.PQXDH.aliceStep EntryPoints.extracted P.rngInst P.cryptoRngInst prm.a prm.b
          (.Ok (decide (B.identity = uk.pin))) (.Ok (identityKeyPairOf ⟨uk.ik.1, uk.ik.2⟩))
          (.Ok none) (bundleFrom cc B) R₀ = .ok (.ok a, a.r') from hAstep']
      simp only [liftResult_ok, pure_bind, P, replayP, compP, bufParams, tagAE, liftM_pure,
        AKE.UAKE.recordOne, List.nil_append, List.cons_append]
      rfl
    have heval : (do
          let rU ← proto.U.init uk
          let (trU, clk) := AKE.UAKE.recordOpt ⟨[]⟩ rU.opening 0
          let env₀' : AKE.UAKE.Env proto := ⟨clk, ⟨rU.state, trU⟩, false, []⟩
          let prog : OracleComp (unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
              ((ℕ × Option (UMsg codeTypes Bool)) × (ℕ × Option (UMsg codeTypes Bool)) ×
                (UMsg codeTypes Bool ⊕ Unit)) := do
            let o₀ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
              (Sum.inr .openT))
            let o₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
              (Sum.inr .openT))
            let r₁ ← liftM (OracleSpec.query (spec := unifSpec + AKE.UAKE.oracleSpec Key (UMsg codeTypes Bool))
              (Sum.inr (.stepChallenge (fitGuard (.confirmation true) (o₀.2.getD (.confirmation true))))))
            pure (o₀, o₁, r₁)
          let ((o₀, o₁, r₁), env) ← (simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk) prog).run env₀'
          let st ← get
          match env.tSessions[o₀.1]?, env.tSessions[o₁.1]?, r₁ with
          | some t₀, some t₁, .inl (.initial w' true) =>
              match t₀.state, t₁.state with
              | .awaiting _ s₀ _, .awaiting _ s₁ _ =>
                  if st.used = [] ∧ s₀ = s₁ then
                    pure (some (uk, tk, s₀, w', st.gen, o₀.1, o₁.1, t₀.transcript, t₁.transcript))
                  else pure none
              | _, _ => pure none
          | _, _, _ => pure none).run' ⟨R₀, []⟩ =
        pure (some (uk, tk, s, w, a.r', 0, 1, trB₀, trB₁)) := by
      have hUi : proto.U.init uk = pure (.waitForMsg (AliceState.start uk)) := rfl
      simp only [StateT.run'_eq, StateT.run_bind, hUi, StateT.run_pure, pure_bind, map_bind,
        AKE.UAKE.Party.InitResult.state, AKE.UAKE.Party.InitResult.opening, AKE.UAKE.recordOpt]
      change (((simulateQ (AKE.UAKE.oracleImpl (codeLift (List U8)) proto tk) _).run env₀).run ⟨R₀, []⟩ >>= _) = _
      rw [hstepQ, hq1]; erw [pure_bind]; dsimp only
      rw [hstepQ, hq2]; erw [pure_bind]; dsimp only
      rw [hfg1, hstepQ, hq3]; erw [pure_bind]; dsimp only
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, get, MonadStateOf.get, getThe,
        stateT_run_get', env₃, List.getElem?_cons_zero, List.getElem?_cons_succ, and_self,
        ↓reduceIte, map_pure]
    dsimp only [uk, tk, ikA, ikB, spk, s1, σ₁] at heval
    dsimp only
    erw [heval]
    refine prEvent_pure_decide_le_pure (ss' = ss) (some (uk, tk, s, w, a.r', 0, 1, trB₀, trB₁))
      Good fun _ => ?_
    refine ⟨rfl, rfl, by decide, bobRep b, (prm.idPQ pq.public_key, prm.idEC spk.public_key, a.ekA.public_key),
      hBtry, hrk, ?_⟩
    intro p hp
    have hrep := replay_second_session_rejected pqDist prm uk tk s w (bobRep b)
      (prm.idPQ pq.public_key, prm.idEC spk.public_key, a.ekA.public_key) a.r' trB₀ trB₁
      hBtry hrk p hp
    exact ⟨hrep.1, hrep.2.2.2⟩
  have hne : Pr{let x ← replaySetupTrace pqDist prm cc}[Good x] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  have hpos : 0 < (Pr{let x ← replaySetupTrace pqDist prm cc}[Good x]).toReal := by
    have hreal := ENNReal.toReal_mono hne hbound
    have hδ1 : (δ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hδ_lt.le
    rw [ENNReal.toReal_sub_of_le hδ1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal] at hreal
    linarith
  have hsupp : ∃ x ∈ support (replaySetupTrace pqDist prm cc), Good x :=
    exists_mem_support_of_prEvent_pos (replaySetupTrace pqDist prm cc) Good hpos
  exact ⟨hbound, hpos, hsupp⟩

end

/-! ## Computable fresh-input witness

`codeFreshIn` runs: on the empty list it returns a part with no fourth value, and on the list that
holds the first candidate it returns the second candidate. Both checks fail to elaborate if
`codeFreshIn` is not computable. -/

#guard (gInBytes (codeFreshIn [])).2.2.2 = none
#guard gInBytes (codeFreshIn [natToGIn 0]) = gInBytes (natToGIn 1)

/-! ## Axiom checks for all mandatory fixtures -/

/--
info: 'Protocols.PQXDH.Fixtures.rngTotal_buf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rngTotal_buf

/--
info: 'Protocols.PQXDH.Fixtures.coinsDrawsUniform_buf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coinsDrawsUniform_buf

/--
info: 'Protocols.PQXDH.Fixtures.coinsDrawsFresh_buf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coinsDrawsFresh_buf

/--
info: 'Protocols.PQXDH.Fixtures.not_coinsDrawsFresh_buf_le_192' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_coinsDrawsFresh_buf_le_192

/--
info: 'Protocols.PQXDH.Fixtures.not_coinsDrawsFresh_buf_160' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_coinsDrawsFresh_buf_160

/--
info: 'Protocols.PQXDH.Fixtures.mixedSchedule_buf_192' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedSchedule_buf_192

/--
info: 'Protocols.PQXDH.Fixtures.mixedProbe_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedProbe_bound

/--
info: 'Protocols.PQXDH.Fixtures.mixedProbe_advantage_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedProbe_advantage_zero

/--
info: 'Protocols.PQXDH.Fixtures.fitGuard_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms fitGuard_fits

/--
info: 'Protocols.PQXDH.Fixtures.fitGuard_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms fitGuard_eq_self

/--
info: 'Protocols.PQXDH.Fixtures.guardedHonestA_within' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms guardedHonestA_within

/--
info: 'Protocols.PQXDH.Fixtures.guardedHonestA_fitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms guardedHonestA_fitting

/--
info: 'Protocols.PQXDH.Fixtures.idleA_fitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms idleA_fitting

/--
info: 'Protocols.PQXDH.Fixtures.guardedHonestA_eq_honestA_on_fitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms guardedHonestA_eq_honestA_on_fitting

/--
info: 'Protocols.PQXDH.Fixtures.fixturePQ_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixturePQ_shape

/--
info: 'Protocols.PQXDH.Fixtures.toyPrm_addrFits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms toyPrm_addrFits

/--
info: 'Protocols.PQXDH.Fixtures.toy_pqKeyShape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_pqKeyShape

/--
info: 'Protocols.PQXDH.Fixtures.extractedContracts_buf' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 uuid.parser.Uuid.try_parse,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.SharedSecret.as_bytes,
 x25519_dalek.x25519.StaticSecret.diffie_hellman,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromArrayU832.from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms extractedContracts_buf

/--
info: 'Protocols.PQXDH.Fixtures.toy_extractedKEMContracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPrivateKey,
 libcrux_ml_kem.types.MlKemPublicKey,
 libcrux_ml_kem.mlkem1024.kyber.decapsulate,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPrivateKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_extractedKEMContracts

/--
info: 'Protocols.PQXDH.Fixtures.jointSat_dh' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms jointSat_dh

/--
info: 'Protocols.PQXDH.Fixtures.jointSat_kem' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms jointSat_kem

/--
info: 'Protocols.PQXDH.Fixtures.jointSat_noLostMass' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms jointSat_noLostMass

/--
info: 'Protocols.PQXDH.Fixtures.eps_one_premises' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms eps_one_premises

/--
info: 'Protocols.PQXDH.Fixtures.jointSat_dh_eps' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms jointSat_dh_eps

/--
info: 'Protocols.PQXDH.Fixtures.jointSat_kem_eps' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms jointSat_kem_eps

/--
info: 'Protocols.PQXDH.Fixtures.codeExp_idle_noFault' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms codeExp_idle_noFault

/--
info: 'Protocols.PQXDH.Fixtures.extracted_rhs_lt_half_dh_oneTime' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms extracted_rhs_lt_half_dh_oneTime

/--
info: 'Protocols.PQXDH.Fixtures.extracted_rhs_lt_half_dh_lastResort' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms extracted_rhs_lt_half_dh_lastResort

/--
info: 'Protocols.PQXDH.Fixtures.extracted_rhs_lt_half_kem_oneTime' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms extracted_rhs_lt_half_kem_oneTime

/--
info: 'Protocols.PQXDH.Fixtures.extracted_rhs_lt_half_kem_lastResort' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms extracted_rhs_lt_half_kem_lastResort

/--
info: 'Protocols.PQXDH.Fixtures.genFresh_zero_buffer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms genFresh_zero_buffer

/--
info: 'Protocols.PQXDH.Fixtures.twoDrawAttack_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoDrawAttack_bound

/--
info: 'Protocols.PQXDH.Fixtures.twoDrawAttack_advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 libcrux_ml_kem.types.MlKemCiphertext,
 libcrux_ml_kem.types.MlKemPublicKey,
 x25519_dalek.x25519.PublicKey,
 x25519_dalek.x25519.StaticSecret,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 libcrux_ml_kem.mlkem1024.kyber.encapsulate,
 x25519_dalek.x25519.PublicKey.as_bytes,
 x25519_dalek.x25519.StaticSecret.to_bytes,
 libcrux_ml_kem.types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref,
 libcrux_ml_kem.types.MlKemPublicKey.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
 x25519_dalek.x25519.PublicKey.Insts.CoreConvertFromSharedAStaticSecret.from,
 x25519_dalek.x25519.StaticSecret.Insts.CoreConvertFromArrayU832.from]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoDrawAttack_advantage

/--
info: 'Protocols.PQXDH.Fixtures.invertA_within' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms invertA_within

/--
info: 'Protocols.PQXDH.Fixtures.invertA_fitting' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms invertA_fitting

/--
info: 'Protocols.PQXDH.Fixtures.invertA_recovers_spk' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms invertA_recovers_spk

/--
info: 'Protocols.PQXDH.Fixtures.invertA_premises' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms invertA_premises

/--
info: 'Protocols.PQXDH.Fixtures.tagAE_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tagAE_perfectlyCorrect

/--
info: 'Protocols.PQXDH.Fixtures.replay_second_session_rejected' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms replay_second_session_rejected

/--
info: 'Protocols.PQXDH.Fixtures.bad_then_genuine_accepted' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms bad_then_genuine_accepted

/--
info: 'Protocols.PQXDH.Fixtures.noStore_accepts_replay' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms noStore_accepts_replay

/--
info: 'Protocols.PQXDH.Fixtures.replay_cross_stage_rejected' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms replay_cross_stage_rejected

/--
info: 'Protocols.PQXDH.Fixtures.okAE_perfectlyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms okAE_perfectlyCorrect

/--
info: 'Protocols.PQXDH.Fixtures.codeCompletes' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms codeCompletes

/--
info: 'Protocols.PQXDH.Fixtures.codeCompletes_pos' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms codeCompletes_pos

/--
info: 'Protocols.PQXDH.Fixtures.honest_partners' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms honest_partners

/--
info: 'Protocols.PQXDH.Fixtures.unsent_not_partner' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms unsent_not_partner

/--
info: 'Protocols.PQXDH.Fixtures.replay_trace_supported' depends on axioms: [propext,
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
 SharedBScalar.Insts.CoreOpsArithMulSharedAEdwardsBasepointTableEdwardsPoint.mul,
 alloc.vec.Vec.pop,
 alloc.vec.Vec.remove,
 bytes.buf.uninit_slice.UninitSlice,
 core.num.niche_types.NonZeroU8Inner,
 core.num.nonzero.NonZero,
 curve25519_dalek.scalar.Scalar.from_bytes_mod_order,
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
 curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg,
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
#print axioms replay_trace_supported
end Protocols.PQXDH.Fixtures

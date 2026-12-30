/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.FG.Security
import Protocols.PQXDH.FG.Security
import ProtocolsTest.PQXDH.CodeSecurityFixtures
import ProtocolsTest.PQXDH.FaultFixtures

/-!
# Fixtures for the Fiedler–Günther PQXDH key-indistinguishability theorems

Every named fixture theorem in this file has zero `sorry` and zero `sorryAx` in its axiom
closure (checked individually in `ProtocolsTest/PQXDH/FGAxioms.lean`):

* **Group 1 (Joint satisfiability, honest completion, and non-triviality):**
  - `fg_jointSat_model`: satisfies `FGThm51Reqs` (and `FGThm52Reqs`), `A.Within β`, and
    `β.tests ≤ 1` on the parametric toy instance `fgToyOps M Key`.
  - `fg_jointSat_code`: conditional joint satisfiability — given the extraction-boundary contracts
    taken as arguments (outside-crate contracts `X25519SecretContract`, `X25519AgreementContract`,
    the seven `Libcrux*` contracts, and `UuidTryParseTotal`, plus opaque libsignal adapter
    contracts `Sha512PartsTotal` and `HkdfSha256Contract H`), every remaining premise of all four
    code-side FG corollaries (`FGFaultContracts`, `FGExtractedContracts`,
    `FGExtractedKEMContracts P 1 1`, `A.Within β`, `β.tests ≤ 1`, and
    `A.SendsFittingFGMessages`) holds simultaneously for both `idleFGA` and a one-send adversary
    `oneInitFGA` (it does not unconditionally discharge the opaque extraction-boundary axioms;
    unconditional joint satisfiability of the abstract model premises is witnessed separately by
    `fg_jointSat_model`).
  - `fg_honest_completes_full` and `fg_honest_completes_reduced`: honest full and reduced
    exchanges both complete with `.accepted`, matching `sid`, `cid`, and 96-byte `TripleKey`,
    and advantage `0`.
  - `fg_nontrivial_toy_d0` (`Fin 64`, `D = 0`: `22 / 64 < 1 / 2` and `26 / 64 < 1 / 2`) and
    `fg_nontrivial_toy_d1` (`Fin 128`, `D = 1`: `24 / 128 = 3 / 16 < 1 / 2` and
    `32 / 128 = 1 / 4 < 1 / 2`), evaluating all actual named reductions on `idleFGA`.
* **Group 2 (Honest cleanliness and observable rejections):**
  - `fg_honest_clean_full` and `fg_honest_clean_reduced`: unconditional honest cleanliness
    (`sound ∧ fresh cleanPQXDH ∧ fresh cleanPQXDHQ`) plus explicit collision-free traces
    witnessing every Fig. 9 subpredicate.
  - `fg_abort_observable`: demonstrates observable `(.none, .rejected)` versus `.accepted`.
* **Group 3 (Excluded attacks, forward secrecy, classical fallback, and KEM key confusion):**
  - `fg_attack_reveal_test`, `fg_attack_reveal_partner`, `fg_attack_corrupt_all_reduced`.
  - `fg_forward_secrecy_post_accept`: post-accept long-term corruption leaves `pcorr = false`
    and preserves `cleanPQXDH` in both `full` and `reduced` modes.
  - `fg_kem_corrupt_dh_fallback`: corrupting a semi-static KEM key breaks `cleanPQXDHQ` while
    preserving `cleanPQXDH`.
  - `fg_attack_kem_key_confusion`: demonstrates necessity of both dashed-box guards
    (`noKemKeyConfusionFull` and `noKemKeyConfusionReduced`) with exact winning probability
    `1 - 1 / (2 * M_K)` and advantage `1 / 2 - 1 / (2 * M_K)`.
* **Group 4 (Necessity of the KEM binding term):**
  - `fg_binding_term_necessary` (`Fin 1024`, `Key = Bool`, `|TripleKey| = 8`, `δ = 0`,
    `(p, s, I, R, D) = (2, 2, 1, 2, 1)`): proves `sound ∧ fresh ∧ cleanELT`, `Adv = 7 / 16`,
    `genLeakBindAdvantage = 1`, zero advantage on all 17 non-binding reductions, and
    non-binding sum `165 / 1024 < 448 / 1024 = 7 / 16`.
* **Group 5 (Necessity of the fault term `Pr[⊥]` under divergence):**
  - `fg_divergence_requires_fault_term`: test-only FG experiment parameterised by
    `EntryPoints (List U8)` reaching `EntryPoints.alwaysDiverge` (`Result.div`), giving
    `Pr[⊥] = 1` and advantage `1 / 2` versus model advantage `0`.
* **Group 6 (Ephemeral KEM PRF and Case E `dhNorm` reduction triggers):**
  - `fg_prfEE_rejected_resp_triggers`: confirms that after a rejected delivery transitions the
    target responder `r*` to `.respDone`, a subsequent `cleanQCaseEE` initiator on `r*`'s
    bundle still triggers `fgPrfRedEECore` (`chalUsed = true`) and makes `fgPrfRed52_EE`
    output `true` with probability `1`.
  - `fg_odhEE_dhNorm_equiv_triggers`: confirms under `DHNormSpec` that substituting a
    non-equal `dhNorm`-equivalent one-time key `bpub + 2 ≠ bpub` preserves `cid` partnering
    and still triggers `fgOdhRed_EE_peer` (`chalUsed = true`) with output probability `1`.
-/

open OracleSpec OracleComp ENNReal NNReal
open Aeneas Aeneas.Std
open libsignal_protocol
open Protocols.Realization
open Protocols.PQXDH
open Protocols.PQXDH.FG
open Protocols.PQXDH.Fixtures (bufRng bufCryptoRng bufCoins bufParams rngTotal_buf
  coinsDrawsFresh_buf fixturePQ_shape toyPrm toyPrm_addrFits)
open Protocols.Models.PQXDHGen (Types Ops EC PQ Ans Keys Bundle Wire AView BView)
open Protocols.Models.PQXDHGen.FG

namespace Protocols.PQXDH.FGFixtures

noncomputable section

open scoped Protocols.PQXDH

/-! ## Section 0: Generic `ProbComp` helpers and parametric toy FG model -/

/-- If every element in the support of `mx` equals `false`, then `Pr[mx = true] = 0`. -/
private theorem prEvent_eq_zero_of_support_false {mx : ProbComp Bool}
    (h : ∀ b ∈ support mx, b = false) :
    Pr{let b ← mx}[b = true] = 0 := by
  rw [prEvent_eq_zero_iff]
  intro b hb hbt
  exact Bool.false_ne_true ((h b hb).symm.trans hbt)

/-- If every element in the support of `mx` equals `true`, then `Pr[mx = true] = 1`. -/
private theorem prEvent_eq_one_of_support_true {mx : ProbComp Bool}
    (h : ∀ b ∈ support mx, b = true) :
    Pr{let b ← mx}[b = true] = 1 := by
  rw [prEvent_eq_one_iff]
  intro b hb
  exact h b hb

/-- Discrete bind decomposition for `ProbComp` events as a `tsum`. -/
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

/-- Total probability mass of any `ProbComp` equals `1`. -/
private theorem tsum_prEvent_eq_one {α : Type} (mx : ProbComp α) :
    ∑' x : α, Pr{let a ← mx}[a = x] = 1 := by
  have h := prEvent_bind_eq_tsum mx (fun _ => (pure true : ProbComp Bool)) (· = true)
  simp only [prEvent_pure, ↓reduceIte, mul_one] at h
  rw [← h, prEvent_eq_one_iff]
  intro b hb
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
  obtain ⟨_, -, rfl⟩ := hb
  rfl

/-- Dropping an unused leading computation in `Pr`. -/
private theorem prEvent_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β)
    (p : β → Prop) :
    Pr{let y ← (mx >>= fun _ => my)}[p y] = Pr{let y ← my}[p y] := by
  rw [prEvent_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- Replacing a predicate `p` by `q` that agrees on `support mx` preserves `Pr`. -/
private theorem prEvent_congr_support {α : Type} (mx : ProbComp α) (p q : α → Prop)
    (h : ∀ x ∈ support mx, p x ↔ q x) :
    Pr{let x ← mx}[p x] = Pr{let x ← mx}[q x] := by
  classical
  have h1 : Pr{let x ← mx}[p x] =
      Pr{let y ← (mx >>= fun x => pure x)}[p y] := by simp
  have h2 : Pr{let x ← mx}[q x] =
      Pr{let y ← (mx >>= fun x => pure x)}[q y] := by simp
  rw [h1, h2, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ support mx
  · simp only [prEvent_pure]; rw [h x hx]
  · have h0 : Pr{let a ← mx}[a = x] = 0 := by
      rw [prEvent_eq_zero_iff]; intro a ha hax; exact hx (hax ▸ ha)
    rw [h0, zero_mul, zero_mul]

/-- Uniform `Bool` equals a fixed Boolean `c` with probability `1 / 2`. -/
private theorem prEvent_bool_eq (c : Bool) :
    Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[b = c] = 1 / 2 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  simp [one_div]

/-- Uniform `Bool` satisfies `decide (false = b) = true` with probability `1 / 2`. -/
private theorem prEvent_decide_false_eq_bool :
    Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[decide (false = b) = true] = 1 / 2 := by
  have h : Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[decide (false = b) = true] =
      Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[b = false] :=
    prEvent_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b => by cases b <;> simp
  rw [h, prEvent_bool_eq]

/-- Uniformly drawing a value `k` from a finite nonempty type `α` yields `k ≠ c` with
probability `(Fintype.card α - 1) / Fintype.card α`. -/
private theorem prEvent_uniform_ne {α : Type} [SampleableType α] [Fintype α] [DecidableEq α]
    (c : α) :
    Pr{let k ← ($ᵗ α : ProbComp α)}[decide (k ≠ c) = true] =
      ((Fintype.card α - 1 : ℕ) : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  have h : Pr{let k ← ($ᵗ α : ProbComp α)}[decide (k ≠ c) = true] =
      Pr{let k ← ($ᵗ α : ProbComp α)}[k ≠ c] :=
    prEvent_congr ($ᵗ α : ProbComp α) _ _ fun k => by simp
  rw [h, SampleableType.prEvent_uniformSample]
  congr 1
  have hcard : (Finset.univ.filter fun k : α => k ≠ c).card = Fintype.card α - 1 := by
    have heq : (Finset.univ.filter fun k : α => k ≠ c) = Finset.univ.erase c := by
      ext k; simp [and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  exact_mod_cast hcard

/-- Unfolding `simulateQ` on a single `query` inside `StateT σ m`. -/
private theorem simQ_query {ι : Type} {O : OracleSpec ι} {σ : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl O (StateT σ m)) (q : O.Domain) (s : σ) :
    (simulateQ impl (query (spec := O) q)).run s = (impl q).run s := by
  change (simulateQ impl (liftM (O.query q))).run s = (impl q).run s
  rw [simulateQ_spec_query]

/-- Unfolding `simulateQ` on a `query >>= k` step inside `StateT σ m`. -/
private theorem simQ_query_bind {ι : Type} {O : OracleSpec ι} {σ β : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl O (StateT σ m)) (q : O.Domain) (k : O.Range q → OracleComp O β)
    (s : σ) :
    (simulateQ impl (query (spec := O) q >>= k)).run s =
      (impl q).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 := by
  rw [simulateQ_bind, StateT.run_bind, simQ_query]

/-- Direct evaluation of `AKE.FG.oracleImpl` on protocol oracle operations (`Sum.inr op`). -/
private theorem fgOracleImpl_inr {m : Type → Type} [Monad m]
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift m) (scope : AKE.FG.TestScope)
    (proto : AKE.FG.Scheme m U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub
      SSPriv K Sid Cid SSPK EpkB ProtoSt)
    (lts : U → LT) (sss : U → SSId → SS) (btest : Bool)
    (op : AKE.FG.Op U SSId InitIn RespIn) :
    AKE.FG.oracleImpl lift scope proto lts sss btest (Sum.inr op) =
      AKE.FG.opImpl lift scope proto lts sss btest op := rfl

/-- Direct single-step reduction of `simulateQ` on `corruptLT >>= k`. -/
private theorem simQ_corruptLT_bind
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt β : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift ProbComp) (scope : AKE.FG.TestScope)
    (proto : AKE.FG.Scheme ProbComp U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv
      SSPKPub SSPriv K Sid Cid SSPK EpkB ProtoSt)
    (lts : U → LT) (sss : U → SSId → SS) (btest : Bool) (u : U)
    (k : ((unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K).Range (Sum.inr (.corruptLT u))) →
      OracleComp (unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K) β)
    (env : AKE.FG.Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) :
    (simulateQ (AKE.FG.oracleImpl lift scope proto lts sss btest)
      (query (spec := unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K) (Sum.inr (.corruptLT u)) >>= k)).run env =
      (simulateQ (AKE.FG.oracleImpl lift scope proto lts sss btest)
        (k (proto.extractLTPriv (lts u)))).run
        { env with corrLT := fun v => if v = u then true else env.corrLT v } := by
  rw [simQ_query_bind, fgOracleImpl_inr]
  simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
  exact pure_bind _ _

/-- Direct single-step reduction of `simulateQ` on `corruptSS >>= k`. -/
private theorem simQ_corruptSS_bind
    {U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv SSPKPub SSPriv
     K Sid Cid SSPK EpkB ProtoSt β : Type}
    [DecidableEq U] [DecidableEq SSId] [SampleableType K]
    (lift : ProbCompLift ProbComp) (scope : AKE.FG.TestScope)
    (proto : AKE.FG.Scheme ProbComp U SSId InitIn RespIn BundleOut WireOut LT SS LTPK LTPriv
      SSPKPub SSPriv K Sid Cid SSPK EpkB ProtoSt)
    (lts : U → LT) (sss : U → SSId → SS) (btest : Bool) (u : U) (s : SSId)
    (slot : AKE.FG.SSKeySlot)
    (k : ((unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K).Range (Sum.inr (.corruptSS u s slot))) →
      OracleComp (unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K) β)
    (env : AKE.FG.Env U SSId K Sid Cid SSPK EpkB ProtoSt LTPK SSPKPub) :
    (simulateQ (AKE.FG.oracleImpl lift scope proto lts sss btest)
      (query (spec := unifSpec + AKE.FG.oracleSpec U SSId InitIn RespIn BundleOut WireOut
        LTPriv SSPriv K) (Sum.inr (.corruptSS u s slot)) >>= k)).run env =
      (simulateQ (AKE.FG.oracleImpl lift scope proto lts sss btest)
        (k (proto.extractSSPriv (sss u s) slot))).run
        { env with
          corrSS := fun v s' sl =>
            if v = u ∧ s' = s ∧ sl = slot then true else env.corrSS v s' sl } := by
  rw [simQ_query_bind, fgOracleImpl_inr]
  simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
  exact pure_bind _ _

/-- Parametric toy carrier types for FG fixtures (reducible so `Fin M` / `Key` instances resolve
transparently). -/
abbrev fgToyTypes (M : ℕ) (Key : Type) : Types where
  Pub := Fin M
  Priv := Fin M
  PK := Fin M
  SK := Fin M
  Bytes := Bool × Fin M
  CT := Fin M × Bool × Fin M
  Sig := Fin M × (Bool × Fin M)
  Key := Key
  Err := Unit
  Addr := Unit
  Id := Fin M
  Ver := Unit
  Record := Unit
  Tail := Unit

/-- Parametric toy operations over `Fin M` with additive Diffie–Hellman agreement `sk + pk`,
exact key-binding signatures `(sk, msg)`, perfectly correct KEM with re-encapsulation bit, and
deterministic key derivation returning `⟨k₀, k₀, 0, k₀⟩`. -/
def fgToyOps (M : ℕ) [NeZero M] {Key : Type} (k₀ : Key) : Ops (fgToyTypes M Key) where
  ecKeys := (fun x : Fin M => (x, x)) <$> ($ᵗ Fin M : ProbComp (Fin M))
  pqKeys := (fun x : Fin M => (x, x)) <$> ($ᵗ Fin M : ProbComp (Fin M))
  agree sk pk := .ok (false, sk + pk)
  canonical _ := true
  encodeEC x := (false, x)
  encodePQ x := (true, x)
  sign sk msg := pure (.ok (sk, msg))
  verify pk msg σ := decide (σ = (pk, msg))
  aliceDraw pk := do
    let a ← ($ᵗ Fin M : ProbComp (Fin M))
    let ss ← ($ᵗ Fin M : ProbComp (Fin M))
    pure (.ok (a, a), .ok ((false, ss), (pk, false, ss)))
  decaps sk ct := if ct.1 = sk then .ok (false, ct.2.2) else .error ()
  derive _ _ _ _ _ := .ok ⟨k₀, k₀, 0, k₀⟩
  account _ _ _ _ := .ok false
  reuse _ _ := (.ok false, ())
  fresh := ()
  preKyber _ := false
  untrusted _ := ()
  badSignature := ()
  badBase := ()
  oldVersion := ()
  missingKyberId := ()
  missingCiphertext := ()
  unknownSigned := ()
  unknownKyber := ()
  unknownOne := ()

/-- Toy model parameters for `n_p` users using identity prekey IDs. -/
def fgToyPrm (M : ℕ) {Key : Type} (n_p : ℕ) : FGModelParams (fgToyTypes M Key) n_p where
  addr _ := ()
  version := ()
  tail := ()
  idEC x := x
  idPQ x := x

/-- Injective encoding `Fin M → (fgToyTypes M Key).Bytes` for `FGThm52Reqs`/`FGThm51Reqs`. -/
def fgToyEnc (M : ℕ) {Key : Type} (x : Fin M) : (fgToyTypes M Key).Bytes := (false, x)

private theorem fgToyEnc_inj (M : ℕ) {Key : Type} : Function.Injective (fgToyEnc M (Key := Key)) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- Validity predicate for `fgToyOps` EC key pairs: `pk = sk`. -/
def fgToyValid {M : ℕ} {Key : Type} (k : EC (fgToyTypes M Key)) : Prop := k.1 = k.2

/-- Shape predicate for `fgToyOps` KEM key pairs: `pk = sk`. -/
def fgToyShape {M : ℕ} {Key : Type} (k : PQ (fgToyTypes M Key)) : Prop := k.1 = k.2

/-- Good-bytes predicate for `fgToyOps`: trivial. -/
def fgToyGood {M : ℕ} {Key : Type} (_ : (fgToyTypes M Key).Bytes) : Prop := True

/-- Good-ciphertext predicate for `fgToyOps`: trivial. -/
def fgToyCipher {M : ℕ} {Key : Type} (_ : (fgToyTypes M Key).CT) : Prop := True

/-- Every `fgToyOps M Key` satisfies `FGThm51Reqs` (hence also `FGThm52Reqs` and
`FGModelReqs`) with `dhNorm = id`, `κ = Fin M`, `enc = fgToyEnc M`,
`ε_ecpk = ε_pk = ε_dh = 1 / M`, and `δ = 0`. -/
theorem fgToy_thm51Reqs (M : ℕ) [NeZero M] {Key : Type} (k₀ : Key) :
    FGThm51Reqs (fgToyOps M k₀) (fgToyEnc M) fgToyValid fgToyShape fgToyGood fgToyCipher id
      (1 / (M : ℝ)) (1 / (M : ℝ)) (1 / (M : ℝ)) 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hcard : ((Fintype.card (Fin M) : ℕ) : ℝ≥0∞) = (M : ℝ≥0∞) := by simp
  have hinv : ((M : ℝ≥0∞)⁻¹).toReal = 1 / (M : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hUnifEq : ∀ y : Fin M,
      (Pr{let x ← ($ᵗ Fin M : ProbComp (Fin M))}[x = y]).toReal = 1 / (M : ℝ) := by
    intro y
    rw [SampleableType.prEvent_uniformSample_eq_singleton, hcard, hinv]
  refine
    { ecValid := by
        intro k hk
        change k ∈ support ((fun x : Fin M => (x, x)) <$> ($ᵗ Fin M)) at hk
        rw [support_map] at hk
        obtain ⟨x, -, rfl⟩ := hk
        rfl
      pqShape := by
        intro k hk
        change k ∈ support ((fun x : Fin M => (x, x)) <$> ($ᵗ Fin M)) at hk
        rw [support_map] at hk
        obtain ⟨x, -, rfl⟩ := hk
        rfl
      aliceDrawValid := by
        intro k _ z hz
        change z ∈ support (do
          let a ← ($ᵗ Fin M : ProbComp (Fin M))
          let ss ← ($ᵗ Fin M : ProbComp (Fin M))
          pure (.ok (a, a), .ok ((false, ss), (k.1, false, ss)))) at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨a, -, ss, -, rfl⟩ := hz
        exact ⟨(a, a), (false, ss), (k.1, false, ss), rfl, rfl, trivial, trivial⟩
      agreeSymm := by
        intro x y hx hy
        refine ⟨(false, x.2 + y.1), trivial, rfl, ?_⟩
        change Except.ok (false, y.2 + x.1) = Except.ok (false, x.2 + y.1)
        rw [← hx, ← hy, add_comm]
      agreeGood := fun _ _ _ _ _ => trivial
      agreeErrorPublic := fun _ _ _ _ _ => Iff.rfl
      deriveReturns := fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨k₀, k₀, 0, k₀⟩, rfl, rfl⟩
      signReturns := by
        intro k _ m z hz
        change z ∈ support (pure (.ok (k.2, m))) at hz
        rw [support_pure, Set.mem_singleton_iff] at hz
        exact ⟨(k.2, m), hz⟩
      freshNoReuse := fun _ => rfl
      encodeSeparated := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x _ y h; exact (Prod.mk.inj h).2
        · intro x _ y h; exact (Prod.mk.inj h).2
        · intro x _ pk h; cases h
        · intro x _ X h; cases h
      pubCanonical := fun _ _ => rfl
      dhNormSpec :=
        { agree_eq_of_norm := fun _ _ _ _ h => by subst h; rfl
          norm_eq_of_agree_ok := fun x Y Z d _ h1 h2 => by
            change Except.ok (false, x.2 + Y) = Except.ok d at h1
            change Except.ok (false, x.2 + Z) = Except.ok d at h2
            have heq : (false, x.2 + Y) = (false, x.2 + Z) := by
              rw [Except.ok.inj h1, Except.ok.inj h2]
            exact add_left_cancel (Prod.mk.inj heq).2
          inj_canonical := fun _ _ _ _ h => h }
      decapsGood := fun _ _ _ _ _ => trivial
      ecPubUnpredictable :=
        { ecKeys_le := fun Y => by
            change (Pr{let k ← (fun x : Fin M => (x, x)) <$> ($ᵗ Fin M)}[k.1 = Y]).toReal ≤ _
            rw [prEvent_map]
            exact le_of_eq (hUnifEq Y)
          aliceDraw_le := fun pk Y => by
            have heq : Pr{let z ← (fgToyOps M k₀).aliceDraw pk}[
                  ∃ a : EC (fgToyTypes M Key), z.1 = Except.ok a ∧ id a.1 = Y] =
                Pr{let a ← ($ᵗ Fin M : ProbComp (Fin M))}[a = Y] := by
              change Pr{let z ← (do
                let a ← ($ᵗ Fin M : ProbComp (Fin M))
                let ss ← ($ᵗ Fin M : ProbComp (Fin M))
                pure (Except.ok (a, a), Except.ok ((false, ss), (pk, false, ss))))}[
                  ∃ a : Fin M × Fin M, z.1 = Except.ok a ∧ id a.1 = Y] = _
              rw [prEvent_bind_eq_tsum]
              have hinner : ∀ a : Fin M,
                  Pr{let z ← (do
                    let ss ← ($ᵗ Fin M : ProbComp (Fin M))
                    pure (Except.ok (ε := Unit) (a, a),
                      Except.ok (ε := Unit) ((false, ss), (pk, false, ss))))}[
                      ∃ a' : Fin M × Fin M, z.1 = Except.ok a' ∧ id a'.1 = Y] =
                  if a = Y then 1 else 0 := by
                intro a
                split_ifs with ha
                · subst ha
                  rw [prEvent_eq_one_iff]
                  intro z hz
                  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
                  obtain ⟨ss, -, rfl⟩ := hz
                  exact ⟨(a, a), rfl, rfl⟩
                · rw [prEvent_eq_zero_iff]
                  intro z hz hEx
                  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
                  obtain ⟨ss, -, rfl⟩ := hz
                  obtain ⟨a', ha', hY⟩ := hEx
                  injection ha' with ha'
                  subst ha'
                  exact ha hY
              simp_rw [hinner]
              rw [tsum_eq_single Y]
              · simp
              · intro a ha; simp [ha]
            rw [heq]
            exact le_of_eq (hUnifEq Y) }
      aliceDrawSuccess := by
        intro pk z hz a ss ct hzeq
        change z ∈ support (do
          let x ← ($ᵗ Fin M : ProbComp (Fin M))
          let s ← ($ᵗ Fin M : ProbComp (Fin M))
          pure (.ok (x, x), .ok ((false, s), (pk, false, s)))) at hz
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨x, -, s, -, rfl⟩ := hz
        injection hzeq with h1 _
        injection h1 with h1
        subst h1
        exact ⟨rfl, trivial⟩
      pkUnpredictable := fun pk => by
        change (Pr{let y ← Prod.fst <$> ((fun x : Fin M => (x, x)) <$> ($ᵗ Fin M))}[
          y = pk]).toReal ≤ _
        rw [prEvent_map, prEvent_map]
        exact le_of_eq (hUnifEq pk)
      kemDeltaCorrect := by
        unfold Protocols.Models.PQXDHGen.KemDeltaCorrect
        rw [Protocols.Models.PQXDHGen.kemOf_deltaCorrect_iff]
        have hone : Pr{let b ← Protocols.Models.PQXDHGen.kemOK (fgToyOps M k₀)}[b = true] = 1 := by
          apply prEvent_eq_one_of_support_true
          intro b hb
          simp only [Protocols.Models.PQXDHGen.kemOK, fgToyOps, bind_map_left, bind_assoc,
            pure_bind, mem_support_bind_iff] at hb
          obtain ⟨x, -, a, -, ss, -, rfl⟩ := hb
          simp
        rw [hone]
        simp
      deltaNeTop := ENNReal.zero_ne_top
      encGood := fun _ => trivial
      encInj := fgToyEnc_inj M
      agreeUnpredictable := fun pk b _ d => by
        rcases d with ⟨tag, v⟩
        rcases tag with _ | _
        · have heq : Pr{let z ← (fgToyOps M k₀).aliceDraw pk}[
                ∃ a : EC (fgToyTypes M Key),
                  z.1 = Except.ok a ∧ (fgToyOps M k₀).agree a.2 b.1 = Except.ok (false, v)] =
              Pr{let a ← ($ᵗ Fin M : ProbComp (Fin M))}[a = v - b.1] := by
            change Pr{let z ← (do
              let a ← ($ᵗ Fin M : ProbComp (Fin M))
              let ss ← ($ᵗ Fin M : ProbComp (Fin M))
              pure (Except.ok (a, a), Except.ok ((false, ss), (pk, false, ss))))}[
                ∃ a : Fin M × Fin M,
                  z.1 = Except.ok a ∧ Except.ok (false, a.2 + b.1) = Except.ok (false, v)] = _
            rw [prEvent_bind_eq_tsum]
            have hinner : ∀ a : Fin M,
                Pr{let z ← (do
                  let ss ← ($ᵗ Fin M : ProbComp (Fin M))
                  pure (Except.ok (ε := Unit) (a, a),
                    Except.ok (ε := Unit) ((false, ss), (pk, false, ss))))}[
                    ∃ a' : Fin M × Fin M,
                      z.1 = Except.ok a' ∧
                      Except.ok (ε := Unit) (false, a'.2 + b.1) = Except.ok (false, v)] =
                if a = v - b.1 then 1 else 0 := by
              intro a
              split_ifs with ha
              · rw [prEvent_eq_one_iff]
                intro z hz
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
                obtain ⟨ss, -, rfl⟩ := hz
                refine ⟨(a, a), rfl, ?_⟩
                rw [ha, sub_add_cancel]
              · rw [prEvent_eq_zero_iff]
                intro z hz hEx
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
                obtain ⟨ss, -, rfl⟩ := hz
                obtain ⟨a', ha', hag⟩ := hEx
                injection ha' with ha'
                subst ha'
                have hsum : a + b.1 = v := (Prod.mk.inj (Except.ok.inj hag)).2
                exact ha (eq_sub_of_add_eq hsum)
            simp_rw [hinner]
            rw [tsum_eq_single (v - b.1)]
            · simp
            · intro a ha; simp [ha]
          rw [heq]
          exact le_of_eq (hUnifEq (v - b.1))
        · have h0 : Pr{let z ← (fgToyOps M k₀).aliceDraw pk}[
              ∃ a : EC (fgToyTypes M Key),
                z.1 = Except.ok a ∧ (fgToyOps M k₀).agree a.2 b.1 = Except.ok (true, v)] = 0 := by
            rw [prEvent_eq_zero_iff]
            intro z _ hEx
            obtain ⟨_, -, hag⟩ := hEx
            cases hag
          rw [h0, ENNReal.toReal_zero]
          positivity }

/-- Support characterisation of `drawFin` on any indexed family of `ProbComp`s. -/
private theorem mem_support_drawFin {α : Type} :
    ∀ (n : ℕ) (f : Fin n → ProbComp α) (g : Fin n → α),
      g ∈ support (drawFin n f) → ∀ i : Fin n, g i ∈ support (f i)
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, f, g, hg, i => by
    simp only [drawFin, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hg
    obtain ⟨x, hx, rest, hrest, rfl⟩ := hg
    refine Fin.cases ?_ ?_ i
    · simpa using hx
    · intro j
      simpa using mem_support_drawFin n (fun k => f k.succ) rest hrest j

/-- Clean support characterisation for `fgSetup (fgToyOps M k₀) n_p n_ss`. -/
private theorem fgToy_setup_support {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) {n_p n_ss : ℕ}
    {lts : Fin n_p → EC (fgToyTypes M Key)}
    {sss : Fin n_p → Fin n_ss → SSBatch (fgToyTypes M Key)}
    (h : (lts, sss) ∈ support (fgSetup (fgToyOps M k₀) n_p n_ss)) :
    (∀ u : Fin n_p, (lts u).1 = (lts u).2) ∧
    (∀ (u : Fin n_p) (s : Fin n_ss),
      (sss u s).spk.1 = (sss u s).spk.2 ∧
      (sss u s).spkSig = .ok ((lts u).2, (false, (sss u s).spk.1)) ∧
      (sss u s).pqspk.1 = (sss u s).pqspk.2 ∧
      (sss u s).pqspkSig = .ok ((lts u).2, (true, (sss u s).pqspk.1))) := by
  simp only [fgSetup, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  obtain ⟨lts', hlts, sss', hsss, rfl, rfl⟩ := h
  refine ⟨fun u => ?_, fun u s => ?_⟩
  · have hu := mem_support_drawFin n_p _ lts hlts u
    simp only [fgToyOps, support_map, Set.mem_image] at hu
    obtain ⟨x, -, hx⟩ := hu
    rw [← hx]
  · have hu := mem_support_drawFin n_p _ sss hsss u
    have hs := mem_support_drawFin n_ss _ (sss u) hu s
    simp only [fgDrawSSBatch, fgToyOps, mem_support_bind_iff, support_map, support_pure,
      Set.mem_singleton_iff, Set.mem_image] at hs
    obtain ⟨spk, ⟨x, -, rfl⟩, σs, rfl, pq, ⟨y, -, rfl⟩, σp, rfl, hb⟩ := hs
    rw [hb]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 1: Fixture 1 — Joint satisfiability, honest completion, and non-triviality -/

/-- The idle FG adversary making zero oracle queries and outputting `false`. -/
def idleFGA {t : Types} {n_p n_ss : ℕ} : FGAdversary t n_p n_ss where
  run _ _ := pure false

/-- `idleFGA` satisfies `Within β` for every budget `β`. -/
theorem idleFGA_within {t : Types} {n_p n_ss : ℕ} (β : AKE.FG.Budget) :
    (idleFGA : FGAdversary t n_p n_ss).Within β :=
  fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- `idleFGA` satisfies `SendsFittingFGMessages`. -/
theorem idleFGA_fitting {n_p n_ss : ℕ} :
    (idleFGA : FGAdversary codeTypes n_p n_ss).SendsFittingFGMessages :=
  fun _ _ => trivial

/-- **Fixture 1a (`fg_jointSat_model`):** Joint satisfiability of `FGThm51Reqs` (and
`FGThm52Reqs`), `A.Within β`, and `β.tests ≤ 1` on `fgToyOps 64`. -/
theorem fg_jointSat_model :
    FGThm51Reqs (fgToyOps 64 (0 : Fin 4)) (fgToyEnc 64) fgToyValid fgToyShape fgToyGood
      fgToyCipher id (1 / 64) (1 / 64) (1 / 64) 0 ∧
    (idleFGA : FGAdversary (fgToyTypes 64 (Fin 4)) 1 1).Within ⟨1, 1, 0, 0, 0, 0, 1, 0⟩ ∧
    (⟨1, 1, 0, 0, 0, 0, 1, 0⟩ : AKE.FG.Budget).tests ≤ 1 :=
  ⟨fgToy_thm51Reqs 64 (0 : Fin 4), idleFGA_within _, le_rfl⟩

/-- Toy `FGParams` backed by `bufCoins n` and `pure fixturePQ`. -/
def toyFGP (n : ℕ) : FGParams (List U8) where
  rngInst := bufRng
  cryptoRngInst := bufCryptoRng
  coins := bufCoins n
  pqKeygen := pure fixturePQ

/-- Toy multi-user `FGModelParams` for `2` users sharing short ASCII addresses. -/
def toyFGPrm (d : libsignal_core.address.DeviceId) : FGModelParams codeTypes 2 where
  addr u := if u = 0 then (toyPrm d).a else (toyPrm d).b
  version := (toyPrm d).version
  tail := (toyPrm d).tail
  idEC := (toyPrm d).idEC
  idPQ := (toyPrm d).idPQ

/-- Toy per-user `FGConsts` for `2` users. -/
def toyFGConsts (d : libsignal_core.address.DeviceId) : FGConsts 2 where
  tsS _ := ⟨0#u64⟩
  tsK _ := ⟨0#u64⟩
  regId _ := 2#u32
  deviceId _ := d

/-- Fixed fitting bundle for `oneInitFGA` (`kyber.key_data.data.length = 1568 < Usize.max`). -/
def toyFittingBundle : Bundle codeTypes where
  identity := ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩
  signed := ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩
  signedId := 1#u32
  signedSig := Slice.from [] (by scalar_tac)
  kyber := fixturePQ.public_key
  kyberId := 2#u32
  kyberSig := Slice.from [] (by scalar_tac)
  one := none
  oneId := none

/-- `toyFittingBundle` satisfies `FitsInMemoryFG`. -/
theorem toyFittingBundle_fits {n_p : ℕ} (peer : Fin n_p) :
    FitsInMemoryFG ⟨peer, toyFittingBundle⟩ := by
  have hlen : fixturePQ.public_key.key_data.data.length = 1568 := fixturePQ_shape.2.2.1
  unfold FitsInMemoryFG toyFittingBundle
  dsimp only
  rw [hlen]
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max, U64.max] <;> scalar_tac

/-- A one-send fitting code-side FG adversary (`initSends = 1, tests = 1`). -/
def oneInitFGA : FGAdversary codeTypes 2 1 where
  run _ _ := do
    let _ ← query (spec := FGSpec 2 1)
      (Sum.inr (.send 0 0 (.init ⟨1, toyFittingBundle⟩)))
    let _ ← query (spec := FGSpec 2 1) (Sum.inr (.test 0 0))
    pure false

/-- Budget of `oneInitFGA`: one initiator send and one test query. -/
def oneInitBudget : AKE.FG.Budget := ⟨1, 0, 0, 0, 0, 0, 1, 0⟩

/-- `oneInitFGA` satisfies `Within oneInitBudget`. -/
theorem oneInitFGA_within : oneInitFGA.Within oneInitBudget := by
  intro ltpks sspks
  simp only [oneInitFGA, oneInitBudget, AKE.FG.WithinComp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [isQueryBoundP_query_bind_iff]

/-- `oneInitFGA` satisfies `SendsFittingFGMessages`. -/
theorem oneInitFGA_fitting : oneInitFGA.SendsFittingFGMessages := by
  intro ltpks sspks
  simp only [oneInitFGA]
  simp [isQueryBoundP_query_bind_iff, toyFittingBundle_fits]

/-- **Fixture 1b (`fg_jointSat_code`):** Conditional joint satisfiability of the code-side FG
corollary premises: given the extraction-boundary contracts taken as arguments (outside-crate
contracts `X25519SecretContract`, `X25519AgreementContract`, the seven `Libcrux*` contracts, and
`UuidTryParseTotal`, plus opaque libsignal adapter contracts `Sha512PartsTotal` and
`HkdfSha256Contract H`), every remaining premise of all four code-side FG corollaries
(`FGFaultContracts`, `FGExtractedContracts` with `Sha512PartsTotal` and no `SignatureContracts`,
`FGExtractedKEMContracts P 1 1`, `A.Within β`, `β.tests ≤ 1`, and `A.SendsFittingFGMessages`)
holds simultaneously at `toyFGP 160` / `toyFGPrm d` for both `idleFGA` (`Budget.zero`) and
`oneInitFGA` (`oneInitBudget`). The opaque extraction-boundary axioms themselves are assumed as
parameters rather than discharged unconditionally; unconditional inhabitation of the model-side
premises is proved separately by `fg_jointSat_model`. -/
theorem fg_jointSat_code (d : libsignal_core.address.DeviceId)
    (hX : X25519SecretContract) (hXA : X25519AgreementContract)
    (hPkFrom : LibcruxPublicKeyTryFrom) (hSkFrom : LibcruxPrivateKeyTryFrom)
    (hCtFrom : LibcruxCiphertextTryFrom) (hCtRef : LibcruxCiphertextAsRef)
    (hCtRT : LibcruxCiphertextRoundTrip)
    (hEncL : LibcruxKyberEncapsTotal) (hDecL : LibcruxKyberDecapsTotal)
    (hSha : Sha512PartsTotal) (H : crypto.HmacSha256) (hH : crypto.HkdfSha256Contract H)
    (hUuid : UuidTryParseTotal) :
    let P := toyFGP 160
    let prm := toyFGPrm d
    (FGFaultContracts P (max 1 AKE.FG.Budget.zero.initSends) ∧
      FGExtractedContracts P prm (max 1 AKE.FG.Budget.zero.initSends) ∧
      FGExtractedKEMContracts P 1 1 ∧
      (idleFGA : FGAdversary codeTypes 2 1).Within AKE.FG.Budget.zero ∧
      AKE.FG.Budget.zero.tests ≤ 1 ∧
      (idleFGA : FGAdversary codeTypes 2 1).SendsFittingFGMessages) ∧
    (FGFaultContracts P (max 1 oneInitBudget.initSends) ∧
      FGExtractedContracts P prm (max 1 oneInitBudget.initSends) ∧
      FGExtractedKEMContracts P 1 1 ∧
      oneInitFGA.Within oneInitBudget ∧
      oneInitBudget.tests ≤ 1 ∧
      oneInitFGA.SendsFittingFGMessages) := by
  intro P prm
  have hExt : FGExtractedContracts P prm 1 :=
    { x25519Secret := hX
      x25519Agreement := hXA
      pkFrom := hPkFrom
      skFrom := hSkFrom
      ctFrom := hCtFrom
      ctRef := hCtRef
      encapsTotal := hEncL
      decapsTotal := hDecL
      sha512 := hSha
      hkdf := ⟨H, hH⟩
      rng := ⟨fun _ => True, rngTotal_buf, rngTotal_buf, fun _ _ => trivial⟩
      drawsFresh := coinsDrawsFresh_buf 1 160 (by decide) fgDummyAEAD (pure fixturePQ)
      pqKeyShape := by
        intro kp hkp
        simp only [P, toyFGP, MonadAttach.support_pure, Set.mem_singleton_iff] at hkp
        subst hkp
        exact fixturePQ_shape
      uuid := hUuid
      addrFits := fun u => by
        have h := toyPrm_addrFits d
        fin_cases u
        · exact h.1
        · exact h.2 }
  have hKem : FGExtractedKEMContracts P 1 1 :=
    { ctRoundTrip := hCtRT
      pkMaxProb := fun pk => by
        calc (Pr{let y ← (·.public_key) <$> P.pqKeygen}[y = pk]).toReal
            ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (prEvent_le_one _)
          _ = 1 := ENNReal.toReal_one
      deltaCorrect := by simp [LibcruxKyberDeltaCorrect] }
  exact ⟨⟨hExt.toFGFaultContracts, hExt, hKem, idleFGA_within _, Nat.zero_le 1, idleFGA_fitting⟩,
    ⟨hExt.toFGFaultContracts, hExt, hKem, oneInitFGA_within, le_rfl, oneInitFGA_fitting⟩⟩

/-! ### Generic zero-advantage lemmas for reductions on `idleFGA` -/

private theorem fgDistOutput_false {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Key] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq DHNorm]
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η)
      (FGSession t DHNorm n_p n_ss η))
    (casePred : FGEnv t DHNorm n_p n_ss η → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss η → Prop)
    (st : FGSimState t DHNorm n_p n_ss η) :
    fgDistOutput clean casePred false st = false := by
  unfold fgDistOutput
  split_ifs with h1
  · cases st.chalSessId with
    | none => rfl
    | some id =>
      dsimp only
      split_ifs with h2
      · cases st.env.sessions.lookup id with
        | none => rfl
        | some π => simp
      · rfl
  · rfl

private theorem idleFGA_bindAdv_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm) (β : AKE.FG.Budget) :
    genLeakBindAdvantage o (max 2 (fgNumKEM n_p n_ss β))
      (fgBindRedCore o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  unfold genLeakBindAdvantage KEMBinding.leakBindAdvantage
  suffices h0 : Pr{let b ← (KEMBinding.leakBindExp o.pqKeys
      (fun sk ct => (o.decaps sk ct).toOption) (max 2 (fgNumKEM n_p n_ss β))
      (fgBindRedCore o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β))}[b = true] = 0 by
    rw [h0, ENNReal.toReal_zero]
  apply prEvent_eq_zero_of_support_false
  intro b hb
  simp only [KEMBinding.leakBindExp, fgBindRedCore, runFGSim, idleFGA, simulateQ_pure,
    StateT.run_pure, FGSimState.init, findBindCollision, bind_assoc, pure_bind,
    mem_support_bind_iff] at hb
  obtain ⟨keys, -, lts, -, sss, -, btest, -, rfl⟩ := hb
  rfl

private theorem jointImpl_signed_mono {t : Types} (o : Ops t) (pk : t.Pub) (sk : t.Priv) :
    ∀ {α : Type} (c : OracleComp (SignatureAlg.JointSpec t.Bytes (Ans t t.Sig)
      t.Pub (Ans t t.Bytes)) α) (s₀ : List t.Bytes) (x : α × List t.Bytes),
      x ∈ support ((simulateQ
        (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk) c).run s₀) →
      ∀ z ∈ s₀, z ∈ x.2 := by
  intro α c
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro s₀ x hx z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hz
  | query_bind q k ih =>
    intro s₀ x hx z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hx
    simp only [mem_support_bind_iff] at hx
    obtain ⟨⟨a, s₁⟩, hq, hk⟩ := hx
    have hs₁ : z ∈ s₁ := by
      rcases q with u | (m' | Y)
      · have hq' : (a, s₁) ∈ support ((HasQuery.toQueryImpl (spec := unifSpec)
            (m := ProbComp) u) >>= fun r => pure (r, s₀)) := hq
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
        obtain ⟨_, -, heq⟩ := hq'
        injection heq with _ hs; exact hs ▸ hz
      · have hq' : (a, s₁) ∈ support (((Protocols.Models.PQXDHGen.UAKE.sigOf o).sign pk sk m')
            >>= fun r => pure (r, m' :: s₀)) := by
          simpa [SignatureAlg.jointImpl, StateT.run_bind, StateT.run_modify,
            StateT.run_lift] using hq
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
        obtain ⟨_, -, heq⟩ := hq'
        injection heq with _ hs; exact hs ▸ List.mem_cons_of_mem m' hz
      · have hq' : (a, s₁) ∈ support (pure (o.agree sk Y, s₀) : ProbComp _) := hq
        simp only [support_pure, Set.mem_singleton_iff] at hq'
        injection hq' with _ hs; exact hs ▸ hz
    exact ih a s₁ x hk z hs₁

private theorem idleFGA_sigAdv_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.Bytes] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm) (β : AKE.FG.Budget) :
    (fgSigRedCore o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β).advantage.toReal = 0 := by
  unfold SignatureAlg.JointAdversary.advantage SignatureAlg.jointUnforgeableExp
  suffices h0 : Pr{let y ← (do
      let (pk, sk) ← (Protocols.Models.PQXDHGen.UAKE.sigOf o).keygen
      let ((m, σ), signed) ← (simulateQ
        (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
        ((fgSigRedCore o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β).main pk)).run []
      let ok ← (Protocols.Models.PQXDHGen.UAKE.sigOf o).verify pk m σ
      pure (ok && decide (m ∉ signed)))}[y = true] = 0 by
    rw [h0, ENNReal.toReal_zero]
  apply prEvent_eq_zero_of_support_false
  intro y hy
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨⟨pk, sk⟩, -, ⟨⟨m, σ⟩, signed⟩, hsim, ok, -, rfl⟩ := hy
  suffices hmem : m ∈ signed by simp [hmem]
  dsimp only [fgSigRedCore] at hsim
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsim
  obtain ⟨⟨dummy, s1⟩, -, ⟨σf, s2⟩, hsig, hrest⟩ := hsim
  have hm_in_s2 : o.encodeEC dummy.1 ∈ s2 := by
    have hsig' : (σf, s2) ∈ support ((simulateQ
        (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
        (query (spec := SignatureAlg.JointSpec t.Bytes (Ans t t.Sig) t.Pub (Ans t t.Bytes))
          (Sum.inr (Sum.inl (o.encodeEC dummy.1))))).run s1) := hsig
    rw [simQ_query] at hsig'
    have hsig'' : (σf, s2) ∈ support
        (((Protocols.Models.PQXDHGen.UAKE.sigOf o).sign pk sk (o.encodeEC dummy.1)) >>=
          fun r => pure (r, o.encodeEC dummy.1 :: s1)) := by
      simpa [SignatureAlg.jointImpl, StateT.run_bind, StateT.run_modify,
        StateT.run_lift] using hsig'
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsig''
    obtain ⟨_, -, heq⟩ := hsig''
    injection heq with _ hs2
    exact hs2 ▸ List.mem_cons_self
  split_ifs at hrest with hnp
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrest
    injection hrest with hm_eq hs_eq
    injection hm_eq with hm_eq _
    subst hm_eq hs_eq
    exact hm_in_s2
  · simp only [idleFGA, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff] at hrest
    obtain ⟨⟨vStar, s3⟩, hv, ⟨lts, s4⟩, hl, ⟨⟨sss, initSigned⟩, s5⟩, hs,
      ⟨btest, s6⟩, hb, ⟨⟨⟨_, st⟩, s7⟩, hrun, hfin⟩⟩ := hrest
    simp only [support_pure, Set.mem_singleton_iff] at hrun hfin
    injection hrun with hrun_eq hs_run
    injection hrun_eq with _ hst
    subst hst hs_run
    simp only [FGSimState.init] at hfin
    injection hfin with hm_eq hs_eq
    injection hm_eq with hm_eq _
    subst hm_eq hs_eq
    exact jointImpl_signed_mono o pk sk _ _ _ hb _
      (jointImpl_signed_mono o pk sk _ _ _ hs _
        (jointImpl_signed_mono o pk sk _ _ _ hl _
          (jointImpl_signed_mono o pk sk _ _ _ hv _ hm_in_s2)))

/-- Helper: if a `GenINDCCA` adversary's `run pk` always returns `false` under `gccaImpl`,
its `genCCAAdvantage` is `0`. -/
private theorem genCCAAdvantage_zero_of_false {t : Types} {κ : Type}
    [DecidableEq t.CT] [SampleableType κ] (o : Ops t) (enc : κ → t.Bytes)
    (A : Protocols.Models.PQXDHGen.UAKE.GenCCAAdversary o)
    (h : ∀ pk sk real x, x ∈ support ((simulateQ
      (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gccaImpl o enc pk sk real))
      (A.run pk)).run ⟨none, false⟩) → x.1 = false) :
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage enc A = 0 := by
  unfold Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage
  have hz : ∀ real,
      Pr{let b ← (Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp o enc A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro b hb
      unfold Protocols.Models.PQXDHGen.UAKE.GenINDCCAExp at hb
      simp only [StateT.run', mem_support_bind_iff, support_map, Set.mem_image] at hb
      obtain ⟨⟨pk, sk⟩, -, ⟨out, st⟩, hx, rfl⟩ := hb
      exact h pk sk real (out, st) hx
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

/-- Helper: if a `GenPRF` adversary's `run` always returns `false` under `gprfImpl`,
its `genPRFAdvantage` is `0`. -/
private theorem genPRFAdvantage_zero_of_false {t : Types} {κ : Type}
    [DecidableEq t.Bytes] [SampleableType t.Key] [SampleableType κ]
    (o : Ops t) (good : t.Bytes → Prop) (enc : κ → t.Bytes)
    (A : Protocols.Models.PQXDHGen.UAKE.GenPRFAdversary o)
    (h : ∀ ss real x, x ∈ support ((simulateQ
      (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o good enc ss real))
      A.run).run []) → x.1 = false) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage good enc A = 0 := by
  unfold Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage
  have hz : ∀ real,
      Pr{let b ← (Protocols.Models.PQXDHGen.UAKE.GenPRFExp o good enc A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro b hb
      unfold Protocols.Models.PQXDHGen.UAKE.GenPRFExp at hb
      simp only [StateT.run', mem_support_bind_iff, support_map, Set.mem_image] at hb
      obtain ⟨ss, -, ⟨out, st⟩, hx, rfl⟩ := hb
      exact h ss real (out, st) hx
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

/-- Helper: if a `UAKE.GenODH` adversary's `run b.1` always returns `false` under `godhImpl`,
its `genODHAdvantage` is `0`. -/
private theorem genODHAdvantage_zero_of_false {t : Types}
    [DecidableEq t.Bytes] [SampleableType t.Key]
    (o : Ops t) (good : t.Bytes → Prop)
    (A : Protocols.Models.PQXDHGen.UAKE.GenODHAdversary o)
    (h : ∀ b real x, x ∈ support ((simulateQ
      (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.godhImpl o good b real))
      (A.run b.1)).run ⟨[], none, false⟩) → x.1 = false) :
    Protocols.Models.PQXDHGen.UAKE.genODHAdvantage good A = 0 := by
  unfold Protocols.Models.PQXDHGen.UAKE.genODHAdvantage
  have hz : ∀ real,
      Pr{let b ← (Protocols.Models.PQXDHGen.UAKE.GenODHExp o good A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro res hres
      unfold Protocols.Models.PQXDHGen.UAKE.GenODHExp at hres
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨b, -, ⟨out, st⟩, hx, rfl⟩ := hres
      rw [h b real (out, st) hx]
      rfl
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

/-- Helper: if a `GenSlotODH` adversary's `run b.1` always returns `false` under `slotODHImpl`,
its `genSlotODHAdvantage` is `0`. -/
private theorem genSlotODHAdvantage_zero_of_false {t : Types}
    [DecidableEq t.Bytes] [SampleableType t.Key]
    (s : DHSlotKind) (withSign : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (A : GenSlotODHAdversary o s withSign)
    (h : ∀ b real x, x ∈ support ((simulateQ
      (AEAD.withUnif (slotODHImpl s withSign o good b real))
      (A.run b.1)).run ⟨[], none, false⟩) → x.1 = false) :
    genSlotODHAdvantage s withSign good A = 0 := by
  unfold genSlotODHAdvantage
  have hz : ∀ real,
      Pr{let b ← (GenSlotODHExp s withSign o good A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro res hres
      unfold GenSlotODHExp at hres
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨b, -, ⟨out, st⟩, hx, rfl⟩ := hres
      rw [h b real (out, st) hx]
      rfl
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

/-- Helper: if a `GenODH2` adversary's `run a.1 b.1` always returns `false` under `godh2Impl`,
its `genODH2Advantage` is `0`. -/
private theorem genODH2Advantage_zero_of_false {t : Types}
    [DecidableEq t.Bytes] [SampleableType t.Key]
    (withSignA : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (A : GenODH2Adversary o withSignA)
    (h : ∀ a b real x, x ∈ support ((simulateQ
      (AEAD.withUnif (godh2Impl withSignA o good a b real))
      (A.run a.1 b.1)).run ⟨[], none, false⟩) → x.1 = false) :
    genODH2Advantage withSignA good A = 0 := by
  unfold genODH2Advantage
  have hz : ∀ real,
      Pr{let b ← (GenODH2Exp withSignA o good A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro res hres
      unfold GenODH2Exp at hres
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨a, -, b, -, ⟨out, st⟩, hx, rfl⟩ := hres
      rw [h a b real (out, st) hx]
      rfl
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

/-- Any `OracleComp` ending in `c >>= fun _ => pure false` returns `false` in support under
every `StateT` query implementation. -/
private theorem simQ_bind_pure_false {ι : Type} {spec : OracleSpec ι} {α σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : OracleComp spec α) (s₀ : σ)
    (x : Bool × σ) (hx : x ∈ support ((simulateQ impl (c >>= fun _ => pure false)).run s₀)) :
    x.1 = false := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨_, -, rfl⟩ := hx
  rfl

/-- Any `OracleComp` ending in `c >>= f` where every `f a` returns `false` in support under
`impl` returns `false` in support. -/
private theorem simQ_bind_false {ι : Type} {spec : OracleSpec ι} {α σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : OracleComp spec α)
    (f : α → OracleComp spec Bool) (s₀ : σ) (x : Bool × σ)
    (hx : x ∈ support ((simulateQ impl (c >>= f)).run s₀))
    (hf : ∀ a s y, y ∈ support ((simulateQ impl (f a)).run s) → y.1 = false) :
    x.1 = false := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨a, s₁⟩, -, hy⟩ := hx
  exact hf a s₁ x hy

private theorem idleFGA_ccaSS_zero {t : Types} {DHNorm κ : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key] [SampleableType κ]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm) (enc : κ → t.Bytes)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (β : AKE.FG.Budget) :
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage enc
      (fgCcaRedSSCore o prm dhNorm clean casePred (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genCCAAdvantage_zero_of_false
  intro pk sk real x hx
  dsimp only [fgCcaRedSSCore] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
              simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_ccaEE_zero {t : Types} {DHNorm κ : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key] [SampleableType κ]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm) (enc : κ → t.Bytes)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (β : AKE.FG.Budget) :
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage enc
      (fgCcaRedEECore o prm dhNorm clean casePred (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genCCAAdvantage_zero_of_false
  intro pk sk real x hx
  dsimp only [fgCcaRedEECore] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_prfSS_zero {t : Types} {DHNorm κ : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key] [SampleableType κ]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (enc : κ → t.Bytes)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Bool)
      (FGSession t DHNorm n_p n_ss Bool))
    (casePred : FGEnv t DHNorm n_p n_ss Bool → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss Bool → Prop)
    (β : AKE.FG.Budget) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage good enc
      (fgPrfRedSSCore o prm dhNorm clean casePred (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genPRFAdvantage_zero_of_false
  intro ss real x hx
  dsimp only [fgPrfRedSSCore] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_prfEE_zero {t : Types} {DHNorm κ : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key] [SampleableType κ]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (enc : κ → t.Bytes)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss (Option t.PK))
      (FGSession t DHNorm n_p n_ss (Option t.PK)))
    (casePred : FGEnv t DHNorm n_p n_ss (Option t.PK) → Fin n_p × ℕ →
      FGSession t DHNorm n_p n_ss (Option t.PK) → Prop)
    (β : AKE.FG.Budget) :
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage good enc
      (fgPrfRedEECore o prm dhNorm clean casePred (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genPRFAdvantage_zero_of_false
  intro ss real x hx
  dsimp only [fgPrfRedEECore] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_odh2_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (β : AKE.FG.Budget) :
    genODH2Advantage true good
      (fgOdh2Red_LTSS o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genODH2Advantage_zero_of_false
  intro a b real x hx
  dsimp only [fgOdh2Red_LTSS] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
              simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
                simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_odhELT_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (β : AKE.FG.Budget) :
    genSlotODHAdvantage .dh2 true good
      (fgOdhRed_ELT o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genSlotODHAdvantage_zero_of_false
  intro b real x hx
  dsimp only [fgOdhRed_ELT] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_odhESS_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (reqMode : AKE.FG.HandshakeType) (β : AKE.FG.Budget) :
    Protocols.Models.PQXDHGen.UAKE.genODHAdvantage good
      (fgOdhRedESSCore o prm dhNorm reqMode (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genODHAdvantage_zero_of_false
  intro b real x hx
  dsimp only [fgOdhRedESSCore] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
              simQ_bind_pure_false _ _ _ _ hy

private theorem idleFGA_odhEE_zero {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
    [DecidableEq t.Key] [DecidableEq DHNorm] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (good : t.Bytes → Prop) (β : AKE.FG.Budget) :
    genSlotODHAdvantage .dh4 false good
      (fgOdhRed_EE_peer o prm dhNorm (idleFGA : FGAdversary t n_p n_ss) β) = 0 := by
  apply genSlotODHAdvantage_zero_of_false
  intro b real x hx
  dsimp only [fgOdhRed_EE_peer] at hx
  split_ifs at hx with h0
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  · simp only [runFGSim, idleFGA, simulateQ_pure, StateT.run_pure, pure_bind,
      fgDistOutput_false] at hx
    exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_pure_false _ _ _ _ hy

/-- **Fixture 1c (`fg_nontrivial_toy_d0`):** At `Fin 64`, `p = s = I = R = 1, D = 0`, `Key = Fin 4`,
`δ = 0`, evaluating all actual named reductions on `idleFGA` yields exact Theorem 5.2 RHS
`22 / 64 < 1 / 2` and exact Theorem 5.1 RHS `26 / 64 < 1 / 2`. -/
theorem fg_nontrivial_toy_d0 :
    let o := fgToyOps 64 (0 : Fin 4)
    let prm := fgToyPrm 64 (Key := Fin 4) 1
    let A : FGAdversary (fgToyTypes 64 (Fin 4)) 1 1 := idleFGA
    let β : AKE.FG.Budget := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩
    let N_DH := fgNumDH 1 1 β
    let N_KEM := fgNumKEM 1 1 β
    let ε_ecpk : ℝ := 1 / 64
    let ε_pk : ℝ := 1 / 64
    let ε_dh : ℝ := 1 / 64
    let δ : ℝ≥0∞ := 0
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card (Fin 64) : ℝ)
    let rhs52 :=
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm id A β)
      + ((1 : ℕ) * (1 : ℕ) * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 64)
              (fgCcaRed52_ESS o prm id A β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 64)
              (fgPrfRed52_ESS o prm id A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 64)
              (fgCcaRed52_EE o prm id A β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 64)
              (fgPrfRed52_EE o prm id A β)
           + ssHit)
    let rhs51 :=
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm id A β)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_LTSS o prm id A β).advantage.toReal
          + ((1 : ℕ) * (1 : ℕ) * β.initSends : ℝ) *
              (genODH2Advantage true fgToyGood (fgOdh2Red_LTSS o prm id A β) + dhHit))
      + ((1 : ℕ) * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true fgToyGood (fgOdhRed_ELT o prm id A β) + dhHit)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_ESS_full o prm id A β).advantage.toReal
          + ((1 : ℕ) * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                (fgOdhRed_ESS_full o prm id A β) + dhHit))
      + ((1 : ℕ) : ℝ) * ((fgSigRed_ESS_red o prm id A β).advantage.toReal
          + ((1 : ℕ) * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                    (fgOdhRed_ESS_red o prm id A β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 64)
                      (fgCcaRed_ESS_red o prm id A β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 64)
                      (fgPrfRed_ESS_red o prm id A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false fgToyGood (fgOdhRed_EE_peer o prm id A β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 64)
                  (fgCcaRed_EE_peer o prm id A β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 64)
                  (fgPrfRed_EE_peer o prm id A β)
               + ssHit)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_EE_sig o prm id A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 64)
                  (fgCcaRed_EE_sig o prm id A β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 64)
                  (fgPrfRed_EE_sig o prm id A β)
               + ssHit))
    rhs52 = 22 / 64 ∧ rhs52 < 1 / 2 ∧ rhs51 = 26 / 64 ∧ rhs51 < 1 / 2 := by
  intro o prm A β N_DH N_KEM ε_ecpk ε_pk ε_dh δ dhHit ssHit rhs52 rhs51
  have hBind : genLeakBindAdvantage o (max 2 N_KEM) (fgBindRedCore o prm id A β) = 0 :=
    idleFGA_bindAdv_zero o prm id β
  have hSig : (fgSigRedCore o prm id A β).advantage.toReal = 0 :=
    idleFGA_sigAdv_zero o prm id β
  have h52 : rhs52 = 22 / 64 := by
    dsimp only [rhs52, fgBindRed52, fgCcaRed52_ESS, fgPrfRed52_ESS, fgCcaRed52_EE, fgPrfRed52_EE]
    rw [hBind, idleFGA_ccaSS_zero, idleFGA_prfSS_zero, idleFGA_ccaEE_zero, idleFGA_prfEE_zero]
    dsimp only [N_DH, N_KEM, fgNumDH, fgNumKEM, ε_ecpk, ε_pk, δ, ssHit, β]
    simp only [Fintype.card_fin, ENNReal.toReal_zero]
    norm_num
  have h51 : rhs51 = 26 / 64 := by
    dsimp only [rhs51, fgBindRed51, fgSigRed_LTSS, fgSigRed_ESS_full, fgSigRed_ESS_red,
      fgSigRed_EE_sig, fgOdhRed_ESS_full, fgOdhRed_ESS_red, fgCcaRed_ESS_red, fgPrfRed_ESS_red,
      fgCcaRed_EE_peer, fgPrfRed_EE_peer, fgCcaRed_EE_sig, fgPrfRed_EE_sig]
    rw [hBind, hSig, idleFGA_odh2_zero, idleFGA_odhELT_zero, idleFGA_odhESS_zero,
      idleFGA_odhESS_zero, idleFGA_ccaSS_zero, idleFGA_prfSS_zero, idleFGA_odhEE_zero,
      idleFGA_ccaEE_zero, idleFGA_prfEE_zero, idleFGA_ccaEE_zero, idleFGA_prfEE_zero]
    dsimp only [N_DH, N_KEM, fgNumDH, fgNumKEM, ε_ecpk, ε_pk, ε_dh, δ, dhHit, ssHit, β]
    simp only [Fintype.card_fin, ENNReal.toReal_zero]
    norm_num
  exact ⟨h52, by linarith, h51, by linarith⟩

/-- **Fixture 1d (`fg_nontrivial_toy_d1`):** At `Fin 128`, `p = s = I = R = 1, D = 1`,
`Key = Fin 4`, `δ = 0`, evaluating all actual named reductions on `idleFGA` yields exact
Theorem 5.2 RHS `24 / 128 = 3 / 16 < 1 / 2` and exact Theorem 5.1 RHS
`32 / 128 = 1 / 4 < 1 / 2`. -/
theorem fg_nontrivial_toy_d1 :
    let o := fgToyOps 128 (0 : Fin 4)
    let prm := fgToyPrm 128 (Key := Fin 4) 1
    let A : FGAdversary (fgToyTypes 128 (Fin 4)) 1 1 := idleFGA
    let β : AKE.FG.Budget := ⟨1, 1, 1, 0, 0, 0, 0, 0⟩
    let N_DH := fgNumDH 1 1 β
    let N_KEM := fgNumKEM 1 1 β
    let ε_ecpk : ℝ := 1 / 128
    let ε_pk : ℝ := 1 / 128
    let ε_dh : ℝ := 1 / 128
    let δ : ℝ≥0∞ := 0
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card (Fin 128) : ℝ)
    let rhs52 :=
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed52 o prm id A β)
      + ((1 : ℕ) * (1 : ℕ) * β.initSends : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 128)
              (fgCcaRed52_ESS o prm id A β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 128)
              (fgPrfRed52_ESS o prm id A β)
           + ssHit)
      + (β.initSends * β.respCreates : ℝ) *
          (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 128)
              (fgCcaRed52_EE o prm id A β)
           + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 128)
              (fgPrfRed52_EE o prm id A β)
           + ssHit)
    let rhs51 :=
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm id A β)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_LTSS o prm id A β).advantage.toReal
          + ((1 : ℕ) * (1 : ℕ) * β.initSends : ℝ) *
              (genODH2Advantage true fgToyGood (fgOdh2Red_LTSS o prm id A β) + dhHit))
      + ((1 : ℕ) * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true fgToyGood (fgOdhRed_ELT o prm id A β) + dhHit)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_ESS_full o prm id A β).advantage.toReal
          + ((1 : ℕ) * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                (fgOdhRed_ESS_full o prm id A β) + dhHit))
      + ((1 : ℕ) : ℝ) * ((fgSigRed_ESS_red o prm id A β).advantage.toReal
          + ((1 : ℕ) * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                    (fgOdhRed_ESS_red o prm id A β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 128)
                      (fgCcaRed_ESS_red o prm id A β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 128)
                      (fgPrfRed_ESS_red o prm id A β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false fgToyGood (fgOdhRed_EE_peer o prm id A β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 128)
                  (fgCcaRed_EE_peer o prm id A β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 128)
                  (fgPrfRed_EE_peer o prm id A β)
               + ssHit)
      + ((1 : ℕ) : ℝ) * ((fgSigRed_EE_sig o prm id A β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 128)
                  (fgCcaRed_EE_sig o prm id A β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 128)
                  (fgPrfRed_EE_sig o prm id A β)
               + ssHit))
    rhs52 = 3 / 16 ∧ rhs52 < 1 / 2 ∧ rhs51 = 1 / 4 ∧ rhs51 < 1 / 2 := by
  intro o prm A β N_DH N_KEM ε_ecpk ε_pk ε_dh δ dhHit ssHit rhs52 rhs51
  have hBind : genLeakBindAdvantage o (max 2 N_KEM) (fgBindRedCore o prm id A β) = 0 :=
    idleFGA_bindAdv_zero o prm id β
  have hSig : (fgSigRedCore o prm id A β).advantage.toReal = 0 :=
    idleFGA_sigAdv_zero o prm id β
  have h52 : rhs52 = 3 / 16 := by
    dsimp only [rhs52, fgBindRed52, fgCcaRed52_ESS, fgPrfRed52_ESS, fgCcaRed52_EE, fgPrfRed52_EE]
    rw [hBind, idleFGA_ccaSS_zero, idleFGA_prfSS_zero, idleFGA_ccaEE_zero, idleFGA_prfEE_zero]
    dsimp only [N_DH, N_KEM, fgNumDH, fgNumKEM, ε_ecpk, ε_pk, δ, ssHit, β]
    simp only [Fintype.card_fin, ENNReal.toReal_zero]
    norm_num
  have h51 : rhs51 = 1 / 4 := by
    dsimp only [rhs51, fgBindRed51, fgSigRed_LTSS, fgSigRed_ESS_full, fgSigRed_ESS_red,
      fgSigRed_EE_sig, fgOdhRed_ESS_full, fgOdhRed_ESS_red, fgCcaRed_ESS_red, fgPrfRed_ESS_red,
      fgCcaRed_EE_peer, fgPrfRed_EE_peer, fgCcaRed_EE_sig, fgPrfRed_EE_sig]
    rw [hBind, hSig, idleFGA_odh2_zero, idleFGA_odhELT_zero, idleFGA_odhESS_zero,
      idleFGA_odhESS_zero, idleFGA_ccaSS_zero, idleFGA_prfSS_zero, idleFGA_odhEE_zero,
      idleFGA_ccaEE_zero, idleFGA_prfEE_zero, idleFGA_ccaEE_zero, idleFGA_prfEE_zero]
    dsimp only [N_DH, N_KEM, fgNumDH, fgNumKEM, ε_ecpk, ε_pk, ε_dh, δ, dhHit, ssHit, β]
    simp only [Fintype.card_fin, ENNReal.toReal_zero]
    norm_num
  exact ⟨h52, by linarith, h51, by linarith⟩

/-! ### Honest relay adversary, completion, and cleanliness (Fixtures 1e–1f & Group 2) -/

/-- Oracle specification abbreviation for `fgToyTypes M Key`. -/
abbrev ToyFGSpec (M : ℕ) (Key : Type) (n_p n_ss : ℕ) :=
  unifSpec +
    AKE.FG.oracleSpec (Fin n_p) (Fin n_ss) (InitMsg (fgToyTypes M Key) n_p)
      (RespMsg (fgToyTypes M Key) n_p) (Bundle (fgToyTypes M Key)) (Wire (fgToyTypes M Key))
      (Fin M) (SSKeyPriv (fgToyTypes M Key)) (TripleKey (fgToyTypes M Key))

/-- Honest FG relay adversary for 2 users (Alice = `0`, Bob = `1`): opens responder `(1, 0)`
in mode `htype`, relays its bundle to initiator `(0, 0)`, delivers Alice's wire to `(1, 0)`,
tests `(0, 0)`, and outputs `false`. -/
def honestFGA (M : ℕ) (Key : Type) (htype : AKE.FG.HandshakeType) :
    FGAdversary (fgToyTypes M Key) 2 1 where
  run _ _ := do
    let (outB, _) ← query (spec := ToyFGSpec M Key 2 1)
      (Sum.inr (.send 1 0 (.create 0 0 htype)))
    match outB with
    | .bundle B =>
        let (outW, _) ← query (spec := ToyFGSpec M Key 2 1)
          (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
        match outW with
        | .wire w =>
            let _ ← query (spec := ToyFGSpec M Key 2 1)
              (Sum.inr (.send 1 0 (.deliver ⟨0, w⟩)))
            let _ ← query (spec := ToyFGSpec M Key 2 1) (Sum.inr (.test 0 0))
            pure false
        | _ => pure false
    | _ => pure false

/-- Targeted unfolding of `(fgToyOps M k₀).aliceDraw` without unfolding `fgToyOps` inside
`fgAliceTry`. -/
private theorem fgToyOps_aliceDraw {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) (pk : Fin M) :
    (fgToyOps M k₀).aliceDraw pk = (do
      let a ← ($ᵗ Fin M : ProbComp (Fin M))
      let ss ← ($ᵗ Fin M : ProbComp (Fin M))
      pure (.ok (a, a), .ok ((false, ss), (pk, false, ss)))) := rfl

/-- Exact execution lemma for `fgToyOps`: `fgAliceTry` on a valid bundle with valid draws
succeeds deterministically. -/
private theorem fgToy_aliceTry_ok {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) {n_p : ℕ}
    (u v : Fin n_p) (ikU : EC (fgToyTypes M Key)) (ltpkV : Fin M)
    (B : Bundle (fgToyTypes M Key)) (ek : Fin M) (ss : Fin M)
    (hId : B.identity = ltpkV)
    (hSigS : B.signedSig = (ltpkV, (false, B.signed)))
    (hSigK : B.kyberSig = (ltpkV, (true, B.kyber))) :
    fgAliceTry (fgToyOps M k₀) (fgToyPrm M n_p) u v ikU ltpkV B
        (.ok (ek, ek)) (.ok ((false, ss), (B.kyber, false, ss))) =
      .ok ⟨⟨ikU, (ek, ek), B.identity, B.signed, B.one, B.signed, B.kyber, false⟩,
        ⟨k₀, k₀, 0, k₀⟩, (B.kyber, false, ss)⟩ := by
  unfold fgAliceTry Protocols.Models.PQXDHGen.aliceStep Protocols.Models.PQXDHGen.aliceCore
  simp only [fgToyOps, hId, hSigS, hSigK, decide_true, ↓reduceIte]
  cases B.one <;> rfl

/-- Exact execution lemma for `fgToyOps`: `fgBobTry` on a matching wire succeeds
deterministically. -/
private theorem fgToy_bobTry_ok {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) {n_p : ℕ}
    (resp sender : Fin n_p) (ltpkS : Fin M) (ikR spkR : EC (fgToyTypes M Key))
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession (fgToyTypes M Key))
    (w : Wire (fgToyTypes M Key))
    (hId : w.identity = ltpkS) (hSigned : w.signedId = spkR.1)
    (ct : Fin M × Bool × Fin M) (hPay : w.payload = some (s.pq.1, ct))
    (hCtPk : ct.1 = s.pq.2)
    (hOne : match s.opk, w.oneId with
      | none, none => True
      | some k, some i => i = k.1
      | _, _ => False) :
    fgBobTry (fgToyOps M k₀) (fgToyPrm M n_p) resp sender ltpkS ikR spkR s w =
      .ok (some ⟨⟨ikR, spkR, s.opk, s.pq, w.identity, w.base, ct, false⟩, ⟨k₀, k₀, 0, k₀⟩⟩) := by
  cases hop : s.opk with
  | none =>
    cases hw : w.oneId with
    | none =>
      unfold fgBobTry Protocols.Models.PQXDHGen.bobStep Protocols.Models.PQXDHGen.bobCore
      simp [fgToyOps, fgStoresOf, fgToyPrm, hId, hSigned, hPay, hCtPk, hop, hw,
        Protocols.Models.PQXDHGen.orError, liftExcept, ExceptT.run, ExceptT.mk, Option.mapM]
      rfl
    | some _ => simp [hop, hw] at hOne
  | some k =>
    cases hw : w.oneId with
    | none => simp [hop, hw] at hOne
    | some i =>
      simp only [hop, hw] at hOne
      subst hOne
      unfold fgBobTry Protocols.Models.PQXDHGen.bobStep Protocols.Models.PQXDHGen.bobCore
      simp [fgToyOps, fgStoresOf, fgToyPrm, hId, hSigned, hPay, hCtPk, hop, hw,
        Protocols.Models.PQXDHGen.orError, liftExcept, ExceptT.run, ExceptT.mk, Option.mapM]
      rfl

/-- Exact single-step evaluation of `runCreate` in `.reduced` mode for `fgToyOps`. -/
private theorem fgModelScheme_runCreate_reduced {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key)
    {n_p n_ss : ℕ} (prm : FGModelParams (fgToyTypes M Key) n_p)
    (lts : Fin n_p → EC (fgToyTypes M Key))
    (sss : Fin n_p → Fin n_ss → SSBatch (fgToyTypes M Key))
    (u : Fin n_p) (sDH sKEM : Fin n_ss) (σs σk : (fgToyTypes M Key).Sig)
    (hS : (sss u sDH).spkSig = .ok σs) (hK : (sss u sKEM).pqspkSig = .ok σk) :
    (fgModelScheme (fgToyOps M k₀) prm id n_ss).runCreate lts sss u sDH sKEM .reduced =
      pure (⟨u, none, .responder, .running, .reduced, none,
        some ⟨u, (lts u).1, (sss u sDH).spk.1, some (sss u sKEM).pqspk.1, none⟩,
        some ((sss u sDH).spk.1, some (sss u sKEM).pqspk.1), none, none, false, false,
        .respAwaiting sDH sKEM .reduced ⟨none, (sss u sKEM).pqspk, σk⟩ ()⟩,
        .bundle (fgBundleOf prm (lts u).1 (sss u sDH).spk.1 σs
          ⟨none, (sss u sKEM).pqspk, σk⟩)) := by
  simp [fgModelScheme, fgSim, fgRealHooks, fgOpenDraw, hS, hK]

/-- Exact single-step evaluation of `runInit` on a validly signed bundle for `fgToyOps`. -/
private theorem fgModelScheme_runInit_ok {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key)
    {n_p n_ss : ℕ} (lts : Fin n_p → EC (fgToyTypes M Key))
    (sss : Fin n_p → Fin n_ss → SSBatch (fgToyTypes M Key))
    (u v : Fin n_p) (B : Bundle (fgToyTypes M Key))
    (hId : B.identity = (lts v).1)
    (hSigS : B.signedSig = ((lts v).1, (false, B.signed)))
    (hSigK : B.kyberSig = ((lts v).1, (true, B.kyber))) :
    (fgModelScheme (fgToyOps M k₀) (fgToyPrm M n_p) id n_ss).runInit lts sss u ⟨v, B⟩ = (do
      let a ← ($ᵗ Fin M : ProbComp (Fin M))
      let ss ← ($ᵗ Fin M : ProbComp (Fin M))
      let av : AView (fgToyTypes M Key) :=
        ⟨⟨lts u, (a, a), B.identity, B.signed, B.one, B.signed, B.kyber, false⟩,
          ⟨k₀, k₀, 0, k₀⟩, (B.kyber, false, ss)⟩
      let htype : AKE.FG.HandshakeType := if B.one.isSome then .full else .reduced
      let sspkKem := match B.one with | some _ => none | none => some B.kyber
      let epkRaw := B.one.map fun opk => (opk, B.kyber)
      let cid : Cid (fgToyTypes M Key) (Fin M) n_p :=
        ⟨v, B.identity, B.signed, sspkKem, epkRaw⟩
      let sid : Sid (fgToyTypes M Key) (Fin M) n_p :=
        ⟨u, v, (lts u).1, B.identity, B.signed, sspkKem, epkRaw, a, (B.kyber, false, ss)⟩
      pure (⟨u, some v, .initiator, .accepted, htype, some sid, some cid,
        some (B.signed, sspkKem), epkRaw, some (k₀, k₀, k₀), false, false, .empty⟩,
        .wire (fgWireOf (fgToyPrm M n_p) B av))) := by
  unfold fgModelScheme fgSim fgRealHooks
  simp only [fgToyOps_aliceDraw, bind_assoc, pure_bind]
  refine congrArg (fun k => ($ᵗ Fin M : ProbComp (Fin M)) >>= k) (funext fun a => ?_)
  refine congrArg (fun k => ($ᵗ Fin M : ProbComp (Fin M)) >>= k) (funext fun ss => ?_)
  rw [fgToy_aliceTry_ok k₀ u v (lts u) (lts v).1 B a ss hId hSigS hSigK]
  cases B.one <;> simp [tripleOf]

/-- Exact single-step evaluation of `runDeliver` on a matching wire for `fgToyOps`. -/
private theorem fgModelScheme_runDeliver_ok {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key)
    {n_p n_ss : ℕ} (lts : Fin n_p → EC (fgToyTypes M Key))
    (sss : Fin n_p → Fin n_ss → SSBatch (fgToyTypes M Key))
    (π : FGSession (fgToyTypes M Key) (Fin M) n_p n_ss Unit)
    (ssidDH ssidKEM : Fin n_ss) (htype : AKE.FG.HandshakeType)
    (s : Protocols.Models.PQXDHGen.UAKE.BobSession (fgToyTypes M Key))
    (sender : Fin n_p) (w : Wire (fgToyTypes M Key)) (ct : Fin M × Bool × Fin M)
    (hProto : π.proto = .respAwaiting ssidDH ssidKEM htype s ())
    (hOneMatch : w.oneId.isSome = s.opk.isSome)
    (hId : w.identity = (lts sender).1) (hSigned : w.signedId = (sss π.oid ssidDH).spk.1)
    (hPay : w.payload = some (s.pq.1, ct)) (hCtPk : ct.1 = s.pq.2)
    (hOne : match s.opk, w.oneId with
      | none, none => True
      | some k, some i => i = k.1
      | _, _ => False) :
    (fgModelScheme (fgToyOps M k₀) (fgToyPrm M n_p) id n_ss).runDeliver lts sss π ⟨sender, w⟩ =
      pure ({ π with
        pid := some sender
        stexec := .accepted
        sid := some ⟨sender, π.oid, w.identity, (lts π.oid).1, (sss π.oid ssidDH).spk.1,
          match htype with | .full => none | .reduced => some s.pq.1,
          match htype, s.opk with | .full, some opk => some (opk.1, s.pq.1) | _, _ => none,
          w.base, ct⟩
        key := some (k₀, k₀, k₀)
        proto := .respDone }, .none) := by
  unfold fgModelScheme fgSim fgRealHooks
  simp only [hProto, hOneMatch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [fgToy_bobTry_ok k₀ π.oid sender (lts sender).1 (lts π.oid) (sss π.oid ssidDH).spk s w
    hId hSigned ct hPay hCtPk hOne]
  cases htype <;> cases hop : s.opk <;> simp [tripleOf]

set_option maxHeartbeats 1600000 in
-- Symbolic execution of all four `honestFGA` oracle steps over `ExpWithEnv`.
/-- Helper: every execution in the support of `ExpWithEnv` on `honestFGA` completes with both
sessions `(0, 0)` and `(1, 0)` accepted, matching `sid`/`cid`/keys, `sound`, `fresh cleanPQXDH`,
and `fresh cleanPQXDHQ`. -/
private theorem honestFGA_support_complete (M : ℕ) [NeZero M] {Key : Type} [DecidableEq Key]
    [SampleableType Key] (k₀ : Key) (htype : AKE.FG.HandshakeType) :
    ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
      (fgModelScheme (fgToyOps M k₀) (fgToyPrm M 2) id 1) (honestFGA M Key htype)),
      x.1 = false ∧
      x.2.2.testSess = some (0, 0) ∧
      (∃ πA πB,
        x.2.2.sessions.lookup (0, 0) = some πA ∧
        x.2.2.sessions.lookup (1, 0) = some πB ∧
        πA.stexec = .accepted ∧ πB.stexec = .accepted ∧
        πA.sid = πB.sid ∧ πA.sid.isSome ∧
        πA.cid = πB.cid ∧ πA.cid.isSome ∧
        πA.key = some (k₀, k₀, k₀) ∧ πB.key = some (k₀, k₀, k₀)) ∧
      AKE.FG.sound x.2.2 ∧
      AKE.FG.fresh cleanPQXDH x.2.2 ∧
      AKE.FG.fresh cleanPQXDHQ x.2.2 := by
  intro ⟨b', btest, env⟩ hx
  unfold AKE.FG.ExpWithEnv at hx
  simp only [ProbCompRuntime.probComp, ProbCompLift.id,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
  injection heq with hb' hrest
  injection hrest with hbt henv
  subst hb' hbt henv
  obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support k₀ hsetup
  have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
  obtain ⟨hSpk1, hSpkSig1, hPq1, hPqSig1⟩ := hSssEq 1 0
  unfold honestFGA at hsim
  rw [simQ_query_bind, mem_support_bind_iff] at hsim
  obtain ⟨⟨⟨outB, stB⟩, env1⟩, hq1, hsim1⟩ := hsim
  rw [fgOracleImpl_inr] at hq1
  -- Step 1: create (1, 0)
  have h1 : ∃ sB B,
      outB = .bundle B ∧
      B = fgBundleOf (fgToyPrm M 2) (lts 1).1 (sss 1 0).spk.1
        ((lts 1).2, (false, (sss 1 0).spk.1)) sB ∧
      sB.pq.1 = sB.pq.2 ∧
      sB.pqSig = ((lts 1).2, (true, sB.pq.1)) ∧
      (htype = .full → ∃ opk : Fin M, sB.opk = some (opk, opk)) ∧
      (htype = .reduced → sB.opk = none ∧ sB.pq = (sss 1 0).pqspk) ∧
      env1 = ⟨fun u => (lts u).1, fun u s => (sss u s).pub, fun _ => false, fun _ _ _ => false,
        [((1, 0), ⟨1, none, .responder, .running, htype, none,
          some ⟨1, (lts 1).1, (sss 1 0).spk.1,
            match htype with | .full => none | .reduced => some sB.pq.1,
            match htype, sB.opk with | .full, some opk => some (opk.1, sB.pq.1) | _, _ => none⟩,
          some ((sss 1 0).spk.1, match htype with | .full => none | .reduced => some sB.pq.1),
          match htype, sB.opk with | .full, some opk => some (opk.1, sB.pq.1) | _, _ => none,
          none, false, false, .respAwaiting 0 0 htype sB ()⟩)],
        none⟩ := by
    cases htype with
    | full =>
      simp only [AKE.FG.opImpl, fgModelScheme, fgSim, fgRealHooks, fgOpenDraw, fgToyOps,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_get, StateT.run_set,
        List.lookup, pure_bind, bind_map_left, bind_assoc, mem_support_bind_iff, hSpkSig1,
        Option.map_some, Option.isSome_some,
        show (AKE.FG.HandshakeType.full == .full) = true from rfl, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
      obtain ⟨opk, -, pq, -, hq1⟩ := hq1
      injection hq1 with hres1 henv1
      injection hres1 with houtB _
      refine ⟨⟨some (opk, opk), (pq, pq), ((lts 1).2, (true, pq))⟩, _, houtB, rfl, rfl, rfl,
        fun _ => ⟨opk, rfl⟩, fun h => (by cases h), henv1⟩
    | reduced =>
      simp only [AKE.FG.opImpl, fgModelScheme, fgSim, fgRealHooks, fgOpenDraw, fgToyOps,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_get, StateT.run_set,
        List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1, Option.map_some,
        Option.isSome_none, show (AKE.FG.HandshakeType.reduced == .full) = false from rfl,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession,
        AKE.FG.upsertSession] at hq1
      injection hq1 with hres1 henv1
      injection hres1 with houtB _
      refine ⟨⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩, _, houtB,
        rfl, hPq1, rfl, fun h => (by cases h), fun _ => ⟨rfl, rfl⟩, henv1⟩
  obtain ⟨sB, B, rfl, hBdef, hPqEq, hPqSig, hFullOpk, hRedOpk, henv1⟩ := h1
  rw [henv1] at hsim1
  -- Step 2: init (0, 0)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim1
  obtain ⟨⟨⟨outW, stW⟩, env2⟩, hq2, hsim2⟩ := hsim1
  rw [fgOracleImpl_inr] at hq2
  have hAlice : ∀ a ss,
      fgAliceTry (fgToyOps M k₀) (fgToyPrm M 2) 0 1 (lts 0) (lts 1).1 B
        (.ok (a, a)) (.ok ((false, ss), (B.kyber, false, ss))) =
      .ok ⟨⟨lts 0, (a, a), B.identity, B.signed, B.one, B.signed, B.kyber, false⟩,
        ⟨k₀, k₀, 0, k₀⟩, (B.kyber, false, ss)⟩ := fun a ss =>
    fgToy_aliceTry_ok k₀ 0 1 (lts 0) (lts 1).1 B a ss
      (by simp [hBdef, fgBundleOf])
      (by simp [hBdef, fgBundleOf, hLts1])
      (by simp [hBdef, fgBundleOf, hLts1, hPqSig])
  simp only [AKE.FG.opImpl, fgModelScheme, fgSim, fgRealHooks, fgToyOps_aliceDraw, StateT.run_bind,
    StateT.run_monadLift, monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind,
    bind_map_left, bind_assoc, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq2
  simp only [mem_support_bind_iff] at hq2
  obtain ⟨ekA, -, ssA, -, xA, hxA, hq2⟩ := hq2
  rw [hAlice ekA ssA] at hxA
  simp only [support_pure, Set.mem_singleton_iff] at hxA
  subst hxA
  simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq2
  injection hq2 with h2 henv2
  injection h2 with houtW _
  subst houtW henv2
  -- Step 3: deliver (1, 0)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim2
  obtain ⟨⟨⟨outD, stD⟩, env3⟩, hq3, hsim3⟩ := hsim2
  rw [fgOracleImpl_inr] at hq3
  have hOneMatch : (fgWireOf (fgToyPrm M 2) B
      ⟨⟨lts 0, (ekA, ekA), B.identity, B.signed, B.one, B.signed, B.kyber, false⟩,
        ⟨k₀, k₀, 0, k₀⟩, (B.kyber, false, ssA)⟩).oneId.isSome = sB.opk.isSome := by
    simp [fgWireOf, hBdef, fgBundleOf]
  simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_get,
    StateT.run_set, List.lookup, beq_self_eq_true, and_self, ↓reduceIte, pure_bind,
    bind_assoc] at hq3
  rw [fgModelScheme_runDeliver_ok k₀ lts sss _ 0 0 htype sB 0 _ (sB.pq.1, false, ssA) rfl
    hOneMatch (by simp [fgWireOf]) (by simp [fgWireOf, hBdef, fgBundleOf, fgToyPrm])
    (by simp [fgWireOf, hBdef, fgBundleOf, fgToyPrm]) hPqEq
    (by cases hop : sB.opk <;> simp [fgWireOf, hBdef, fgBundleOf, fgToyPrm, hop]),
    pure_bind] at hq3
  simp only [AKE.FG.sanitizeDeliveredSession, AKE.FG.upsertSession, fgWireOf, ↓reduceIte] at hq3
  injection hq3 with _ henv3
  subst henv3
  -- Step 4: test (0, 0)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim3
  obtain ⟨⟨testOut, env4⟩, hq4, hsim4⟩ := hsim3
  rw [fgOracleImpl_inr] at hq4
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim4
  injection hsim4 with hres_eq henv_eq
  subst hres_eq; subst env
  simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
    StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at hq4
  rw [mem_support_bind_iff] at hq4
  obtain ⟨_, -, hq4⟩ := hq4
  erw [StateT.run_pure] at hq4
  simp only [support_pure, Set.mem_singleton_iff] at hq4
  have hEnv4 : ∃ πB πA,
      env4.sessions = [((1, 0), πB), ((0, 0), πA)] ∧
      env4.testSess = some (0, 0) ∧
      env4.corrLT = (fun _ => false) ∧
      env4.corrSS = (fun _ _ _ => false) ∧
      env4.sspk = (fun u s => (sss u s).pub) ∧
      πA.oid = 0 ∧ πA.pid = some 1 ∧ πA.role = .initiator ∧ πA.stexec = .accepted ∧
      πA.type = htype ∧ πA.revealed = false ∧ πA.pcorr = false ∧
      πA.key = some (k₀, k₀, k₀) ∧
      πB.oid = 1 ∧ πB.pid = some 0 ∧ πB.role = .responder ∧ πB.stexec = .accepted ∧
      πB.type = htype ∧ πB.revealed = false ∧
      πB.key = some (k₀, k₀, k₀) ∧
      πA.sid = πB.sid ∧ πA.sid.isSome ∧
      πA.cid = πB.cid ∧ πA.cid.isSome ∧
      (htype = .reduced → πA.sspks = some ((sss 1 0).spk.1, some (sss 1 0).pqspk.1)) := by
    injection hq4 with _ henv4; rw [henv4]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, fun hred => ?_⟩
    · cases htype with
      | full => obtain ⟨opk, hopk⟩ := hFullOpk rfl; simp [hBdef, fgBundleOf, hopk]
      | reduced => obtain ⟨hopk, -⟩ := hRedOpk rfl; simp [hBdef, fgBundleOf, hopk]
    · cases htype with
      | full => obtain ⟨opk, hopk⟩ := hFullOpk rfl; simp [hBdef, fgBundleOf, hopk]
      | reduced => obtain ⟨hopk, -⟩ := hRedOpk rfl; simp [hBdef, fgBundleOf, hopk]
    · cases htype with
      | full => obtain ⟨opk, hopk⟩ := hFullOpk rfl; simp [hBdef, fgBundleOf, hopk]
      | reduced => obtain ⟨hopk, -⟩ := hRedOpk rfl; simp [hBdef, fgBundleOf, hopk]
    · obtain ⟨hopk, hpq⟩ := hRedOpk hred; simp [hBdef, fgBundleOf, hopk, hpq]
  obtain ⟨πB, πA, hses, hts, hclt, hcss, hsspk, hAoid, hApid, hArole, hAst, hAtype, hArev,
    hApcorr, hAkey, hBoid, hBpid, hBrole, hBst, hBtype, hBrev, hBkey,
    hSidEq, hSidSome, hCidEq, hCidSome, hRedSspks⟩ := hEnv4
  have hLookupA : env4.sessions.lookup (0, 0) = some πA := by
    rw [hses]; rfl
  have hLookupB : env4.sessions.lookup (1, 0) = some πB := by
    rw [hses]; rfl
  have hSound : AKE.FG.sound env4 := by
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
      rw [hses] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hBkey.trans hAkey.symm, hBtype.trans hAtype.symm, hCidEq.symm⟩
      · exact ⟨hAkey.trans hBkey.symm, hAtype.trans hBtype.symm, hCidEq⟩
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ hr₁
      rw [hses] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [hBrole] at hr₁; cases hr₁
      · exact hBrole
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
      rw [hses] at hp₁ hp₂ hp₃
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
  have hPeer : cleanpeerE env4 (0, 0) πA :=
    Or.inl ⟨hArole, ((1, 0), πB), by simp [hses], show ((1 : Fin 2), 0) ≠ (0, 0) by decide,
      hBrole, hCidEq.symm, hCidSome⟩
  have hElt : cleanELT env4 (0, 0) πA := Or.inl ⟨hArole, 1, hApid, by simp [hclt]⟩
  have hClean : cleanPQXDH env4 (0, 0) πA := by
    unfold cleanPQXDH
    rw [hAtype]
    cases htype with
    | full => exact Or.inr (Or.inl hPeer)
    | reduced => exact Or.inr (Or.inl hElt)
  have hCleanQ : cleanPQXDHQ env4 (0, 0) πA := by
    unfold cleanPQXDHQ
    rw [hAtype]
    cases htype with
    | full => exact hPeer
    | reduced =>
      refine Or.inl ⟨hArole, 1, 0, hApid, ?_, ?_⟩
      · simp [hRedSspks rfl, hsspk, SSBatch.pub]
      · rintro ⟨u, s, -, hcorr⟩
        simp [hcss] at hcorr
  have hFreshCommon : ∀ (c : AKE.FG.Clean (Fin 2) (FGEnv (fgToyTypes M Key) (Fin M) 2 1 Unit)
      (FGSession (fgToyTypes M Key) (Fin M) 2 1 Unit)),
      c env4 (0, 0) πA → AKE.FG.fresh c env4 := by
    intro c hc
    refine ⟨(0, 0), πA, hts, hLookupA, hAst, hArev, ?_, hc⟩
    intro p hp hne hsid
    rw [hses] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hBrev
    · exact absurd rfl hne
  exact ⟨rfl, hts, ⟨πA, πB, hLookupA, hLookupB, hAst, hBst, hSidEq, hSidSome,
    hCidEq, hCidSome, hAkey, hBkey⟩, hSound, hFreshCommon _ hClean, hFreshCommon _ hCleanQ⟩

/-- Helper: whenever `ExpWithEnv` has `score = decide (false = btest)` on every execution in
support, `advantage = 0`. -/
private theorem advantage_zero_of_score_false
    {t : Types} {DHNorm : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Key]
    [DecidableEq DHNorm] [SampleableType t.Key]
    (o : Ops t) (prm : FGModelParams t n_p) (dhNorm : t.Pub → DHNorm)
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss Unit)
      (FGSession t DHNorm n_p n_ss Unit))
    (A : FGAdversary t n_p n_ss)
    (h : ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        (fgModelScheme o prm dhNorm n_ss) A),
      AKE.FG.score clean x.1 x.2.1 x.2.2 = decide (false = x.2.1)) :
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly clean
      (fgModelScheme o prm dhNorm n_ss) A = 0 := by
  unfold AKE.FG.advantage AKE.FG.Exp
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
  have hEq : Pr{let b ← (do
      let (b', btest, env) ← AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
        .initiatorOnly (fgModelScheme o prm dhNorm n_ss) A
      pure (AKE.FG.score clean b' btest env))}[b = true] =
    Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
      (fgModelScheme o prm dhNorm n_ss) A)}[decide (false = x.2.1) = true] := by
    rw [prEvent_bind_eq_tsum]
    have hRHS : Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
        .initiatorOnly (fgModelScheme o prm dhNorm n_ss) A)}[decide (false = x.2.1) = true] =
      Pr{let b ← (do
        let x ← AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
          (fgModelScheme o prm dhNorm n_ss) A
        pure (decide (false = x.2.1)))}[b = true] := by
      have hmap : (do
          let x ← AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
            (fgModelScheme o prm dhNorm n_ss) A
          pure (decide (false = x.2.1))) =
        (fun x => decide (false = x.2.1)) <$>
          (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
            (fgModelScheme o prm dhNorm n_ss) A) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hmap, prEvent_map]
    rw [hRHS, prEvent_bind_eq_tsum]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
        .initiatorOnly (fgModelScheme o prm dhNorm n_ss) A)
    · rcases x with ⟨b', btest, env⟩
      dsimp only
      rw [h (b', btest, env) hx]
    · have h0 : Pr{let a ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
          .initiatorOnly (fgModelScheme o prm dhNorm n_ss) A)}[a = x] = 0 := by
        rw [prEvent_eq_zero_iff]; intro a ha hax; exact hx (hax ▸ ha)
      rw [h0, zero_mul, zero_mul]
  rw [hEq]
  have hHalf : Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
      .initiatorOnly (fgModelScheme o prm dhNorm n_ss) A)}[decide (false = x.2.1) = true] =
      1 / 2 := by
    unfold AKE.FG.ExpWithEnv
    simp only [ProbCompRuntime.probComp, ProbCompLift.id]
    rw [prEvent_bind_eq_tsum]
    have hsetup : ∀ p : (Fin n_p → EC t) × (Fin n_p → Fin n_ss → SSBatch t),
        Pr{let x ← (do
          let btest ← ($ᵗ Bool : ProbComp Bool)
          let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
            (fgModelScheme o prm dhNorm n_ss) p.1 p.2 btest)
            (A.run (fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u))
              (fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s)))).run
              ⟨fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u),
               fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s),
               fun _ => false, fun _ _ _ => false, [], none⟩
          pure (b', btest, env))}[decide (false = x.2.1) = true] = 1 / 2 := by
      intro p
      rw [prEvent_bind_eq_tsum, tsum_fintype]
      simp only [Fintype.sum_bool, prEvent_bool_eq]
      have hf : Pr{let x ← (do
          let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
            (fgModelScheme o prm dhNorm n_ss) p.1 p.2 false)
            (A.run (fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u))
              (fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s)))).run
              ⟨fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u),
               fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s),
               fun _ => false, fun _ _ _ => false, [], none⟩
          pure (b', false, env))}[decide (false = x.2.1) = true] = 1 := by
        rw [prEvent_eq_one_iff]
        intro x hx
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨_, -, rfl⟩ := hx; rfl
      have ht : Pr{let x ← (do
          let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
            (fgModelScheme o prm dhNorm n_ss) p.1 p.2 true)
            (A.run (fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u))
              (fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s)))).run
              ⟨fun u => (fgModelScheme o prm dhNorm n_ss).extractLTPK (p.1 u),
               fun u s => (fgModelScheme o prm dhNorm n_ss).extractSSPub (p.2 u s),
               fun _ => false, fun _ _ _ => false, [], none⟩
          pure (b', true, env))}[decide (false = x.2.1) = true] = 0 := by
        rw [prEvent_eq_zero_iff]
        intro x hx
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨_, -, rfl⟩ := hx; simp
      rw [hf, ht, mul_one, mul_zero, zero_add]
    rw [tsum_congr (g := fun p =>
      Pr{let a ← (fgModelScheme o prm dhNorm n_ss).setup}[a = p] * (1 / 2 : ℝ≥0∞))
      (fun ⟨lts, sss⟩ => congrArg _ (hsetup (lts, sss))),
      ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  rw [hHalf]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [hhalf, sub_self, abs_zero]

/-- **Fixture 1e (`fg_honest_completes_full`):** Honest full-mode FG run completes with
probability `1` (both initiator and responder `.accepted`, equal `sid`, `cid`, and 96-byte
`TripleKey`) and has advantage `0`. -/
theorem fg_honest_completes_full :
    (Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
        (honestFGA 64 (Fin 4) .full))}[
      ∃ πA πB, x.2.2.sessions.lookup (0, 0) = some πA ∧
        x.2.2.sessions.lookup (1, 0) = some πB ∧
        πA.stexec = .accepted ∧ πB.stexec = .accepted ∧
        πA.sid = πB.sid ∧ πA.key = πB.key ∧ πA.key.isSome] = 1) ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
      (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
      (honestFGA 64 (Fin 4) .full) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [prEvent_eq_one_iff]
    intro x hx
    obtain ⟨-, -, ⟨πA, πB, hA, hB, hAst, hBst, hSid, -, -, -, hAk, hBk⟩, -, -, -⟩ :=
      honestFGA_support_complete 64 (0 : Fin 4) .full x hx
    exact ⟨πA, πB, hA, hB, hAst, hBst, hSid, hAk.trans hBk.symm, by simp [hAk]⟩
  · apply advantage_zero_of_score_false
    intro x hx
    obtain ⟨hb', -, -, hs, hf, -⟩ := honestFGA_support_complete 64 (0 : Fin 4) .full x hx
    simp [AKE.FG.score, hb', hs, hf]

/-- **Fixture 1f (`fg_honest_completes_reduced`):** Honest reduced-mode FG run completes with
probability `1` (both initiator and responder `.accepted`, equal `sid`, `cid`, and 96-byte
`TripleKey`) and has advantage `0`. -/
theorem fg_honest_completes_reduced :
    (Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
        (honestFGA 64 (Fin 4) .reduced))}[
      ∃ πA πB, x.2.2.sessions.lookup (0, 0) = some πA ∧
        x.2.2.sessions.lookup (1, 0) = some πB ∧
        πA.stexec = .accepted ∧ πB.stexec = .accepted ∧
        πA.sid = πB.sid ∧ πA.key = πB.key ∧ πA.key.isSome] = 1) ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
      (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
      (honestFGA 64 (Fin 4) .reduced) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [prEvent_eq_one_iff]
    intro x hx
    obtain ⟨-, -, ⟨πA, πB, hA, hB, hAst, hBst, hSid, -, -, -, hAk, hBk⟩, -, -, -⟩ :=
      honestFGA_support_complete 64 (0 : Fin 4) .reduced x hx
    exact ⟨πA, πB, hA, hB, hAst, hBst, hSid, hAk.trans hBk.symm, by simp [hAk]⟩
  · apply advantage_zero_of_score_false
    intro x hx
    obtain ⟨hb', -, -, hs, hf, -⟩ := honestFGA_support_complete 64 (0 : Fin 4) .reduced x hx
    simp [AKE.FG.score, hb', hs, hf]

/-! ## Section 2: Fixture 2 — Honest cleanliness and observable aborts -/

/-- **Fixture 2a (`fg_honest_clean_full`):** Unconditional full-mode honest cleanliness
(`sound ∧ fresh cleanPQXDH ∧ fresh cleanPQXDHQ` with probability `1`), plus an explicit
collision-free full-mode environment witnessing every Fig. 9 full-mode subpredicate. -/
theorem fg_honest_clean_full :
    (Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
        (honestFGA 64 (Fin 4) .full))}[
      AKE.FG.sound x.2.2 ∧ AKE.FG.fresh cleanPQXDH x.2.2 ∧ AKE.FG.fresh cleanPQXDHQ x.2.2] = 1) ∧
    (∃ (env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit)
       (π : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit),
      env.sessions.lookup (0, 0) = some π ∧
      cleanLTSS env π ∧ cleanELT env (0, 0) π ∧ cleanESS env (0, 0) π ∧
      cleanpeerE env (0, 0) π ∧ cleansigE env π ∧ noKemKeyConfusionFull env π ∧
      cleanEE env (0, 0) π ∧ cleanQ_EE env (0, 0) π ∧ cleanFull env (0, 0) π ∧
      cleanPQXDH env (0, 0) π ∧ cleanPQXDHQ env (0, 0) π) := by
  refine ⟨?_, ?_⟩
  · rw [prEvent_eq_one_iff]
    intro x hx
    obtain ⟨-, -, -, hS, hF, hFQ⟩ := honestFGA_support_complete 64 (0 : Fin 4) .full x hx
    exact ⟨hS, hF, hFQ⟩
  · let cid0 : Cid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 := ⟨1, 1, 2, none, some (5, 6)⟩
    let sid0 : Sid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 :=
      ⟨0, 1, 0, 1, 2, none, some (5, 6), 7, (6, false, 8)⟩
    let πA : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
      ⟨0, some 1, .initiator, .accepted, .full, some sid0, some cid0,
        some (2, none), some (5, 6), some (0, 0, 0), false, false, .empty⟩
    let πB : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
      ⟨1, some 0, .responder, .accepted, .full, some sid0, some cid0,
        some (2, none), some (5, 6), some (0, 0, 0), false, false, .respDone⟩
    let env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
      ⟨fun u => if u = 0 then 0 else 1,
       fun u _ => if u = 0 then ⟨10, .ok (0, (false, 10)), 11, .ok (0, (true, 11))⟩
         else ⟨2, .ok (1, (false, 2)), 3, .ok (1, (true, 3))⟩,
       fun _ => false, fun _ _ _ => false, [((1, 0), πB), ((0, 0), πA)], some (0, 0)⟩
    have hNoDH : ¬ corrSSDH env 2 := by rintro ⟨u, s, -, hc⟩; simp [env] at hc
    have hNoConf : noKemKeyConfusionFull env πA := by
      refine ⟨(5, 6), rfl, ?_⟩
      rintro ⟨u, s, hEq⟩
      fin_cases u <;> fin_cases s <;> simp [env] at hEq
    have hLTSS : cleanLTSS env πA := Or.inl ⟨rfl, rfl, ⟨2, rfl, hNoDH⟩, rfl⟩
    have hELT : cleanELT env (0, 0) πA := Or.inl ⟨rfl, 1, rfl, rfl⟩
    have hESS : cleanESS env (0, 0) πA :=
      Or.inl ⟨rfl, ⟨2, rfl, hNoDH⟩, fun _ hp => by simp [πA] at hp, rfl,
        fun hred => by cases hred⟩
    have hPeer : cleanpeerE env (0, 0) πA :=
      Or.inl ⟨rfl, ((1, 0), πB), by simp [env], by decide, rfl, rfl, rfl⟩
    have hSig : cleansigE env πA := ⟨rfl, rfl, hNoConf⟩
    exact ⟨env, πA, rfl, hLTSS, hELT, hESS, hPeer, hSig, hNoConf,
      Or.inl hPeer, hPeer, Or.inl (Or.inl hLTSS), Or.inl (Or.inl hLTSS), hPeer⟩

/-- **Fixture 2b (`fg_honest_clean_reduced`):** Unconditional reduced-mode honest cleanliness
(`sound ∧ fresh cleanPQXDH ∧ fresh cleanPQXDHQ` with probability `1`), plus an explicit
collision-free reduced-mode environment witnessing every Fig. 9 reduced-mode subpredicate. -/
theorem fg_honest_clean_reduced :
    (Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        (fgModelScheme (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) id 1)
        (honestFGA 64 (Fin 4) .reduced))}[
      AKE.FG.sound x.2.2 ∧ AKE.FG.fresh cleanPQXDH x.2.2 ∧ AKE.FG.fresh cleanPQXDHQ x.2.2] = 1) ∧
    (∃ (env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit)
       (π : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit),
      env.sessions.lookup (0, 0) = some π ∧
      cleanLTSS env π ∧ cleanELT env (0, 0) π ∧ cleanESS env (0, 0) π ∧
      noKemKeyConfusionReduced env π ∧ cleanQ_ESS env (0, 0) π ∧
      cleanReduced env (0, 0) π ∧ cleanPQXDH env (0, 0) π ∧ cleanPQXDHQ env (0, 0) π) := by
  refine ⟨?_, ?_⟩
  · rw [prEvent_eq_one_iff]
    intro x hx
    obtain ⟨-, -, -, hS, hF, hFQ⟩ := honestFGA_support_complete 64 (0 : Fin 4) .reduced x hx
    exact ⟨hS, hF, hFQ⟩
  · let cid0 : Cid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 := ⟨1, 1, 2, some 3, none⟩
    let sid0 : Sid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 :=
      ⟨0, 1, 0, 1, 2, some 3, none, 7, (3, false, 8)⟩
    let πA : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
      ⟨0, some 1, .initiator, .accepted, .reduced, some sid0, some cid0,
        some (2, some 3), none, some (0, 0, 0), false, false, .empty⟩
    let env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
      ⟨fun u => if u = 0 then 0 else 1,
       fun u _ => if u = 0 then ⟨10, .ok (0, (false, 10)), 11, .ok (0, (true, 11))⟩
         else ⟨2, .ok (1, (false, 2)), 3, .ok (1, (true, 3))⟩,
       fun _ => false, fun _ _ _ => false, [((0, 0), πA)], some (0, 0)⟩
    have hNoDH : ¬ corrSSDH env 2 := by rintro ⟨u, s, -, hc⟩; simp [env] at hc
    have hNoKEM : ¬ corrSSKEM env 3 := by rintro ⟨u, s, -, hc⟩; simp [env] at hc
    have hNoConf : noKemKeyConfusionReduced env πA :=
      fun _ => ⟨3, rfl, ⟨1, 0, rfl⟩⟩
    have hLTSS : cleanLTSS env πA := Or.inl ⟨rfl, rfl, ⟨2, rfl, hNoDH⟩, rfl⟩
    have hELT : cleanELT env (0, 0) πA := Or.inl ⟨rfl, 1, rfl, rfl⟩
    have hESS : cleanESS env (0, 0) πA :=
      Or.inl ⟨rfl, ⟨2, rfl, hNoDH⟩, fun pk hp => by
        simp only [πA, Option.bind_some, Option.some.injEq] at hp; subst hp; exact hNoKEM,
        rfl, hNoConf⟩
    have hQESS : cleanQ_ESS env (0, 0) πA :=
      Or.inl ⟨rfl, 1, 0, rfl, rfl, hNoKEM⟩
    exact ⟨env, πA, by simp [env], hLTSS, hELT, hESS, hNoConf, hQESS,
      Or.inl hLTSS, Or.inl hLTSS, hQESS⟩

/-- **Fixture 2c (`fg_abort_observable`):** Step rejection returns observable
`(.none, .rejected)` (on a bundle with an invalid signature) distinct from `(.wire _, .accepted)`
(on an honest bundle), both observed directly through the `Send` oracle return value. -/
theorem fg_abort_observable :
    let o := fgToyOps 64 (0 : Fin 4)
    let prm := fgToyPrm 64 (Key := Fin 4) 2
    let S := fgModelScheme o prm id 1
    let probeA : FGAdversary (fgToyTypes 64 (Fin 4)) 2 1 :=
      { run := fun ltpks _ => do
          let (outB, stB) ← query (spec := ToyFGSpec 64 (Fin 4) 2 1)
            (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
          match outB with
          | .bundle B =>
              let badB : Bundle (fgToyTypes 64 (Fin 4)) :=
                { B with signedSig := (ltpks 1 + 1, (false, B.signed)) }
              let (outBad, stBad) ← query (spec := ToyFGSpec 64 (Fin 4) 2 1)
                (Sum.inr (.send 0 0 (.init ⟨1, badB⟩)))
              let (outOk, stOk) ← query (spec := ToyFGSpec 64 (Fin 4) 2 1)
                (Sum.inr (.send 0 1 (.init ⟨1, B⟩)))
              pure (decide (stB = .running ∧
                (match outBad with | .none => true | _ => false) = true ∧
                stBad = .rejected ∧
                (match outOk with | .wire _ => true | _ => false) = true ∧
                stOk = .accepted))
          | _ => pure false }
    Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly S probeA)}[
      x.1 = true] = 1 := by
  intro o prm S probeA
  rw [prEvent_eq_one_iff]
  intro ⟨b', btest, env⟩ hx
  unfold AKE.FG.ExpWithEnv at hx
  simp only [ProbCompRuntime.probComp, ProbCompLift.id,
    S, fgModelScheme, fgSim, fgRealHooks, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hx
  obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
  injection heq with hb' _; subst hb'
  obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support (0 : Fin 4) hsetup
  have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
  obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
  dsimp only [probeA] at hsim
  rw [simQ_query_bind, mem_support_bind_iff] at hsim
  obtain ⟨⟨⟨outB, stB⟩, env1⟩, hq1, hsim1⟩ := hsim
  rw [fgOracleImpl_inr] at hq1
  simp only [AKE.FG.opImpl, prm, fgOpenDraw, StateT.run_bind, StateT.run_monadLift, monadLift_self,
    StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1,
    Option.map_some, Option.isSome_none,
    show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
  injection hq1 with h1 henv1
  injection h1 with houtB hstB
  subst houtB hstB henv1
  rw [simQ_query_bind, mem_support_bind_iff] at hsim1
  obtain ⟨⟨⟨outBad, stBad⟩, env2⟩, hq2, hsim2⟩ := hsim1
  rw [fgOracleImpl_inr] at hq2
  have hNe : (lts 1).1 + 1 ≠ (lts 1).1 := by
    intro h
    have h1 : (1 : Fin 64) = 0 := by simpa using congrArg (fun x => x - (lts 1).1) h
    exact absurd h1 (by decide)
  have hBadAlice : ∀ (Bbad : Bundle (fgToyTypes 64 (Fin 4))) (a ss : Fin 64),
      Bbad.identity = (lts 1).1 → Bbad.signedSig.1 ≠ (lts 1).1 →
      fgAliceTry (fgToyOps 64 (0 : Fin 4)) (fgToyPrm 64 2) 0 1 (lts 0) (lts 1).1 Bbad
        (.ok (a, a)) (.ok ((false, ss), (Bbad.kyber, false, ss))) = .error () := by
    intro Bbad a ss hBid hBsig
    unfold fgAliceTry Protocols.Models.PQXDHGen.aliceStep
    have hvf : (fgToyOps 64 (0 : Fin 4)).verify (lts 1).1
        ((fgToyOps 64 (0 : Fin 4)).encodeEC Bbad.signed) Bbad.signedSig = false := by
      simp only [fgToyOps, decide_eq_false_iff_not]
      intro hEq
      exact hBsig (congrArg Prod.fst hEq)
    simp only [hBid, hvf]
    simp [fgToyOps, liftExcept, ExceptT.run]
    rfl
  simp only [AKE.FG.opImpl, o, prm, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq2
  simp only [mem_support_bind_iff] at hq2
  obtain ⟨a1, -, ss1, -, x1, hx1, hq2⟩ := hq2
  rw [hBadAlice _ a1 ss1 (by simp [fgBundleOf]) (by simp [hNe])] at hx1
  simp only [support_pure, Set.mem_singleton_iff] at hx1
  subst hx1
  simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq2
  injection hq2 with h2 henv2
  injection h2 with houtBad hstBad
  subst houtBad hstBad henv2
  rw [simQ_query_bind, mem_support_bind_iff] at hsim2
  obtain ⟨⟨⟨outOk, stOk⟩, env3⟩, hq3, hsim3⟩ := hsim2
  rw [fgOracleImpl_inr] at hq3
  simp only [AKE.FG.opImpl, o, prm, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
    show (((0 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl,
    show (((0 : Fin 2), 1) == ((0 : Fin 2), 0)) = false from rfl] at hq3
  simp only [mem_support_bind_iff] at hq3
  obtain ⟨a2, -, ss2, -, x2, hx2, hq3⟩ := hq3
  rw [fgToy_aliceTry_ok (0 : Fin 4) 0 1 (lts 0) (lts 1).1 _ a2 ss2
    (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1]) (by simp [fgBundleOf, hLts1])] at hx2
  simp only [support_pure, Set.mem_singleton_iff] at hx2
  subst hx2
  simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq3
  injection hq3 with h3 henv3
  injection h3 with houtOk hstOk
  subst houtOk hstOk henv3
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hsim3
  exact hsim3.1

/-! ## Section 3: Fixture 3 — Excluded attacks, forward secrecy, fallback, and key confusion -/

/-- **Fixture 3a (`fg_attack_reveal_test`):** Revealing the tested session `(0, 0)` violates
`fresh`, so even an adversary outputting `decide (kTest ≠ kRev)` gets advantage `0`. -/
theorem fg_attack_reveal_test :
    let o := fgToyOps 64 (false : Bool)
    let prm := fgToyPrm 64 (Key := Bool) 2
    let S := fgModelScheme o prm id 1
    let A : FGAdversary (fgToyTypes 64 Bool) 2 1 :=
      { run := fun _ _ => do
          let (outB, _) ← query (spec := ToyFGSpec 64 Bool 2 1)
            (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
          match outB with
          | .bundle B =>
              let _ ← query (spec := ToyFGSpec 64 Bool 2 1)
                (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
              let kR? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.revealSessKey 0 0))
              let kT? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.test 0 0))
              pure (match kR?, kT? with | some kR, some kT => decide (kT ≠ kR) | _, _ => false)
          | _ => pure false }
    (∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly S A),
      ¬ AKE.FG.fresh cleanPQXDH x.2.2) ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S A = 0 := by
  intro o prm S A
  have hSupp : ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
      .initiatorOnly S A), AKE.FG.sound x.2.2 ∧ ¬ AKE.FG.fresh cleanPQXDH x.2.2 := by
    intro ⟨b', btest, env⟩ hx
    unfold AKE.FG.ExpWithEnv at hx
    simp only [ProbCompRuntime.probComp, ProbCompLift.id,
      S, fgModelScheme, fgSim, fgRealHooks, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
    injection heq with _ hrest; injection hrest with _ henv; subst henv
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hsetup
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
    dsimp only [A] at hsim
    rw [simQ_query_bind, mem_support_bind_iff] at hsim
    obtain ⟨⟨⟨outB, _⟩, env1⟩, hq1, hsim1⟩ := hsim
    rw [fgOracleImpl_inr] at hq1
    simp only [AKE.FG.opImpl, fgOpenDraw, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1,
      Option.map_some, Option.isSome_none,
      show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
    injection hq1 with h1 henv1; injection h1 with houtB _; subst houtB henv1
    rw [simQ_query_bind, mem_support_bind_iff] at hsim1
    obtain ⟨⟨⟨_, _⟩, env2⟩, hq2, hsim2⟩ := hsim1
    rw [fgOracleImpl_inr] at hq2
    simp only [AKE.FG.opImpl, o, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq2
    simp only [mem_support_bind_iff] at hq2
    obtain ⟨ekA, -, ssA, -, xA, hxA, hq2⟩ := hq2
    rw [fgToy_aliceTry_ok false 0 1 (lts 0) (lts 1).1 _ ekA ssA
      (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1])
      (by simp [fgBundleOf, hLts1])] at hxA
    simp only [support_pure, Set.mem_singleton_iff] at hxA
    subst hxA
    simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq2
    injection hq2 with _ henv2; subst henv2
    rw [simQ_query_bind, mem_support_bind_iff] at hsim2
    obtain ⟨⟨_, env3⟩, hq3, hsim3⟩ := hsim2
    rw [fgOracleImpl_inr] at hq3
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_get, StateT.run_set, List.lookup,
      pure_bind, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, beq_self_eq_true, ↓reduceIte,
      AKE.FG.upsertSession] at hq3
    injection hq3 with _ henv3; subst henv3
    rw [simQ_query_bind, mem_support_bind_iff] at hsim3
    obtain ⟨⟨_, env4⟩, hq4, hsim4⟩ := hsim3
    rw [fgOracleImpl_inr] at hq4
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim4
    injection hsim4 with _ henv4; subst env
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at hq4
    simp only [mem_support_bind_iff] at hq4
    have hsnd_of : ∀ (e : FGEnv (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit),
        (∃ πB πA, e.sessions = [((1, 0), πB), ((0, 0), πA)] ∧ πB.sid = none) →
        AKE.FG.sound e := by
      rintro e ⟨πB, πA, hse, hBnone⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
        rw [hse] at hp₁ hp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [hBnone] at hs₁; cases hs₁
        · rw [hBnone] at hs₂; cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
        rw [hse] at hp₁ hp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [hBnone] at hs₁; cases hs₁
        · rw [hBnone] at hs₂; cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
        rw [hse] at hp₁ hp₂ hp₃
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
          first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    have hfin : env4.testSess = some (0, 0) ∧
        (∃ πA, env4.sessions.lookup (0, 0) = some πA ∧ πA.revealed = true) ∧
        AKE.FG.sound env4 := by
      obtain ⟨_, -, hq4⟩ := hq4
      injection hq4 with _ h4; subst h4
      exact ⟨rfl, ⟨_, rfl, rfl⟩, hsnd_of _ ⟨_, _, rfl, rfl⟩⟩
    obtain ⟨hts, ⟨πA, hlu, hrev⟩, hsnd⟩ := hfin
    refine ⟨hsnd, ?_⟩
    rintro ⟨id, π, hid, hπ, -, hnotrev, -, -⟩
    rw [hts, Option.some.injEq] at hid; subst hid
    rw [hlu, Option.some.injEq] at hπ; subst hπ
    simp [hrev] at hnotrev
  refine ⟨fun x hx => (hSupp x hx).2, advantage_zero_of_score_false o prm id cleanPQXDH A ?_⟩
  intro x hx
  obtain ⟨hs, hnf⟩ := hSupp x hx
  simp [AKE.FG.score, hs, hnf]

/-- **Fixture 3b (`fg_attack_reveal_partner`):** Revealing the `sid`-partnered responder session
`(1, 0)` violates `fresh`, forcing advantage `0`. -/
theorem fg_attack_reveal_partner :
    let o := fgToyOps 64 (false : Bool)
    let prm := fgToyPrm 64 (Key := Bool) 2
    let S := fgModelScheme o prm id 1
    let A : FGAdversary (fgToyTypes 64 Bool) 2 1 :=
      { run := fun _ _ => do
          let (outB, _) ← query (spec := ToyFGSpec 64 Bool 2 1)
            (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
          match outB with
          | .bundle B =>
              let (outW, _) ← query (spec := ToyFGSpec 64 Bool 2 1)
                (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
              match outW with
              | .wire w =>
                  let _ ← query (spec := ToyFGSpec 64 Bool 2 1)
                    (Sum.inr (.send 1 0 (.deliver ⟨0, w⟩)))
                  let kR? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.revealSessKey 1 0))
                  let kT? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.test 0 0))
                  pure (match kR?, kT? with | some kR, some kT => decide (kT ≠ kR) | _, _ => false)
              | _ => pure false
          | _ => pure false }
    (∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly S A),
      ¬ AKE.FG.fresh cleanPQXDH x.2.2) ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S A = 0 := by
  intro o prm S A
  have hSupp : ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
      .initiatorOnly S A), AKE.FG.sound x.2.2 ∧ ¬ AKE.FG.fresh cleanPQXDH x.2.2 := by
    intro ⟨b', btest, env⟩ hx
    unfold AKE.FG.ExpWithEnv at hx
    simp only [ProbCompRuntime.probComp, ProbCompLift.id,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
    injection heq with _ hrest; injection hrest with _ henv; subst henv
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false
      (show (lts, sss) ∈ support (fgModelScheme (fgToyOps 64 false) (fgToyPrm 64 2) id 1).setup
        from hsetup)
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig1, hPq1, hPqSig1⟩ := hSssEq 1 0
    dsimp only [A] at hsim
    rw [simQ_query_bind, mem_support_bind_iff] at hsim
    obtain ⟨⟨⟨outB, _⟩, env1⟩, hq1, hsim1⟩ := hsim
    rw [fgOracleImpl_inr] at hq1
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc] at hq1
    rw [show S.runCreate lts sss 1 0 0 .reduced = _ from
      fgModelScheme_runCreate_reduced false (fgToyPrm 64 2) lts sss 1 0 0
        ((lts 1).2, (false, (sss 1 0).spk.1)) ((lts 1).2, (true, (sss 1 0).pqspk.1))
        hSpkSig1 hPqSig1, pure_bind] at hq1
    simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
    change (_, env1) ∈ support (pure _ : ProbComp _) at hq1
    simp only [support_pure, Set.mem_singleton_iff] at hq1
    injection hq1 with h1 henv1; injection h1 with houtB _; subst houtB henv1
    rw [simQ_query_bind, mem_support_bind_iff] at hsim1
    obtain ⟨⟨⟨outW, _⟩, env2⟩, hq2, hsim2⟩ := hsim1
    rw [fgOracleImpl_inr] at hq2
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq2
    rw [show S.runInit lts sss 0 ⟨1, _⟩ = _ from
      fgModelScheme_runInit_ok false lts sss 0 1 _ (by simp [fgBundleOf])
        (by simp [fgBundleOf, hLts1]) (by simp [fgBundleOf, hLts1])] at hq2
    simp only [bind_assoc, pure_bind, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte, mem_support_bind_iff] at hq2
    obtain ⟨ekA, -, ssA, -, hq2⟩ := hq2
    injection hq2 with h2 henv2; injection h2 with houtW _; subst houtW henv2
    rw [simQ_query_bind, mem_support_bind_iff] at hsim2
    obtain ⟨⟨_, env3⟩, hq3, hsim3⟩ := hsim2
    rw [fgOracleImpl_inr] at hq3
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, beq_self_eq_true, and_self, ↓reduceIte,
      pure_bind, bind_assoc] at hq3
    rw [show S.runDeliver lts sss _ _ = _ from
      fgModelScheme_runDeliver_ok false lts sss _ 0 0 .reduced _ (0 : Fin 2) _
        ((sss 1 0).pqspk.1, false, ssA) rfl rfl (by simp [fgWireOf])
        (by simp [fgWireOf, fgBundleOf, fgToyPrm]) (by simp [fgWireOf, fgBundleOf, fgToyPrm])
        hPq1 trivial, pure_bind] at hq3
    simp only [AKE.FG.sanitizeDeliveredSession, AKE.FG.upsertSession, ↓reduceIte] at hq3
    change (_, env3) ∈ support (pure _ : ProbComp _) at hq3
    simp only [support_pure, Set.mem_singleton_iff] at hq3
    injection hq3 with _ henv3; subst henv3
    rw [simQ_query_bind, mem_support_bind_iff] at hsim3
    obtain ⟨⟨_, env4⟩, hq4, hsim4⟩ := hsim3
    rw [fgOracleImpl_inr] at hq4
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_get, StateT.run_set, List.lookup,
      pure_bind, beq_self_eq_true, ↓reduceIte, AKE.FG.upsertSession] at hq4
    injection hq4 with _ henv4; subst henv4
    rw [simQ_query_bind, mem_support_bind_iff] at hsim4
    obtain ⟨⟨_, env5⟩, hq5, hsim5⟩ := hsim4
    rw [fgOracleImpl_inr] at hq5
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim5
    injection hsim5 with _ henv5; subst env
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at hq5
    simp only [mem_support_bind_iff] at hq5
    have hfin : ∃ πB πA, env5.sessions = [((1, 0), πB), ((0, 0), πA)] ∧
        env5.testSess = some (0, 0) ∧ πB.revealed = true ∧ πA.sid = πB.sid ∧
        (∃ s, πA.sid = some s) ∧
        πA.key = πB.key ∧ πA.type = πB.type ∧ πA.cid = πB.cid ∧
        πA.role = .initiator ∧ πB.role = .responder := by
      obtain ⟨_, -, hq5⟩ := hq5
      injection hq5 with _ h5; subst h5
      exact ⟨_, _, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨πB, πA, hse, hts, hBrev, hSid, ⟨s0, hAsid⟩, hKey, hTp, hCid, hAr, hBr⟩ := hfin
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hne _ _ _
      rw [hse] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hKey.symm, hTp.symm, hCid.symm⟩
      · exact ⟨hKey, hTp, hCid⟩
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ hne _ _ _ hr₁
      rw [hse] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [hBr] at hr₁; cases hr₁
      · exact hBr
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
      rw [hse] at hp₁ hp₂ hp₃
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    · rintro ⟨id, π, hid, hπ, -, -, hpart, -⟩
      rw [hts, Option.some.injEq] at hid; subst hid
      have hluA : env5.sessions.lookup (0, 0) = some πA := by rw [hse]; rfl
      rw [hluA, Option.some.injEq] at hπ; subst hπ
      have hBfalse := hpart ((1, 0), πB) (by simp [hse]) (show ((1 : Fin 2), 0) ≠ (0, 0) by decide)
        ⟨s0, hAsid, hSid.symm.trans hAsid⟩
      simp [hBrev] at hBfalse
  refine ⟨fun x hx => (hSupp x hx).2, advantage_zero_of_score_false o prm id cleanPQXDH A ?_⟩
  intro x hx
  obtain ⟨hs, hnf⟩ := hSupp x hx
  simp [AKE.FG.score, hs, hnf]

/-- **Fixture 3c (`fg_attack_corrupt_all_reduced`):** Corrupting `LT 0`, `LT 1`, `SS 1 0 .dh`,
and `SS 1 0 .kem` before Alice sends makes `cleanPQXDH` false in `.reduced` mode, so `fresh`
fails and advantage is `0`. -/
theorem fg_attack_corrupt_all_reduced :
    let o := fgToyOps 64 (false : Bool)
    let prm := fgToyPrm 64 (Key := Bool) 2
    let S := fgModelScheme o prm id 1
    let A : FGAdversary (fgToyTypes 64 Bool) 2 1 :=
      { run := fun _ _ => do
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptLT 0))
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptLT 1))
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptSS 1 0 .dh))
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptSS 1 0 .kem))
          let (outB, _) ← query (spec := ToyFGSpec 64 Bool 2 1)
            (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
          match outB with
          | .bundle B =>
              let _ ← query (spec := ToyFGSpec 64 Bool 2 1)
                (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
              let kT? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.test 0 0))
              pure (match kT? with | some kT => decide (kT ≠ (false, false, false)) | none => false)
          | _ => pure false }
    (∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly S A),
      ¬ AKE.FG.fresh cleanPQXDH x.2.2) ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S A = 0 := by
  intro o prm S A
  have hSupp : ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
      .initiatorOnly S A), AKE.FG.sound x.2.2 ∧ ¬ AKE.FG.fresh cleanPQXDH x.2.2 := by
    intro ⟨b', btest, env⟩ hx
    unfold AKE.FG.ExpWithEnv at hx
    simp only [ProbCompRuntime.probComp, ProbCompLift.id,
      S, fgModelScheme, fgSim, fgRealHooks, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
    injection heq with _ hrest; injection hrest with _ henv; subst henv
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hsetup
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
    dsimp only [A] at hsim
    rw [simQ_corruptLT_bind, simQ_corruptLT_bind, simQ_corruptSS_bind, simQ_corruptSS_bind,
      simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim
    obtain ⟨⟨⟨outB, _⟩, env5⟩, hq5, hsim5⟩ := hsim
    simp only [AKE.FG.opImpl, fgOpenDraw, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1,
      Option.map_some, Option.isSome_none,
      show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq5
    injection hq5 with h5 henv5; injection h5 with houtB _; subst houtB henv5
    rw [simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim5
    obtain ⟨⟨_, env6⟩, hq6, hsim6⟩ := hsim5
    rw [simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim6
    obtain ⟨⟨_, env7⟩, hq7, hsim7⟩ := hsim6
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim7
    injection hsim7 with _ henv7; subst env
    simp only [AKE.FG.opImpl, o, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq6
    simp only [mem_support_bind_iff] at hq6
    obtain ⟨ekA, -, ssA, -, xA, hxA, hq6⟩ := hq6
    rw [fgToy_aliceTry_ok false 0 1 (lts 0) (lts 1).1 _ ekA ssA
      (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1])
      (by simp [fgBundleOf, hLts1])] at hxA
    simp only [support_pure, Set.mem_singleton_iff] at hxA
    subst hxA
    simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq6
    injection hq6 with _ henv6; subst henv6
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at hq7
    simp only [mem_support_bind_iff] at hq7
    have hfin : ∃ πB πA, env7.sessions = [((1, 0), πB), ((0, 0), πA)] ∧
        env7.testSess = some (0, 0) ∧ πB.sid = none ∧
        πA.type = .reduced ∧ πA.role = .initiator ∧ πA.oid = 0 ∧ πA.pid = some 1 ∧
        πA.pcorr = true ∧ env7.corrLT 0 = true ∧ env7.corrLT 1 = true := by
      obtain ⟨_, -, hq7⟩ := hq7
      injection hq7 with _ h7; subst h7
      exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp⟩
    obtain ⟨πB, πA, hse, hts, hBnone, hAtp, hAr, hAoid, hApid, hApc, hC0, hC1⟩ := hfin
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
      rw [hse] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [hBnone] at hs₁; cases hs₁
      · rw [hBnone] at hs₂; cases hs₂
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
      rw [hse] at hp₁ hp₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [hBnone] at hs₁; cases hs₁
      · rw [hBnone] at hs₂; cases hs₂
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
      rw [hse] at hp₁ hp₂ hp₃
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    · rintro ⟨id, π, hid, hπ, -, -, -, hcl⟩
      rw [hts, Option.some.injEq] at hid; subst hid
      have hluA : env7.sessions.lookup (0, 0) = some πA := by rw [hse]; rfl
      rw [hluA, Option.some.injEq] at hπ; subst hπ
      simp only [cleanPQXDH, hAtp, cleanReduced, cleanLTSS, cleanELT, cleanESS, hAr, hAoid, hApid,
        hApc, hC0, hC1, Option.some.injEq, exists_eq_left'] at hcl
      rcases hcl with
        (⟨-, hc, -, -⟩ | ⟨hr, -⟩) | (⟨-, hc⟩ | ⟨hr, -⟩) | (⟨-, -, -, hpc, -⟩ | ⟨hr, -⟩)
      · cases hc
      · cases hr
      · cases hc
      · cases hr
      · cases hpc
      · cases hr
  refine ⟨fun x hx => (hSupp x hx).2, advantage_zero_of_score_false o prm id cleanPQXDH A ?_⟩
  intro x hx
  obtain ⟨hs, hnf⟩ := hSupp x hx
  simp [AKE.FG.score, hs, hnf]

/-- **Fixture 3d (`fg_forward_secrecy_post_accept`):** In both `.full` and `.reduced` modes,
corrupting Bob's long-term identity key (`CorruptLT 1`) AFTER Alice `(0, 0)` accepts preserves
`π.pcorr = false` and `cleanPQXDH`. -/
theorem fg_forward_secrecy_post_accept :
    ∀ htype : AKE.FG.HandshakeType,
      let o := fgToyOps 64 (0 : Fin 4)
      let prm := fgToyPrm 64 (Key := Fin 4) 2
      let S := fgModelScheme o prm id 1
      let A : FGAdversary (fgToyTypes 64 (Fin 4)) 2 1 :=
        { run := fun _ _ => do
            let (outB, _) ← query (spec := ToyFGSpec 64 (Fin 4) 2 1)
              (Sum.inr (.send 1 0 (.create 0 0 htype)))
            match outB with
            | .bundle B =>
                let _ ← query (spec := ToyFGSpec 64 (Fin 4) 2 1)
                  (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
                let _ ← query (spec := ToyFGSpec 64 (Fin 4) 2 1) (Sum.inr (.corruptLT 1))
                let _ ← query (spec := ToyFGSpec 64 (Fin 4) 2 1) (Sum.inr (.test 0 0))
                pure false
            | _ => pure false }
      Pr{let x ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly S A)}[
        x.2.2.corrLT 1 = true ∧
        ∃ πA, x.2.2.sessions.lookup (0, 0) = some πA ∧
          πA.pcorr = false ∧ cleanLTSS x.2.2 πA ∧ cleanPQXDH x.2.2 (0, 0) πA ∧
          AKE.FG.fresh cleanPQXDH x.2.2] = 1 := by
  intro htype o prm S A
  rw [prEvent_eq_one_iff]
  intro ⟨b', btest, env⟩ hx
  unfold AKE.FG.ExpWithEnv at hx
  simp only [ProbCompRuntime.probComp, ProbCompLift.id,
    S, fgModelScheme, fgSim, fgRealHooks, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hx
  obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
  injection heq with _ hrest; injection hrest with _ henv; subst henv
  obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support (0 : Fin 4) hsetup
  have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
  obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
  dsimp only [A] at hsim
  rw [simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim
  obtain ⟨⟨⟨outB, _⟩, env1⟩, hq1, hsim1⟩ := hsim
  have h1 : ∃ sB B, outB = .bundle B ∧
      B = fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1)) sB ∧
      sB.pqSig = ((lts 1).2, (true, sB.pq.1)) ∧
      env1.corrLT = (fun _ => false) ∧ env1.corrSS = (fun _ _ _ => false) ∧
      env1.testSess = none ∧
      (∃ πB, env1.sessions = [((1, 0), πB)] ∧ πB.sid = none) := by
    cases htype with
    | full =>
      simp only [AKE.FG.opImpl, o, fgOpenDraw, fgToyOps, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left,
        bind_assoc, mem_support_bind_iff, hSpkSig1, Option.map_some, Option.isSome_some,
        show (AKE.FG.HandshakeType.full == .full) = true from rfl, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
      obtain ⟨opk, -, pq, -, hq1⟩ := hq1
      injection hq1 with h1 henv1; injection h1 with houtB _; subst henv1
      exact ⟨⟨some (opk, opk), (pq, pq), ((lts 1).2, (true, pq))⟩, _, houtB, rfl, rfl, rfl,
        rfl, rfl, ⟨_, rfl, rfl⟩⟩
    | reduced =>
      simp only [AKE.FG.opImpl, fgOpenDraw, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1,
        Option.map_some, Option.isSome_none,
        show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at hq1
      injection hq1 with h1 henv1; injection h1 with houtB _; subst henv1
      exact ⟨⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩, _, houtB,
        rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩⟩
  obtain ⟨sB, B, rfl, hBdef, hPqSig, h1clt, h1css, h1ts, ⟨πB, h1ses, hBnone⟩⟩ := h1
  rw [simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim1
  obtain ⟨⟨_, env2⟩, hq2, hsim2⟩ := hsim1
  rw [simQ_corruptLT_bind, simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim2
  obtain ⟨⟨_, env4⟩, hq4, hsim4⟩ := hsim2
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim4
  injection hsim4 with _ henv4; subst env
  simp only [AKE.FG.opImpl, o, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc, h1ses,
    h1clt, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at hq2
  simp only [mem_support_bind_iff] at hq2
  obtain ⟨ekA, -, ssA, -, xA, hxA, hq2⟩ := hq2
  rw [fgToy_aliceTry_ok (0 : Fin 4) 0 1 (lts 0) (lts 1).1 B ekA ssA
    (by simp [hBdef, fgBundleOf]) (by simp [hBdef, fgBundleOf, hLts1])
    (by simp [hBdef, fgBundleOf, hLts1, hPqSig])] at hxA
  simp only [support_pure, Set.mem_singleton_iff] at hxA
  subst hxA
  simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq2
  injection hq2 with _ henv2; subst henv2
  simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
    StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc, h1ts,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at hq4
  simp only [mem_support_bind_iff] at hq4
  have hfin : env4.corrLT 1 = true ∧ env4.corrLT 0 = false ∧ env4.corrSS = (fun _ _ _ => false) ∧
      env4.testSess = some (0, 0) ∧
      ∃ πA, env4.sessions = [((1, 0), πB), ((0, 0), πA)] ∧
        πA.oid = 0 ∧ πA.role = .initiator ∧ πA.stexec = .accepted ∧
        πA.pcorr = false ∧ πA.revealed = false ∧
        πA.sspks.map Prod.fst = some B.signed := by
    obtain ⟨_, -, hq4⟩ := hq4
    injection hq4 with _ h4; subst h4
    exact ⟨by simp, by simp, h1css, rfl, _, rfl, rfl, rfl, rfl, by simp [h1clt], rfl, rfl⟩
  obtain ⟨hc1, hc0, hcss, hts, πA, hse, hAoid, hAr, hAst, hApc, hArev, hAspk⟩ := hfin
  have hNoDH : ¬ corrSSDH env4 B.signed := by
    rintro ⟨u, s, -, hc⟩; simp [hcss] at hc
  have hLTSS : cleanLTSS env4 πA :=
    Or.inl ⟨hAr, by rw [hAoid]; exact hc0, ⟨B.signed, hAspk, hNoDH⟩, hApc⟩
  have hCl : cleanPQXDH env4 (0, 0) πA := by
    unfold cleanPQXDH
    cases πA.type
    · exact Or.inl (Or.inl hLTSS)
    · exact Or.inl hLTSS
  refine ⟨hc1, πA, by rw [hse]; rfl, hApc, hLTSS, hCl, ?_⟩
  refine ⟨(0, 0), πA, hts, by rw [hse]; rfl, hAst, hArev, ?_, hCl⟩
  intro p hp hne hsid
  rw [hse] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [hBnone] at hsid; simp at hsid
  · exact absurd rfl hne

/-- **Fixture 3e (`fg_kem_corrupt_dh_fallback`):** Corrupting Bob's semi-static KEM key
`(1, 0, .kem)` in `.reduced` mode breaks `cleanPQXDHQ` while preserving `cleanPQXDH` through
the classical Diffie–Hellman cases (`cleanLTSS` and `cleanELT`). -/
theorem fg_kem_corrupt_dh_fallback :
    ∃ (env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit)
      (π : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit),
      env.sessions.lookup (0, 0) = some π ∧
      env.corrSS 1 0 .kem = true ∧
      ¬ cleanPQXDHQ env (0, 0) π ∧
      cleanLTSS env π ∧ cleanELT env (0, 0) π ∧ cleanPQXDH env (0, 0) π := by
  let cid0 : Cid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 := ⟨1, 1, 2, some 3, none⟩
  let sid0 : Sid (fgToyTypes 64 (Fin 4)) (Fin 64) 2 :=
    ⟨0, 1, 0, 1, 2, some 3, none, 7, (3, false, 8)⟩
  let πA : FGSession (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
    ⟨0, some 1, .initiator, .accepted, .reduced, some sid0, some cid0,
      some (2, some 3), none, some (0, 0, 0), false, false, .empty⟩
  let env : FGEnv (fgToyTypes 64 (Fin 4)) (Fin 64) 2 1 Unit :=
    ⟨fun u => if u = 0 then 0 else 1,
     fun u _ => if u = 0 then ⟨10, .ok (0, (false, 10)), 11, .ok (0, (true, 11))⟩
       else ⟨2, .ok (1, (false, 2)), 3, .ok (1, (true, 3))⟩,
     fun _ => false,
     fun u s slot => decide (u = 1 ∧ s = 0 ∧ slot = .kem),
     [((0, 0), πA)], some (0, 0)⟩
  have hNoDH : ¬ corrSSDH env 2 := by rintro ⟨u, s, -, hc⟩; simp [env] at hc
  have hNotQ : ¬ cleanPQXDHQ env (0, 0) πA := by
    simp only [cleanPQXDHQ, cleanQ_ESS, πA]
    rintro (⟨-, v, s, hv, hpk, hnc⟩ | ⟨hr, -⟩)
    · injection hv with hv; subst hv
      fin_cases s
      exact hnc ⟨1, 0, rfl, rfl⟩
    · cases hr
  have hLTSS : cleanLTSS env πA := Or.inl ⟨rfl, rfl, ⟨2, rfl, hNoDH⟩, rfl⟩
  have hELT : cleanELT env (0, 0) πA := Or.inl ⟨rfl, 1, rfl, rfl⟩
  exact ⟨env, πA, by simp [env], rfl, hNotQ, hLTSS, hELT, Or.inl hLTSS⟩

/-- Weakened classical clean predicate omitting BOTH dashed-box KEM key-confusion guards
(`noKemKeyConfusionFull` from `cleansigE` and `noKemKeyConfusionReduced` from `cleanESS`). -/
def cleanPQXDHNoDash {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ} :
    AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η) (FGSession t DHNorm n_p n_ss η) :=
  fun env id π =>
    let cleansigNoDash := π.role = .initiator ∧ π.pcorr = false
    let cleanESSNoDash :=
      (π.role = .initiator ∧
        (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk) ∧
        (∀ pk, π.sspks.bind Prod.snd = some pk → ¬ corrSSKEM env pk) ∧
        π.pcorr = false) ∨
      (π.role = .responder ∧ cleanpeerE env id π ∧
        (∃ spk, π.sspks.map Prod.fst = some spk ∧ ¬ corrSSDH env spk) ∧
        (∀ pk, π.sspks.bind Prod.snd = some pk → ¬ corrSSKEM env pk))
    match π.type with
    | .full => cleanLTSS env π ∨ cleanELT env id π ∨ cleanESSNoDash ∨
        cleanpeerE env id π ∨ cleansigNoDash
    | .reduced => cleanLTSS env π ∨ cleanELT env id π ∨ cleanESSNoDash

/-- **Fixture 3f (`fg_attack_kem_key_confusion`):** Demonstrates necessity of BOTH dashed-box
KEM key-confusion guards (`noKemKeyConfusionFull` with exact winning probability
`1 - 1 / (2 * M_K)` and advantage `1 / 2 - 1 / (2 * M_K)`, and `noKemKeyConfusionReduced`). -/
theorem fg_attack_kem_key_confusion :
    let o := fgToyOps 64 (false : Bool)
    let prm := fgToyPrm 64 (Key := Bool) 2
    let S := fgModelScheme o prm id 1
    let fullConfA : FGAdversary (fgToyTypes 64 Bool) 2 1 :=
      { run := fun _ _ => do
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptLT 0))
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptSS 1 0 .dh))
          let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptSS 1 0 .kem))
          let (outB, _) ← query (spec := ToyFGSpec 64 Bool 2 1)
            (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
          match outB with
          | .bundle B =>
              let forgedFull : Bundle (fgToyTypes 64 Bool) :=
                { B with one := some 0, oneId := some 0 }
              let _ ← query (spec := ToyFGSpec 64 Bool 2 1)
                (Sum.inr (.send 0 0 (.init ⟨1, forgedFull⟩)))
              let _ ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.corruptLT 1))
              let kT? ← query (spec := ToyFGSpec 64 Bool 2 1) (Sum.inr (.test 0 0))
              pure (match kT? with
                | some kT => decide (kT ≠ (false, false, false))
                | none => false)
          | _ => pure false }
    (AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S fullConfA = 0) ∧
    (Pr{let b ← (AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        cleanPQXDHNoDash S fullConfA)}[b = true] =
      1 - 1 / (2 * (Fintype.card (TripleKey (fgToyTypes 64 Bool)) : ℝ≥0∞))) ∧
    (AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHNoDash S fullConfA =
      1 / 2 - 1 / (2 * (Fintype.card (TripleKey (fgToyTypes 64 Bool)) : ℝ))) ∧
    (∃ (env : FGEnv (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit)
       (π : FGSession (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit),
      env.sessions.lookup (0, 0) = some π ∧
      π.type = .reduced ∧ π.pcorr = false ∧
      ¬ noKemKeyConfusionReduced env π ∧
      ¬ cleanESS env (0, 0) π ∧
      ¬ cleanPQXDH env (0, 0) π ∧
      cleanPQXDHNoDash env (0, 0) π) := by
  intro o prm S fullConfA
  have hSupp : ∀ x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
      .initiatorOnly S fullConfA),
      AKE.FG.sound x.2.2 ∧ ¬ AKE.FG.fresh cleanPQXDH x.2.2 ∧
      AKE.FG.fresh cleanPQXDHNoDash x.2.2 := by
    intro ⟨b', btest, env⟩ hx
    unfold AKE.FG.ExpWithEnv at hx
    simp only [ProbCompRuntime.probComp, ProbCompLift.id,
      S, fgModelScheme, fgSim, fgRealHooks, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨⟨lts, sss⟩, hsetup, btest', -, ⟨res, env'⟩, hsim, heq⟩ := hx
    injection heq with _ hrest; injection hrest with _ henv; subst henv
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hsetup
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
    dsimp only [fullConfA] at hsim
    rw [simQ_corruptLT_bind, simQ_corruptSS_bind, simQ_corruptSS_bind,
      simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim
    obtain ⟨⟨⟨outB, _⟩, e4⟩, h4, hsim4⟩ := hsim
    simp only [AKE.FG.opImpl, fgOpenDraw, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_map_left, hSpkSig1, hPqSig1,
      Option.map_some, Option.isSome_none,
      show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession] at h4
    injection h4 with h4' he4; injection h4' with houtB _; subst houtB he4
    rw [simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim4
    obtain ⟨⟨_, e5⟩, h5, hsim5⟩ := hsim4
    rw [simQ_corruptLT_bind, simQ_query_bind, fgOracleImpl_inr, mem_support_bind_iff] at hsim5
    obtain ⟨⟨_, e7⟩, h7, hsim7⟩ := hsim5
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim7
    injection hsim7 with _ he7; subst env
    simp only [AKE.FG.opImpl, o, fgToyOps_aliceDraw, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl] at h5
    simp only [mem_support_bind_iff] at h5
    obtain ⟨ekA, -, ssA, -, xA, hxA, h5⟩ := h5
    rw [fgToy_aliceTry_ok false 0 1 (lts 0) (lts 1).1 _ ekA ssA
      (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1])
      (by simp [fgBundleOf, hLts1])] at hxA
    simp only [support_pure, Set.mem_singleton_iff] at hxA
    subst hxA
    simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at h5
    injection h5 with _ he5; subst he5
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self, liftM,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none] at h7
    simp only [mem_support_bind_iff] at h7
    have hfin : ∃ πB πA, e7.sessions = [((1, 0), πB), ((0, 0), πA)] ∧
        e7.testSess = some (0, 0) ∧ πB.sid = none ∧ πB.cid ≠ πA.cid ∧
        πA.oid = 0 ∧ πA.pid = some 1 ∧ πA.role = .initiator ∧ πA.stexec = .accepted ∧
        πA.type = .full ∧ πA.revealed = false ∧ πA.pcorr = false ∧
        πA.sspks = some ((sss 1 0).spk.1, none) ∧ πA.epkB = some (0, (sss 1 0).pqspk.1) ∧
        e7.corrLT 0 = true ∧ e7.corrLT 1 = true ∧
        e7.corrSS 1 0 .dh = true ∧ e7.corrSS 1 0 .kem = true ∧
        (e7.sspk 1 0).spkPub = (sss 1 0).spk.1 ∧
        (e7.sspk 1 0).pqspkPub = (sss 1 0).pqspk.1 := by
      obtain ⟨_, -, h7⟩ := h7
      injection h7 with _ h7'; subst h7'
      exact ⟨_, _, rfl, rfl, rfl, by simp [fgBundleOf], rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        rfl, rfl, by simp, by simp, by simp, by simp, rfl, rfl⟩
    obtain ⟨πB, πA, hse, hts, hBnone, hCidNe, hAoid, hApid, hAr, hAst, hAtp, hArev, hApc,
      hAsspk, hAepk, hC0, hC1, hCdh, hCkem, hSpk1, hPq1⟩ := hfin
    have hSound : AKE.FG.sound e7 := by
      refine ⟨?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
        rw [hse] at hp₁ hp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [hBnone] at hs₁; cases hs₁
        · rw [hBnone] at hs₂; cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
        rw [hse] at hp₁ hp₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [hBnone] at hs₁; cases hs₁
        · rw [hBnone] at hs₂; cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
        rw [hse] at hp₁ hp₂ hp₃
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
          first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    have hNotFresh : ¬ AKE.FG.fresh cleanPQXDH e7 := by
      rintro ⟨id, π, hid, hπ, -, -, -, hcl⟩
      rw [hts, Option.some.injEq] at hid; subst hid
      have hluA : e7.sessions.lookup (0, 0) = some πA := by rw [hse]; rfl
      rw [hluA, Option.some.injEq] at hπ; subst hπ
      simp only [cleanPQXDH, hAtp, cleanFull, cleanReduced, cleanLTSS, cleanELT, cleanESS, cleanEE,
        cleanpeerE, cleansigE, noKemKeyConfusionFull, hAr, hAoid, hApid, hAsspk, hAepk, hC0, hC1,
        Option.some.injEq, exists_eq_left'] at hcl
      rcases hcl with
        ((⟨-, hc, -, -⟩ | ⟨hr, -⟩) | (⟨-, hc⟩ | ⟨hr, -⟩) | (⟨-, ⟨spk, hspk, hnc⟩, -⟩ | ⟨hr, -⟩)) |
        ((⟨-, p, hp, hne, -, hcid, -⟩ | ⟨hr, -⟩) | ⟨-, -, hnh⟩)
      · cases hc
      · cases hr
      · cases hc
      · cases hr
      · simp only [Option.map_some, Option.some.injEq] at hspk
        subst hspk
        exact hnc ⟨1, 0, hSpk1, hCdh⟩
      · cases hr
      · rw [hse] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hCidNe hcid
        · exact hne rfl
      · cases hr
      · exact hnh ⟨1, 0, hPq1⟩
    have hFreshNoDash : AKE.FG.fresh cleanPQXDHNoDash e7 := by
      refine ⟨(0, 0), πA, hts, by rw [hse]; rfl, hAst, hArev, ?_, ?_⟩
      · intro p hp hne hsid
        rw [hse] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rw [hBnone] at hsid; simp at hsid
        · exact absurd rfl hne
      · simp only [cleanPQXDHNoDash, hAtp]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hAr, hApc⟩)))
    exact ⟨hSound, hNotFresh, hFreshNoDash⟩
  have hWinNoDash :
      Pr{let b ← (AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
          cleanPQXDHNoDash S fullConfA)}[b = true] =
        1 - 1 / (2 * (Fintype.card (TripleKey (fgToyTypes 64 Bool)) : ℝ≥0∞)) := by
    have hCard8 : Fintype.card (TripleKey (fgToyTypes 64 Bool)) = 8 := by
      change Fintype.card (Bool × Bool × Bool) = 8; decide
    have hPr : Pr{let b ← (AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        cleanPQXDHNoDash S fullConfA)}[b = true] = 15 / 16 := by
      unfold AKE.FG.Exp
      rw [prEvent_bind_eq_tsum]
      have hEq1 : ∑' x, Pr{let a ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
            .initiatorOnly S fullConfA)}[a = x] *
            Pr{let b ← (match x with
              | (b', btest, env) =>
                  (pure (AKE.FG.score cleanPQXDHNoDash b' btest env) : ProbComp Bool))}[
              b = true] =
          ∑' x, Pr{let a ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
            .initiatorOnly S fullConfA)}[a = x] *
            Pr{let b ← (pure (decide (x.1 = x.2.1)) : ProbComp Bool)}[b = true] := by
        refine tsum_congr fun x => ?_
        by_cases hx : x ∈ support (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
            .initiatorOnly S fullConfA)
        · rcases x with ⟨b', btest, env⟩
          obtain ⟨hs, -, hf⟩ := hSupp (b', btest, env) hx
          simp [AKE.FG.score, hs, hf]
        · have h0 : Pr{let a ← (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift
              .initiatorOnly S fullConfA)}[a = x] = 0 := by
            rw [prEvent_eq_zero_iff]; intro a ha hax; exact hx (hax ▸ ha)
          rw [h0, zero_mul, zero_mul]
      rw [hEq1, ← prEvent_bind_eq_tsum]
      have hmap : (do
          let x ← AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
            S fullConfA
          pure (decide (x.1 = x.2.1))) =
        (fun x => decide (x.1 = x.2.1)) <$>
          (AKE.FG.ExpWithEnv ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
            S fullConfA) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hmap, prEvent_map]
      unfold AKE.FG.ExpWithEnv
      dsimp only [ProbCompRuntime.probComp]
      rw [prEvent_bind_eq_tsum]
      have hsetup : ∀ p ∈ support (S.setup),
          Pr{let x ← (do
            let btest ← ($ᵗ Bool : ProbComp Bool)
            let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
              S p.1 p.2 btest)
              (fullConfA.run (fun u => S.extractLTPK (p.1 u))
                (fun u s => S.extractSSPub (p.2 u s)))).run
                ⟨fun u => S.extractLTPK (p.1 u), fun u s => S.extractSSPub (p.2 u s),
                 fun _ => false, fun _ _ _ => false, [], none⟩
            pure (b', btest, env))}[decide (x.1 = x.2.1) = true] = 15 / 16 := by
        intro ⟨lts, sss⟩ hsetup
        obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hsetup
        have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
        obtain ⟨-, hSpkSig1, -, hPqSig1⟩ := hSssEq 1 0
        have hRunStep : ∀ btest : Bool,
            Pr{let x ← (do
              let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                S lts sss btest)
                (fullConfA.run (fun u => S.extractLTPK (lts u))
                  (fun u s => S.extractSSPub (sss u s)))).run
                  ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                   fun _ => false, fun _ _ _ => false, [], none⟩
              pure (b', btest, env))}[decide (x.1 = x.2.1) = true] =
            Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) :
                ProbComp (TripleKey (fgToyTypes 64 Bool)))}[
                  decide ((if btest then decide (kT ≠ (false, false, false)) else false) = btest) =
                    true] := by
          intro btest
          have hComp : (do
              let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                S lts sss btest)
                (fullConfA.run (fun u => S.extractLTPK (lts u))
                  (fun u s => S.extractSSPub (sss u s)))).run
                  ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                   fun _ => false, fun _ _ _ => false, [], none⟩
              pure (decide (b' = btest))) =
            (do
              let _ ← ($ᵗ Fin 64 : ProbComp (Fin 64))
              let _ ← ($ᵗ Fin 64 : ProbComp (Fin 64))
              let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) :
                ProbComp (TripleKey (fgToyTypes 64 Bool)))
              pure (decide ((if btest then decide (kT ≠ (false, false, false)) else false) =
                btest))) := by
            dsimp only [fullConfA]
            rw [simQ_corruptLT_bind, simQ_corruptSS_bind, simQ_corruptSS_bind,
              simQ_query_bind, fgOracleImpl_inr]
            simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc]
            rw [show S.runCreate lts sss 1 0 0 .reduced = _ from
              fgModelScheme_runCreate_reduced false prm lts sss 1 0 0 _ _ hSpkSig1 hPqSig1,
              pure_bind]
            simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession]
            erw [pure_bind]
            rw [simQ_query_bind, fgOracleImpl_inr]
            simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
              show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl]
            rw [show S.runInit lts sss 0 ⟨1, _⟩ = _ from
              fgModelScheme_runInit_ok false lts sss 0 1 _
                (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1])
                (by simp [fgBundleOf, hLts1])]
            simp only [bind_assoc, pure_bind]
            refine congrArg (fun k => ($ᵗ Fin 64 : ProbComp (Fin 64)) >>= k) (funext fun ekA => ?_)
            refine congrArg (fun k => ($ᵗ Fin 64 : ProbComp (Fin 64)) >>= k) (funext fun ssA => ?_)
            simp only [AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
              show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte]
            erw [pure_bind]
            rw [simQ_corruptLT_bind, simQ_query_bind, fgOracleImpl_inr]
            simp only [AKE.FG.opImpl, ProbCompLift.id, StateT.run_bind, StateT.run_monadLift,
              monadLift_self, liftM, StateT.run_get, StateT.run_set, StateT.run_pure, List.lookup,
              pure_bind, bind_assoc, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none,
              simulateQ_pure]
            refine congrArg (fun k => ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _) >>= k)
              (funext fun kT => ?_)
            cases btest <;> rfl
          have hL : Pr{let x ← (do
              let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                S lts sss btest)
                (fullConfA.run (fun u => S.extractLTPK (lts u))
                  (fun u s => S.extractSSPub (sss u s)))).run
                  ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                   fun _ => false, fun _ _ _ => false, [], none⟩
              pure (b', btest, env))}[decide (x.1 = x.2.1) = true] =
            Pr{let y ← (do
              let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                S lts sss btest)
                (fullConfA.run (fun u => S.extractLTPK (lts u))
                  (fun u s => S.extractSSPub (sss u s)))).run
                  ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                   fun _ => false, fun _ _ _ => false, [], none⟩
              pure (decide (b' = btest)))}[y = true] := by
            have h1 : (do
                let p ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                  S lts sss btest)
                  (fullConfA.run (fun u => S.extractLTPK (lts u))
                    (fun u s => S.extractSSPub (sss u s)))).run
                    ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                     fun _ => false, fun _ _ _ => false, [], none⟩
                pure (p.1, btest, p.2)) =
              (fun p => (p.1, btest, p.2)) <$>
                (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
                  (fullConfA.run (fun u => S.extractLTPK (lts u))
                    (fun u s => S.extractSSPub (sss u s)))).run
                    ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                     fun _ => false, fun _ _ _ => false, [], none⟩ := by
              rw [map_eq_bind_pure_comp]; rfl
            have h2 : (do
                let p ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                  S lts sss btest)
                  (fullConfA.run (fun u => S.extractLTPK (lts u))
                    (fun u s => S.extractSSPub (sss u s)))).run
                    ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                     fun _ => false, fun _ _ _ => false, [], none⟩
                pure (decide (p.1 = btest))) =
              (fun p => decide (p.1 = btest)) <$>
                (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
                  (fullConfA.run (fun u => S.extractLTPK (lts u))
                    (fun u s => S.extractSSPub (sss u s)))).run
                    ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                     fun _ => false, fun _ _ _ => false, [], none⟩ := by
              rw [map_eq_bind_pure_comp]; rfl
            rw [h1, h2, prEvent_map, prEvent_map]
          rw [hL, hComp, prEvent_bind_const, prEvent_bind_const]
          have hm : (do
              let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _)
              pure (decide ((if btest then decide (kT ≠ (false, false, false)) else false) =
                btest))) =
            (fun kT => decide ((if btest then decide (kT ≠ (false, false, false)) else false) =
              btest)) <$> ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _) := by
            rw [map_eq_bind_pure_comp]; rfl
          rw [hm, prEvent_map]
        rw [prEvent_bind_eq_tsum, tsum_fintype]
        simp only [Fintype.sum_bool, prEvent_bool_eq]
        rw [hRunStep true, hRunStep false]
        have hF : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _)}[
            decide ((if false then decide (kT ≠ (false, false, false)) else false) = false) =
              true] = 1 := by
          rw [prEvent_eq_one_iff]; intro _ _; rfl
        have hT : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _)}[
            decide ((if true then decide (kT ≠ (false, false, false)) else false) = true) =
              true] = 7 / 8 := by
          have heq : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _)}[
              decide ((if true then decide (kT ≠ (false, false, false)) else false) = true) =
                true] =
            Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 64 Bool) : ProbComp _)}[
              decide (kT ≠ (false, false, false)) = true] :=
            prEvent_congr _ _ _ fun kT => by simp
          rw [heq, prEvent_uniform_ne, hCard8]
          norm_num
        rw [hF, hT, mul_one]
        have h716 : (1 : ℝ≥0∞) / 2 * (7 / 8) = 7 / 16 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm, mul_assoc,
            ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        have h816 : (1 : ℝ≥0∞) / 2 = 8 / 16 := by
          have h := ENNReal.mul_div_mul_left (1 : ℝ≥0∞) 2 (c := 8) (by norm_num) (by norm_num)
          simpa [show (8 : ℝ≥0∞) * 2 = 16 by norm_num] using h.symm
        rw [h716, h816, ← ENNReal.add_div]
        norm_num
      have htsum : ∑' p, Pr{let a ← S.setup}[a = p] *
          Pr{let x ← (match p with
            | (lts, sss) => do
                let btest ← ProbCompLift.id.liftProbComp.toFun Bool ($ᵗ Bool)
                let (b', env) ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly
                  S lts sss btest)
                  (fullConfA.run (fun u => S.extractLTPK (lts u))
                    (fun u s => S.extractSSPub (sss u s)))).run
                    ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                     fun _ => false, fun _ _ _ => false, [], none⟩
                pure (b', btest, env))}[decide (x.1 = x.2.1) = true] =
        ∑' p, Pr{let a ← S.setup}[a = p] * (15 / 16 : ℝ≥0∞) := by
        refine tsum_congr fun ⟨lts, sss⟩ => ?_
        by_cases hp : (lts, sss) ∈ support S.setup
        · exact congrArg _ (hsetup (lts, sss) hp)
        · have h0 : Pr{let a ← S.setup}[a = (lts, sss)] = 0 := by
            rw [prEvent_eq_zero_iff]; intro a ha hap; exact hp (hap ▸ ha)
          rw [h0, zero_mul, zero_mul]
      rw [htsum, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    rw [hPr, hCard8, show (2 : ℝ≥0∞) * (8 : ℕ) = 16 by norm_num]
    refine ENNReal.eq_sub_of_add_eq (by simp) ?_
    rw [← ENNReal.add_div, show (15 : ℝ≥0∞) + 1 = 16 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hAdvNoDash :
      AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDHNoDash S fullConfA =
        1 / 2 - 1 / (2 * (Fintype.card (TripleKey (fgToyTypes 64 Bool)) : ℝ)) := by
    unfold AKE.FG.advantage
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hWinNoDash]
    have hCard8 : Fintype.card (TripleKey (fgToyTypes 64 Bool)) = 8 := by
      change Fintype.card (Bool × Bool × Bool) = 8; decide
    rw [hCard8]
    have h15eq : (1 : ℝ≥0∞) - 1 / (2 * (8 : ℕ)) = 15 / 16 := by
      rw [show (2 : ℝ≥0∞) * (8 : ℕ) = 16 by norm_num]
      exact (ENNReal.eq_sub_of_add_eq (by simp) (by
        rw [← ENNReal.add_div, show (15 : ℝ≥0∞) + 1 = 16 by norm_num,
          ENNReal.div_self (by norm_num) (by norm_num)])).symm
    have h1516 : ((1 - 1 / (2 * (8 : ℕ)) : ℝ≥0∞)).toReal = (15 / 16 : ℝ) := by
      rw [h15eq, ENNReal.toReal_div]
      norm_num
    rw [h1516]
    norm_num
  have hRedPart : ∃ (env : FGEnv (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit)
      (π : FGSession (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit),
      env.sessions.lookup (0, 0) = some π ∧
      π.type = .reduced ∧ π.pcorr = false ∧
      ¬ noKemKeyConfusionReduced env π ∧
      ¬ cleanESS env (0, 0) π ∧
      ¬ cleanPQXDH env (0, 0) π ∧
      cleanPQXDHNoDash env (0, 0) π := by
    let cid0 : Cid (fgToyTypes 64 Bool) (Fin 64) 2 := ⟨1, 1, 2, some 9, none⟩
    let sid0 : Sid (fgToyTypes 64 Bool) (Fin 64) 2 :=
      ⟨0, 1, 0, 1, 2, some 9, none, 7, (9, false, 8)⟩
    let πA : FGSession (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit :=
      ⟨0, some 1, .initiator, .accepted, .reduced, some sid0, some cid0,
        some (2, some 9), none, some (false, false, false), false, false, .empty⟩
    let env : FGEnv (fgToyTypes 64 Bool) (Fin 64) 2 1 Unit :=
      ⟨fun u => if u = 0 then 0 else 1,
       fun u _ => if u = 0 then ⟨10, .ok (0, (false, 10)), 11, .ok (0, (true, 11))⟩
         else ⟨2, .ok (1, (false, 2)), 3, .ok (1, (true, 3))⟩,
       fun _ => true, fun _ _ _ => false, [((0, 0), πA)], some (0, 0)⟩
    have hNotHon : ¬ isHonestSSKEM env 9 := by
      rintro ⟨u, s, hEq⟩
      fin_cases u <;> fin_cases s <;> simp [env] at hEq
    have hNotDash : ¬ noKemKeyConfusionReduced env πA := by
      intro h
      obtain ⟨pk, hpk, hhon⟩ := h rfl
      simp only [πA, Option.bind_some, Option.some.injEq] at hpk
      subst hpk
      exact hNotHon hhon
    have hNotESS : ¬ cleanESS env (0, 0) πA := by
      rintro (⟨-, -, -, -, hd⟩ | ⟨hr, -⟩)
      · exact hNotDash hd
      · cases hr
    have hNotCl : ¬ cleanPQXDH env (0, 0) πA := by
      simp only [cleanPQXDH, πA, cleanReduced, cleanLTSS, cleanELT]
      rintro ((⟨-, hc, -⟩ | ⟨hr, -⟩) | (⟨-, v, hv, hc⟩ | ⟨hr, -⟩) | hess)
      · simp [env] at hc
      · cases hr
      · simp [env] at hc
      · cases hr
      · exact hNotESS hess
    have hNoDash : cleanPQXDHNoDash env (0, 0) πA := by
      dsimp only [cleanPQXDHNoDash, πA]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ⟨2, rfl, ?_⟩, ?_, rfl⟩))
      · rintro ⟨u, s, -, hc⟩; simp [env] at hc
      · rintro pk _ ⟨u, s, -, hc⟩; simp [env] at hc
    exact ⟨env, πA, by simp [env], rfl, rfl, hNotDash, hNotESS, hNotCl, hNoDash⟩
  refine ⟨advantage_zero_of_score_false o prm id cleanPQXDH fullConfA ?_,
    hWinNoDash, hAdvNoDash, hRedPart⟩
  intro x hx
  obtain ⟨hs, hnf, -⟩ := hSupp x hx
  simp [AKE.FG.score, hs, hnf]

/-! ## Section 4: Fixture 4 — Necessity of the `LEAK-BIND-SS-{CT,PK}` binding term -/

/-- Query budget of the re-encapsulation adversary `reencapA`:
`I = 1, R = 2, D = 1, corrLT = 1, corrSS = 2, reveals = 1, tests = 1, unif = 0`. -/
private def reencapBudget : AKE.FG.Budget := ⟨1, 2, 1, 1, 2, 1, 1, 0⟩

/-- Concrete re-encapsulation adversary on the non-binding toy KEM (`M = 1024`, `Key = Bool`,
`n_p = 2, n_ss = 2`): corrupts `LT 0`, `SS 1 0 .dh`, and `SS 1 0 .kem` (leaving `LT 1`
uncorrupted so `cleanELT` holds), creates two reduced responder sessions `(1, 0)` and `(1, 1)`,
initiates `(0, 0)` against `(1, 0)`'s bundle `B0`, re-encapsulates the same shared secret `ss`
under `(1, 1)`'s KEM key with ciphertext bit `true ≠ false`, delivers to `(1, 1)`, reveals
`(1, 1)`'s identical session key (non-partnered because `ct₁ ≠ ct₀`), and tests `(0, 0)`. -/
private def reencapA : FGAdversary (fgToyTypes 1024 Bool) 2 2 where
  run _ _ := do
    let _ ← query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr (.corruptLT 0))
    let _ ← query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr (.corruptSS 1 0 .dh))
    let _ ← query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr (.corruptSS 1 0 .kem))
    let (outB0, _) ← query (spec := ToyFGSpec 1024 Bool 2 2)
      (Sum.inr (.send 1 0 (.create 0 0 .reduced)))
    let (outB1, _) ← query (spec := ToyFGSpec 1024 Bool 2 2)
      (Sum.inr (.send 1 1 (.create 0 1 .reduced)))
    match outB0, outB1 with
    | .bundle B0, .bundle B1 =>
        let (outW0, _) ← query (spec := ToyFGSpec 1024 Bool 2 2)
          (Sum.inr (.send 0 0 (.init ⟨1, B0⟩)))
        match outW0 with
        | .wire w0 =>
            match w0.payload with
            | some (_, (_, _, ss)) =>
                let w1 : Wire (fgToyTypes 1024 Bool) :=
                  { w0 with payload := some (B1.kyber, (B1.kyber, true, ss)) }
                let _ ← query (spec := ToyFGSpec 1024 Bool 2 2)
                  (Sum.inr (.send 1 1 (.deliver ⟨0, w1⟩)))
                let kB? ← query (spec := ToyFGSpec 1024 Bool 2 2)
                  (Sum.inr (.revealSessKey 1 1))
                let kT? ← query (spec := ToyFGSpec 1024 Bool 2 2)
                  (Sum.inr (.test 0 0))
                pure (match kB?, kT? with
                  | some kB, some kT => decide (kT ≠ kB)
                  | _, _ => false)
            | none => pure false
        | _ => pure false
    | _, _ => pure false

private theorem isQueryBoundP_query_bind_step {ι : Type} {spec : OracleSpec ι}
    {p : ι → Prop} [DecidablePred p] {α : Type} {i : ι} {k : spec.Range i → OracleComp spec α}
    (n : ℕ) (h0 : ¬ p i → ∀ x, (k x).IsQueryBoundP p n)
    (h1 : p i → ∃ m, n = m + 1 ∧ ∀ x, (k x).IsQueryBoundP p m) :
    (query (spec := spec) i >>= k).IsQueryBoundP p n := by
  change (liftM (spec.query i) >>= k).IsQueryBoundP p n
  rw [isQueryBoundP_query_bind_iff]
  by_cases hp : p i
  · obtain ⟨m, rfl, hk⟩ := h1 hp
    refine ⟨Or.inr (by omega), fun x => ?_⟩
    simpa [hp] using hk x
  · refine ⟨Or.inl hp, fun x => ?_⟩
    simpa [hp] using h0 hp x

private theorem isQueryBoundP_reencapA
    (p : (ℕ ⊕ AKE.FG.Op (Fin 2) (Fin 2) (InitMsg (fgToyTypes 1024 Bool) 2)
      (RespMsg (fgToyTypes 1024 Bool) 2)) → Prop) [DecidablePred p]
    (cLT cSS1 cSS2 cC1 cC2 cI cD cR cT : ℕ)
    (hLT : p (Sum.inr (.corruptLT 0)) → cLT = 1)
    (hSS1 : p (Sum.inr (.corruptSS 1 0 .dh)) → cSS1 = 1)
    (hSS2 : p (Sum.inr (.corruptSS 1 0 .kem)) → cSS2 = 1)
    (hC1 : p (Sum.inr (.send 1 0 (.create 0 0 .reduced))) → cC1 = 1)
    (hC2 : p (Sum.inr (.send 1 1 (.create 0 1 .reduced))) → cC2 = 1)
    (hI : ∀ m, p (Sum.inr (.send 0 0 (.init m))) → cI = 1)
    (hD : ∀ m, p (Sum.inr (.send 1 1 (.deliver m))) → cD = 1)
    (hR : p (Sum.inr (.revealSessKey 1 1)) → cR = 1)
    (hT : p (Sum.inr (.test 0 0)) → cT = 1) :
    ∀ ltpk sspk,
      (reencapA.run ltpk sspk).IsQueryBoundP p
        (cLT + cSS1 + cSS2 + cC1 + cC2 + cI + cD + cR + cT) := by
  intro _ _
  have hStep : ∀ {α : Type} {i} {k : (ToyFGSpec 1024 Bool 2 2).Range i →
      OracleComp (ToyFGSpec 1024 Bool 2 2) α} (c rest : ℕ),
      (p i → c = 1) → (∀ x, (k x).IsQueryBoundP p rest) →
      (query (spec := ToyFGSpec 1024 Bool 2 2) i >>= k).IsQueryBoundP p (c + rest) := by
    intro α i k c rest hc hk
    refine isQueryBoundP_query_bind_step (c + rest)
      (fun _ x => (hk x).mono (Nat.le_add_left rest c))
      (fun hp => ⟨rest, by rw [hc hp]; omega, hk⟩)
  dsimp only [reencapA]
  have hEq : cLT + cSS1 + cSS2 + cC1 + cC2 + cI + cD + cR + cT =
      cLT + (cSS1 + (cSS2 + (cC1 + (cC2 + (cI + (cD + (cR + cT))))))) := by omega
  rw [hEq]
  refine hStep cLT _ hLT fun _ =>
    hStep cSS1 _ hSS1 fun _ =>
      hStep cSS2 _ hSS2 fun _ =>
        hStep cC1 _ hC1 fun x1 =>
          hStep cC2 _ hC2 fun x2 => ?_
  rcases x1 with ⟨outB0, _⟩
  rcases x2 with ⟨outB1, _⟩
  dsimp only
  cases outB0 <;> cases outB1 <;> try (simp; done)
  refine hStep cI _ (hI _) fun x3 => ?_
  rcases x3 with ⟨outW0, _⟩
  dsimp only
  cases outW0 <;> try (simp; done)
  rename_i w0
  dsimp only
  cases hpay : w0.payload with
  | none => simp
  | some pay =>
      rcases pay with ⟨_, _, _, ss⟩
      dsimp only
      refine hStep cD _ (hD _) fun _ =>
        hStep cR _ hR fun _ => ?_
      rw [← Nat.add_zero cT]
      exact hStep cT 0 hT fun _ => by simp

private theorem reencapA_within : reencapA.Within reencapBudget := by
  intro ltpk sspk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsInitSendQuery
      0 0 0 0 0 1 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ => rfl) (fun _ h => by simp at h) (by simp) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsRespCreateQuery
      0 0 0 1 1 0 0 0 0 (by simp) (by simp) (by simp) (fun _ => rfl) (fun _ => rfl)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsRespDeliverQuery
      0 0 0 0 0 0 1 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ _ => rfl) (by simp) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsCorrLTQuery
      1 0 0 0 0 0 0 0 0 (fun _ => rfl) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsCorrSSQuery
      0 1 1 0 0 0 0 0 0 (by simp) (fun _ => rfl) (fun _ => rfl) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsRevealQuery
      0 0 0 0 0 0 0 1 0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ => rfl) (by simp) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsTestQuery
      0 0 0 0 0 0 0 0 1 (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (fun _ => rfl) ltpk sspk
  · simpa [reencapBudget] using isQueryBoundP_reencapA AKE.FG.IsUnifQuery
      0 0 0 0 0 0 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) (by simp) ltpk sspk

/-- Helper: `lookup` after `upsertSession` at the same key returns the inserted session. -/
private theorem lookup_upsertSession_self {U S : Type} [DecidableEq U]
    (xs : List ((U × ℕ) × S)) (k : U × ℕ) (v : S) :
    (AKE.FG.upsertSession xs k v).lookup k = some v := by
  induction xs with
  | nil => simp [AKE.FG.upsertSession]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      dsimp only [AKE.FG.upsertSession]
      split_ifs with h
      · simp [List.lookup]
      · simp [List.lookup, show (k == k') = false from beq_false_of_ne (Ne.symm h), ih]

/-- Helper: `lookup` after `upsertSession` at a distinct key is unchanged. -/
private theorem lookup_upsertSession_ne {U S : Type} [DecidableEq U]
    (xs : List ((U × ℕ) × S)) (k k' : U × ℕ) (v : S) (hne : k ≠ k') :
    (AKE.FG.upsertSession xs k' v).lookup k = xs.lookup k := by
  induction xs with
  | nil =>
      simp [AKE.FG.upsertSession, List.lookup, show (k == k') = false from beq_false_of_ne hne]
  | cons hd tl ih =>
      rcases hd with ⟨k'', v''⟩
      dsimp only [AKE.FG.upsertSession]
      split_ifs with h
      · subst h
        simp [List.lookup, show (k == k'') = false from beq_false_of_ne hne]
      · by_cases hk : k = k''
        · subst hk; simp [List.lookup]
        · simp [List.lookup, show (k == k'') = false from beq_false_of_ne hk, ih]

/-- Exact evaluation of `reencapA` against the toy FG model (`M = 1024, Key = Bool`),
yielding `sound ∧ fresh cleanPQXDH` unconditionally and exact advantage `7 / 16`. -/
private theorem reencapA_exp_adv :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    let S := fgModelScheme o prm id 2
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S reencapA = 7 / 16 := by
  intro o prm S
  have hRun : ∀ lts sss,
      (lts, sss) ∈ support S.setup →
      ∀ btest : Bool,
      let initEnv : FGEnv (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit :=
        ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
         fun _ => false, fun _ _ _ => false, [], none⟩
      ∃ envF : Fin 1024 → Fin 1024 → FGEnv (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit,
        (∀ ekA ssA, AKE.FG.sound (envF ekA ssA) ∧ AKE.FG.fresh cleanPQXDH (envF ekA ssA)) ∧
        (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
          (reencapA.run (fun u => S.extractLTPK (lts u))
            (fun u s => S.extractSSPub (sss u s)))).run initEnv =
        (do
          let ekA ← ($ᵗ Fin 1024 : ProbComp (Fin 1024))
          let ssA ← ($ᵗ Fin 1024 : ProbComp (Fin 1024))
          let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)
          pure (if btest then decide (kT ≠ (false, false, false)) else false, envF ekA ssA)) := by
    intro lts sss hsetup btest initEnv
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false
      (show (lts, sss) ∈ support (fgModelScheme (fgToyOps 1024 false) (fgToyPrm 1024 2) id 2).setup
        from hsetup)
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig10, hPq10, hPqSig10⟩ := hSssEq 1 0
    obtain ⟨-, -, hPq11, hPqSig11⟩ := hSssEq 1 1
    let envF : Fin 1024 → Fin 1024 → FGEnv (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit :=
      fun ekA ssA =>
        let B0 := fgBundleOf prm (lts 1).1 (sss 1 0).spk.1
          ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩
        let πB0 : FGSession (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit :=
          ⟨1, none, .responder, .running, .reduced, none,
            some ⟨1, (lts 1).1, (sss 1 0).spk.1, some (sss 1 0).pqspk.1, none⟩,
            some ((sss 1 0).spk.1, some (sss 1 0).pqspk.1), none, none, false, false,
            .respAwaiting 0 0 .reduced
              ⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩ ()⟩
        let πB1 : FGSession (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit :=
          ⟨1, some 0, .responder, .accepted, .reduced,
            some ⟨0, 1, (lts 0).1, (lts 1).1, (sss 1 0).spk.1, some (sss 1 1).pqspk.1, none,
              ekA, ((sss 1 1).pqspk.1, true, ssA)⟩,
            some ⟨1, (lts 1).1, (sss 1 0).spk.1, some (sss 1 1).pqspk.1, none⟩,
            some ((sss 1 0).spk.1, some (sss 1 1).pqspk.1), none, some (false, false, false),
            true, true, .respDone⟩
        let πA : FGSession (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit :=
          ⟨0, some 1, .initiator, .accepted, .reduced,
            some ⟨0, 1, (lts 0).1, B0.identity, B0.signed, some B0.kyber, none, ekA,
              (B0.kyber, false, ssA)⟩,
            some ⟨1, B0.identity, B0.signed, some B0.kyber, none⟩,
            some (B0.signed, some B0.kyber), none, some (false, false, false),
            false, false, .empty⟩
        ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
         fun v => if v = 0 then true else false,
         fun v s sl =>
           if v = 1 ∧ s = 0 ∧ sl = .kem then true
           else if v = 1 ∧ s = 0 ∧ sl = .dh then true else false,
         [((1, 0), πB0), ((1, 1), πB1), ((0, 0), πA)], some (0, 0)⟩
    have hRunEq :
        (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
          (reencapA.run (fun u => S.extractLTPK (lts u))
            (fun u s => S.extractSSPub (sss u s)))).run initEnv =
        (do
          let ekA ← ($ᵗ Fin 1024 : ProbComp (Fin 1024))
          let ssA ← ($ᵗ Fin 1024 : ProbComp (Fin 1024))
          let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)
          pure (if btest then decide (kT ≠ (false, false, false)) else false,
            envF ekA ssA)) := by
      dsimp only [reencapA, initEnv]
      rw [simQ_corruptLT_bind, simQ_corruptSS_bind, simQ_corruptSS_bind]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc]
      rw [show S.runCreate lts sss 1 0 0 .reduced = _ from
        fgModelScheme_runCreate_reduced false prm lts sss 1 0 0
          ((lts 1).2, (false, (sss 1 0).spk.1)) ((lts 1).2, (true, (sss 1 0).pqspk.1))
          hSpkSig10 hPqSig10, pure_bind]
      erw [StateT.run_pure]
      simp only [pure_bind, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
        show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl]
      rw [show S.runCreate lts sss 1 0 1 .reduced = _ from
        fgModelScheme_runCreate_reduced false prm lts sss 1 0 1
          ((lts 1).2, (false, (sss 1 0).spk.1)) ((lts 1).2, (true, (sss 1 1).pqspk.1))
          hSpkSig10 hPqSig11, pure_bind]
      erw [StateT.run_pure]
      simp only [pure_bind, AKE.FG.sanitizeNewSession,
        AKE.FG.upsertSession, show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide, ↓reduceIte]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
        show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
        show (((0 : Fin 2), 0) == ((1 : Fin 2), 1)) = false from rfl]
      rw [show S.runInit lts sss 0 ⟨1, _⟩ = _ from
        fgModelScheme_runInit_ok false lts sss 0 1 _ (by simp [fgBundleOf])
          (by simp [fgBundleOf, hLts1]) (by simp [fgBundleOf, hLts1])]
      simp only [bind_assoc, pure_bind]
      refine congrArg (fun k => ($ᵗ Fin 1024 : ProbComp (Fin 1024)) >>= k) (funext fun ekA => ?_)
      refine congrArg (fun k => ($ᵗ Fin 1024 : ProbComp (Fin 1024)) >>= k) (funext fun ssA => ?_)
      erw [StateT.run_pure]
      simp only [pure_bind, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
        show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide,
        show ((1 : Fin 2), 1) ≠ ((0 : Fin 2), 0) by decide,
        show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
        fgWireOf, fgBundleOf, fgToyPrm]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_get, StateT.run_set, List.lookup, pure_bind, bind_assoc,
        show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true, and_self,
        ↓reduceIte]
      rw [show S.runDeliver lts sss _ _ = _ from
        fgModelScheme_runDeliver_ok false lts sss _ 0 1 .reduced _ (0 : Fin 2) _
          ((sss 1 1).pqspk.1, true, ssA) rfl rfl rfl rfl rfl hPq11 trivial, pure_bind]
      erw [StateT.run_pure]
      simp only [pure_bind, AKE.FG.sanitizeDeliveredSession,
        AKE.FG.upsertSession, show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide, ↓reduceIte]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_get, StateT.run_set, List.lookup,
        pure_bind, show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
        ↓reduceIte, AKE.FG.upsertSession, show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide]
      erw [StateT.run_pure]
      simp only [pure_bind]
      rw [simQ_query_bind, fgOracleImpl_inr]
      simp only [AKE.FG.opImpl, ProbCompLift.id, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, liftM, StateT.run_get, StateT.run_set, StateT.run_pure, List.lookup,
        pure_bind, bind_assoc,
        show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
        show (((0 : Fin 2), 0) == ((1 : Fin 2), 1)) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Option.isSome_none,
        simulateQ_pure]
      refine congrArg (fun k => ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _) >>= k)
        (funext fun kT => ?_)
      erw [StateT.run_pure]
      cases btest <;> simp [envF, fgBundleOf]
    refine ⟨envF, fun ekA ssA => ?_, hRunEq⟩
    -- Prove sound and fresh cleanPQXDH on the concrete final environment.
    have hNeSid :
        (⟨0, 1, (lts 0).1, (lts 1).1, (sss 1 0).spk.1, some (sss 1 1).pqspk.1, none,
          ekA, ((sss 1 1).pqspk.1, true, ssA)⟩ : Sid (fgToyTypes 1024 Bool) (Fin 1024) 2) ≠
        ⟨0, 1, (lts 0).1, (lts 1).1, (sss 1 0).spk.1, some (sss 1 0).pqspk.1, none,
          ekA, ((sss 1 0).pqspk.1, false, ssA)⟩ := by
      intro h
      have hct := congrArg (fun x => x.ct.2.1) h
      simp at hct
    have hSound : AKE.FG.sound (envF ekA ssA) := by
      dsimp only [envF]
      refine ⟨?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
        · exact absurd rfl hne
        · cases hs₁
        · cases hs₁
        · cases hs₂
        · exact absurd rfl hne
        · simp only [fgBundleOf, Option.some.injEq] at hs₁ hs₂
          exact absurd (hs₁.trans hs₂.symm) hNeSid
        · cases hs₂
        · simp only [fgBundleOf, Option.some.injEq] at hs₁ hs₂
          exact absurd (hs₂.trans hs₁.symm) hNeSid
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
        · exact absurd rfl hne
        · cases hs₁
        · cases hs₁
        · cases hs₂
        · exact absurd rfl hne
        · simp only [fgBundleOf, Option.some.injEq] at hs₁ hs₂
          exact absurd (hs₁.trans hs₂.symm) hNeSid
        · cases hs₂
        · simp only [fgBundleOf, Option.some.injEq] at hs₁ hs₂
          exact absurd (hs₂.trans hs₁.symm) hNeSid
        · exact absurd rfl hne
      · intro p₁ hp₁ _ _ _ _ _ _ _ _ _ _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁
        rcases hp₁ with rfl | rfl | rfl <;> rfl
    have hFresh : AKE.FG.fresh cleanPQXDH (envF ekA ssA) := by
      dsimp only [envF]
      refine ⟨(0, 0), _, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro p hp hne ⟨s, hsA, hsP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · cases hsP
        · simp only [fgBundleOf, Option.some.injEq] at hsA hsP
          exact absurd (hsP.trans hsA.symm) hNeSid
        · exact absurd rfl hne
      · simp only [cleanPQXDH, cleanReduced]
        exact Or.inr (Or.inl (Or.inl ⟨rfl, 1, rfl, by simp⟩))
    exact ⟨hSound, hFresh⟩
  -- Compute exact winning probability 15 / 16 and advantage 7 / 16.
  have hCard8 : Fintype.card (TripleKey (fgToyTypes 1024 Bool)) = 8 := by
    change Fintype.card (Bool × Bool × Bool) = 8; decide
  have hWin :
      Pr{let b ← (AKE.FG.Exp ProbCompRuntime.probComp.toProbCompLift .initiatorOnly
        cleanPQXDH S reencapA)}[b = true] = 15 / 16 := by
    unfold AKE.FG.Exp AKE.FG.ExpWithEnv
    dsimp only [ProbCompRuntime.probComp]
    simp only [bind_assoc, pure_bind]
    rw [prEvent_bind_eq_tsum]
    have hstep : ∀ p ∈ support S.setup,
        Pr{let b ← (do
          let btest ← ProbCompLift.id.liftProbComp.toFun Bool ($ᵗ Bool)
          let p' ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S p.1 p.2 btest)
            (reencapA.run (fun u => S.extractLTPK (p.1 u))
              (fun u s => S.extractSSPub (p.2 u s)))).run
              ⟨fun u => S.extractLTPK (p.1 u), fun u s => S.extractSSPub (p.2 u s),
               fun _ => false, fun _ _ _ => false, [], none⟩
          pure (AKE.FG.score cleanPQXDH p'.1 btest p'.2))}[b = true] = 15 / 16 := by
      intro ⟨lts, sss⟩ hsetup
      change Pr{let b ← (do
        let btest ← ($ᵗ Bool : ProbComp Bool)
        let p' ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
          (reencapA.run (fun u => S.extractLTPK (lts u))
            (fun u s => S.extractSSPub (sss u s)))).run
            ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
             fun _ => false, fun _ _ _ => false, [], none⟩
        pure (AKE.FG.score cleanPQXDH p'.1 btest p'.2))}[b = true] = 15 / 16
      rw [prEvent_bind_eq_tsum, tsum_fintype]
      simp only [Fintype.sum_bool, prEvent_bool_eq]
      have hBit : ∀ btest : Bool,
          Pr{let b ← (do
            let p' ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S lts sss btest)
              (reencapA.run (fun u => S.extractLTPK (lts u))
                (fun u s => S.extractSSPub (sss u s)))).run
                ⟨fun u => S.extractLTPK (lts u), fun u s => S.extractSSPub (sss u s),
                 fun _ => false, fun _ _ _ => false, [], none⟩
            pure (AKE.FG.score cleanPQXDH p'.1 btest p'.2))}[b = true] =
          Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)}[
            decide ((if btest then decide (kT ≠ (false, false, false)) else false) = btest) =
              true] := by
        intro btest
        obtain ⟨envF, hSF, hEq⟩ := hRun lts sss hsetup btest
        rw [hEq]
        simp only [bind_assoc, pure_bind]
        have hScore : ∀ ekA ssA kT,
            AKE.FG.score cleanPQXDH
              (if btest then decide (kT ≠ (false, false, false)) else false) btest (envF ekA ssA) =
            decide ((if btest then decide (kT ≠ (false, false, false)) else false) = btest) := by
          intro ekA ssA kT
          obtain ⟨hs, hf⟩ := hSF ekA ssA
          simp [AKE.FG.score, hs, hf]
        simp only [hScore]
        rw [prEvent_bind_const, prEvent_bind_const]
        have hm : (do
            let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)
            pure (decide ((if btest then decide (kT ≠ (false, false, false)) else false) =
              btest))) =
          (fun kT => decide ((if btest then decide (kT ≠ (false, false, false)) else false) =
            btest)) <$> ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _) := by
          rw [map_eq_bind_pure_comp]; rfl
        rw [hm, prEvent_map]
      rw [hBit true, hBit false]
      have hF : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)}[
          decide ((if false then decide (kT ≠ (false, false, false)) else false) = false) =
            true] = 1 := by
        rw [prEvent_eq_one_iff]; intro _ _; rfl
      have hT : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)}[
          decide ((if true then decide (kT ≠ (false, false, false)) else false) = true) =
            true] = 7 / 8 := by
        have heq : Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)}[
            decide ((if true then decide (kT ≠ (false, false, false)) else false) = true) =
              true] =
          Pr{let kT ← ($ᵗ TripleKey (fgToyTypes 1024 Bool) : ProbComp _)}[
            decide (kT ≠ (false, false, false)) = true] :=
          prEvent_congr _ _ _ fun kT => by simp
        rw [heq, prEvent_uniform_ne, hCard8]
        norm_num
      rw [hF, hT, mul_one]
      have h716 : (1 : ℝ≥0∞) / 2 * (7 / 8) = 7 / 16 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm, mul_assoc,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      have h816 : (1 : ℝ≥0∞) / 2 = 8 / 16 := by
        have h := ENNReal.mul_div_mul_left (1 : ℝ≥0∞) 2 (c := 8) (by norm_num) (by norm_num)
        simpa [show (8 : ℝ≥0∞) * 2 = 16 by norm_num] using h.symm
      rw [h716, h816, ← ENNReal.add_div]
      norm_num
    have htsum : ∑' p, Pr{let a ← S.setup}[a = p] *
        Pr{let b ← (do
          let btest ← ProbCompLift.id.liftProbComp.toFun Bool ($ᵗ Bool)
          let p' ← (simulateQ (AKE.FG.oracleImpl ProbCompLift.id .initiatorOnly S p.1 p.2 btest)
            (reencapA.run (fun u => S.extractLTPK (p.1 u))
              (fun u s => S.extractSSPub (p.2 u s)))).run
              ⟨fun u => S.extractLTPK (p.1 u), fun u s => S.extractSSPub (p.2 u s),
               fun _ => false, fun _ _ _ => false, [], none⟩
          pure (AKE.FG.score cleanPQXDH p'.1 btest p'.2))}[b = true] =
      ∑' p, Pr{let a ← S.setup}[a = p] * (15 / 16 : ℝ≥0∞) := by
      refine tsum_congr fun ⟨lts, sss⟩ => ?_
      by_cases hp : (lts, sss) ∈ support S.setup
      · exact congrArg _ (hstep (lts, sss) hp)
      · have h0 : Pr{let a ← S.setup}[a = (lts, sss)] = 0 := by
          rw [prEvent_eq_zero_iff]; intro a ha hap; exact hp (hap ▸ ha)
        rw [h0, zero_mul, zero_mul]
    rw [htsum, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  unfold AKE.FG.advantage
  rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton, hWin,
    ENNReal.toReal_div]
  norm_num

/-- Helper: every key pair drawn by `KEMBinding.drawVec (fgToyOps M k₀).pqKeys n` satisfies
`pk = sk`. -/
private theorem drawVec_toyPQ_eq {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) :
    ∀ (n : ℕ) (keys : Fin n → Fin M × Fin M),
      keys ∈ support (KEMBinding.drawVec (fgToyOps M k₀).pqKeys n) →
      ∀ i : Fin n, (keys i).1 = (keys i).2
  | 0, _, _, i => Fin.elim0 i
  | n + 1, keys, h, i => by
      simp only [KEMBinding.drawVec, fgToyOps, mem_support_bind_iff, support_map,
        support_pure, Set.mem_singleton_iff, Set.mem_image] at h
      obtain ⟨_, ⟨x, -, rfl⟩, f, hf, rfl⟩ := h
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; exact drawVec_toyPQ_eq k₀ n f hf j

/-- Helper: if `recs` contains two in-range records `(i, cti)` and `(j, ctj)` that satisfy
`KEMBinding.bindWins`, then `findBindCollision` returns a winning quadruple. -/
private theorem findBindCollision_wins {t : Types} [DecidableEq t.PK] [DecidableEq t.CT]
    [DecidableEq t.Bytes] (o : Ops t) {n : ℕ} (keys : Fin n → t.PK × t.SK)
    (recs : List (ℕ × t.CT)) (i j : Fin n) (cti ctj : t.CT)
    (hi : (i.val, cti) ∈ recs) (hj : (j.val, ctj) ∈ recs)
    (hw : KEMBinding.bindWins (fun sk ct => (o.decaps sk ct).toOption)
      (keys i).1 (keys i).2 cti (keys j).1 (keys j).2 ctj = true) :
    ∃ res, findBindCollision o keys recs = some res ∧
      KEMBinding.bindWins (fun sk ct => (o.decaps sk ct).toOption)
        (keys res.1).1 (keys res.1).2 res.2.1
        (keys res.2.2.1).1 (keys res.2.2.1).2 res.2.2.2 = true := by
  unfold findBindCollision
  set validRecs : List (Fin n × t.CT) := recs.filterMap fun (idx, ct) =>
    if h : idx < n then some (⟨idx, h⟩, ct) else none
  have hvi : (i, cti) ∈ validRecs := by
    rw [List.mem_filterMap]
    exact ⟨(i.val, cti), hi, by simp [i.isLt]⟩
  have hvj : (j, ctj) ∈ validRecs := by
    rw [List.mem_filterMap]
    exact ⟨(j.val, ctj), hj, by simp [j.isLt]⟩
  cases hfind : validRecs.findSome? fun (a, cta) =>
      validRecs.findSome? fun (b, ctb) =>
        if KEMBinding.bindWins (fun sk ct => (o.decaps sk ct).toOption)
            (keys a).1 (keys a).2 cta (keys b).1 (keys b).2 ctb then
          some (a, cta, b, ctb)
        else none with
  | none =>
      rw [List.findSome?_eq_none_iff] at hfind
      have h1 := hfind (i, cti) hvi
      rw [List.findSome?_eq_none_iff] at h1
      have h2 := h1 (j, ctj) hvj
      simp [hw] at h2
  | some res =>
      refine ⟨res, rfl, ?_⟩
      rw [List.findSome?_eq_some_iff] at hfind
      obtain ⟨_, ⟨a, cta⟩, _, _, hinner, -⟩ := hfind
      rw [List.findSome?_eq_some_iff] at hinner
      obtain ⟨_, ⟨b, ctb⟩, _, _, hres, -⟩ := hinner
      dsimp only at hres
      split_ifs at hres with hwin
      injection hres with hres; subst hres; exact hwin

/-- Helper: support characterization of `drawFin n (fun _ => (fgToyOps M k₀).ecKeys)`. -/
private theorem drawFin_toyEC_eq {M : ℕ} [NeZero M] {Key : Type} (k₀ : Key) :
    ∀ (n : ℕ) (f : Fin n → EC (fgToyTypes M Key)),
      f ∈ support (drawFin n (fun _ => (fgToyOps M k₀).ecKeys)) →
      ∀ i : Fin n, (f i).1 = (f i).2
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
      simp only [drawFin, fgToyOps, mem_support_bind_iff, support_map,
        support_pure, Set.mem_singleton_iff, Set.mem_image] at h
      obtain ⟨_, ⟨x, -, rfl⟩, rest, hrest, rfl⟩ := h
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; exact drawFin_toyEC_eq k₀ n rest hrest j

/-- The binding reduction `fgBindRed51` achieves exact advantage `1` on `reencapA`. -/
private theorem reencapA_bindAdv_one :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    let N_KEM := fgNumKEM 2 2 reencapBudget
    genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm id reencapA reencapBudget) = 1 := by
  intro o prm N_KEM
  unfold genLeakBindAdvantage KEMBinding.leakBindAdvantage
  suffices h1 : Pr{let b ← (KEMBinding.leakBindExp o.pqKeys
      (fun sk ct => (o.decaps sk ct).toOption) (max 2 N_KEM)
      (fgBindRed51 o prm id reencapA reencapBudget))}[b = true] = 1 by
    rw [h1, ENNReal.toReal_one]
  rw [prEvent_eq_one_iff]
  intro b hb
  unfold KEMBinding.leakBindExp at hb
  simp only [mem_support_bind_iff] at hb
  obtain ⟨keys, hkeys, res?, hres, hb⟩ := hb
  have hKeysEq : ∀ i : Fin (max 2 N_KEM), (keys i).1 = (keys i).2 :=
    drawVec_toyPQ_eq false (max 2 N_KEM) keys hkeys
  have hM : max 2 N_KEM = 6 := rfl
  dsimp only [fgBindRed51, fgBindRedCore] at hres
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
  obtain ⟨lts, hlts, sss, hsss, btest, -, ⟨_, st⟩, hsim, hresEq⟩ := hres
  subst hresEq
  have hLtsEq : ∀ u : Fin 2, (lts u).1 = (lts u).2 := drawFin_toyEC_eq false 2 lts hlts
  have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
  have hSss1 :
      (sss 1 0).spk.1 = (sss 1 0).spk.2 ∧
      (sss 1 0).spkSig = .ok ((lts 1).2, (false, (sss 1 0).spk.1)) ∧
      (sss 1 0).pqspk = keys ⟨2, by omega⟩ ∧
      (sss 1 0).pqspkSig = .ok ((lts 1).2, (true, (sss 1 0).pqspk.1)) ∧
      (sss 1 1).pqspk = keys ⟨3, by omega⟩ ∧
      (sss 1 1).pqspkSig = .ok ((lts 1).2, (true, (sss 1 1).pqspk.1)) := by
    simp only [drawFin, o, fgToyOps, pure_bind, mem_support_bind_iff, support_map, support_pure,
      Set.mem_singleton_iff, Set.mem_image] at hsss
    obtain ⟨_, -, rest, ⟨row1, hrow1, rfl⟩, rfl⟩ := hsss
    obtain ⟨b10, ⟨s10, ⟨_, -, rfl⟩, rfl⟩, rest11, ⟨b11, ⟨s11, ⟨_, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hrow1
    refine ⟨rfl, rfl, ?_, rfl, ?_, rfl⟩ <;> simp [N_KEM, fgNumKEM, reencapBudget]
  obtain ⟨-, hSpkSig10, hPq10Def, hPqSig10, hPq11Def, hPqSig11⟩ := hSss1
  -- Step `runFGSim` through `reencapA` to extract the two recorded KEM pairs.
  unfold runFGSim at hsim
  dsimp only [reencapA] at hsim
  -- Steps 1-3: corruptLT 0, corruptSS 1 0 .dh, corruptSS 1 0 .kem
  rw [simQ_query_bind, mem_support_bind_iff] at hsim
  obtain ⟨⟨_, st1⟩, hq1, hsim1⟩ := hsim
  simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq1
  injection hq1 with _ hst1; subst hst1
  rw [simQ_query_bind, mem_support_bind_iff] at hsim1
  obtain ⟨⟨_, st2⟩, hq2, hsim2⟩ := hsim1
  simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq2
  injection hq2 with _ hst2; subst hst2
  rw [simQ_query_bind, mem_support_bind_iff] at hsim2
  obtain ⟨⟨_, st3⟩, hq3, hsim3⟩ := hsim2
  simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq3
  injection hq3 with _ hst3; subst hst3
  -- Step 4: create 1 0 (.create 0 0 .reduced)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim3
  obtain ⟨⟨⟨outB0, _⟩, st4⟩, hq4, hsim4⟩ := hsim3
  simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init, StateT.run_bind, StateT.run_get,
    StateT.run_set, StateT.run_pure, List.lookup, pure_bind, hSpkSig10, hPqSig10,
    Option.isSome_none, show (AKE.FG.HandshakeType.reduced == .full) = false from rfl,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession] at hq4
  injection hq4 with h4 hst4; injection h4 with houtB0 _; subst houtB0 hst4
  -- Step 5: create 1 1 (.create 0 1 .reduced)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim4
  obtain ⟨⟨⟨outB1, _⟩, st5⟩, hq5, hsim5⟩ := hsim4
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, StateT.run_set,
    StateT.run_pure, List.lookup, pure_bind, hSpkSig10, hPqSig11,
    show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl, Option.isSome_none,
    show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide] at hq5
  injection hq5 with h5 hst5; injection h5 with houtB1 _; subst houtB1 hst5
  -- Step 6: init 0 0 (.init ⟨1, B0⟩)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim5
  obtain ⟨⟨⟨outW0, _⟩, st6⟩, hq6, hsim6⟩ := hsim5
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, StateT.run_get, List.lookup, pure_bind, bind_assoc,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 1)) = false from rfl, o, fgToyOps_aliceDraw] at hq6
  rw [mem_support_bind_iff] at hq6
  obtain ⟨ekA, -, hq6⟩ := hq6
  rw [mem_support_bind_iff] at hq6
  obtain ⟨ssA, -, hq6⟩ := hq6
  rw [fgToy_aliceTry_ok false 0 1 (lts 0) (lts 1).1 _ ekA ssA
    (by simp [fgBundleOf]) (by simp [fgBundleOf, hLts1]) (by simp [fgBundleOf, hLts1])] at hq6
  -- `hitIdx?` finds some `k₀ < 6` with `(keys ⟨k₀, _⟩).1 = (keys 2).1`.
  have hHit : ∃ k₀, ∃ hk₀ : k₀ < max 2 N_KEM,
      (List.range (min (max 2 N_KEM) (2 * 2 + (0 + 1 + 1)))).find? (fun k =>
        if h : k < max 2 N_KEM then
          decide ((keys ⟨k, h⟩).1 =
            (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
              ⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩).kyber)
        else false) = some k₀ ∧
      (keys ⟨k₀, hk₀⟩).1 = (keys ⟨2, by omega⟩).1 := by
    have h2mem : 2 ∈ List.range (min (max 2 N_KEM) (2 * 2 + (0 + 1 + 1))) := by
      simp [hM]
    cases hf : (List.range (min (max 2 N_KEM) (2 * 2 + (0 + 1 + 1)))).find? (fun k =>
        if h : k < max 2 N_KEM then
          decide ((keys ⟨k, h⟩).1 =
            (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
              ⟨none, (sss 1 0).pqspk, ((lts 1).2, (true, (sss 1 0).pqspk.1))⟩).kyber)
        else false) with
    | none =>
        rw [List.find?_eq_none] at hf
        have h2f := hf 2 h2mem
        simp [hM, fgBundleOf, hPq10Def] at h2f
    | some k₀ =>
        have hsome := List.find?_some hf
        split_ifs at hsome with hk₀
        simp only [fgBundleOf, hPq10Def, decide_eq_true_eq] at hsome
        exact ⟨k₀, hk₀, rfl, hsome⟩
  obtain ⟨k₀, hk₀, hHitEq, hPk0Eq⟩ := hHit
  dsimp only [N_KEM] at hHitEq
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq6
  rw [hHitEq] at hq6
  dsimp only at hq6
  simp only [StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure, pure_bind,
    List.nil_append, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide,
    show ((1 : Fin 2), 1) ≠ ((0 : Fin 2), 0) by decide, ↓reduceIte] at hq6
  injection hq6 with h6 hst6; injection h6 with houtW0 _; subst houtW0 hst6
  -- Step 7: deliver 1 1 (.deliver ⟨0, w1⟩)
  dsimp only [fgWireOf, fgBundleOf, fgToyPrm] at hsim6
  rw [simQ_query_bind, mem_support_bind_iff] at hsim6
  obtain ⟨⟨_, st7⟩, hq7, hsim7⟩ := hsim6
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, List.lookup,
    pure_bind, show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
    and_self, ↓reduceIte, fgWireOf, fgBundleOf] at hq7
  rw [fgToy_bobTry_ok false 1 0 (lts 0).1 (lts 1) (sss 1 0).spk _ _
    rfl rfl ((sss 1 1).pqspk.1, true, ssA) rfl
    (by rw [hPq11Def]; exact hKeysEq ⟨3, by omega⟩) trivial] at hq7
  simp only [AKE.FG.sanitizeDeliveredSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide, ↓reduceIte] at hq7
  injection hq7 with _ hst7; subst hst7
  -- Step 8: revealSessKey 1 1 (preserves kemRecords)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim7
  obtain ⟨⟨_, st8⟩, hq8, hsim8⟩ := hsim7
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, StateT.run_set,
    List.lookup, pure_bind, show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl,
    beq_self_eq_true, ↓reduceIte, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide] at hq8
  injection hq8 with _ hst8; subst hst8
  -- Step 9: test 0 0 (preserves kemRecords)
  rw [simQ_query_bind, mem_support_bind_iff] at hsim8
  obtain ⟨⟨_, st9⟩, hq9, hsim9⟩ := hsim8
  simp only [fgSimOpImpl, QueryImpl.add_apply, ProbCompLift.id, StateT.run_bind,
    StateT.run_monadLift, monadLift_self, liftM, StateT.run_get, StateT.run_set, List.lookup,
    pure_bind, bind_assoc, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 1)) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, and_self, Option.isSome_none] at hq9
  rw [mem_support_bind_iff] at hq9
  obtain ⟨_, -, hq9⟩ := hq9
  erw [StateT.run_pure] at hq9
  simp only [support_pure, Set.mem_singleton_iff] at hq9
  injection hq9 with _ hst9; subst hst9
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hsim9
  injection hsim9 with _ hst; subst hst
  -- `st.kemRecords` holds `(k₀, ((keys 2).1, false, ssA))` and `(3, ((keys 3).1, true, ssA))`.
  have hWin := findBindCollision_wins o keys
    [(k₀, ((sss 1 0).pqspk.1, false, ssA)), (1 * 2 + 1, ((sss 1 1).pqspk.1, true, ssA))]
    ⟨k₀, hk₀⟩ ⟨3, by omega⟩ ((sss 1 0).pqspk.1, false, ssA) ((sss 1 1).pqspk.1, true, ssA)
    (by simp) (by simp) (by
      simp only [KEMBinding.bindWins, o, fgToyOps, hPq10Def, hPq11Def]
      rw [← hKeysEq ⟨k₀, hk₀⟩, hPk0Eq, ← hKeysEq ⟨3, by omega⟩]
      simp)
  obtain ⟨res, hFindEq, hResWin⟩ := hWin
  simp only [List.cons_append, List.nil_append, Fin.val_one] at hb
  rw [hFindEq] at hb
  simp only [support_pure, Set.mem_singleton_iff] at hb
  rw [hb]
  exact hResWin

/-- Local alias for `ProbCompLift` into `OracleComp (unifSpec + spec)`, definitionally equal
to the lift used inside `Protocols.Models.PQXDHGen.FG.Reductions`. -/
private def liftProbSpec {ι : Type} {spec : OracleSpec ι} :
    ProbCompLift (OracleComp (unifSpec + spec)) :=
  ProbCompLift.ofMonadLift (OracleComp (unifSpec + spec))

/-- Predicate asserting that a `StateT (FGSimState ...)` hook never clears a boolean flag. -/
private def HookPreservesFlag {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool)
    (comp : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α) : Prop :=
  ∀ st s₀ x st' s', flag st = true →
    ((x, st'), s') ∈ support ((simulateQ impl (comp.run st)).run s₀) → flag st' = true

private theorem hookPreservesFlag_pure {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool) (a : α) :
    HookPreservesFlag impl flag (pure a) := by
  intro st s₀ x st' s' hF h
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; rw [h2]; exact hF

private theorem hookPreservesFlag_get {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool) :
    HookPreservesFlag impl flag get := by
  intro st s₀ x st' s' hF h
  simp only [StateT.run_get, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; rw [h2]; exact hF

private theorem hookPreservesFlag_modify {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool)
    (f : FGSimState t DHNorm n_p n_ss η → FGSimState t DHNorm n_p n_ss η)
    (hf : ∀ st, flag st = true → flag (f st) = true) :
    HookPreservesFlag impl flag (modify f) := by
  intro st s₀ x st' s' hF h
  simp only [StateT.run_modify, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; rw [h2]; exact hf st hF

private theorem hookPreservesFlag_liftM {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool) (c : OracleComp spec α) :
    HookPreservesFlag impl flag (liftM c) := by
  intro st s₀ x st' s' hF h
  simp only [StateT.run_monadLift, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  injection h with h1 _; injection h1 with _ h2; rw [h2]; exact hF

private theorem hookPreservesFlag_bind {ι : Type} {spec : OracleSpec ι} {σ α β DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool)
    {c : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α}
    {k : α → StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) β}
    (hc : HookPreservesFlag impl flag c) (hk : ∀ a, HookPreservesFlag impl flag (k a)) :
    HookPreservesFlag impl flag (c >>= k) := by
  intro st s₀ x st' s' hF h
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at h
  obtain ⟨⟨⟨a, st₁⟩, s₁⟩, h1, h2⟩ := h
  exact hk a st₁ s₁ x st' s' (hc st s₀ a st₁ s₁ hF h1) h2

private theorem hookPreservesFlag_liftProb {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool) (c : ProbComp α) :
    HookPreservesFlag (t := t) (DHNorm := DHNorm) (n_p := n_p) (n_ss := n_ss) (η := η)
      impl flag (liftM c) := by
  intro st s₀ x st' s' hF h
  have hRun : ((liftM c : StateT (FGSimState t DHNorm n_p n_ss η)
        (OracleComp (unifSpec + spec)) α).run st) =
      (liftM c : OracleComp (unifSpec + spec) α) >>= fun a => pure (a, st) := by
    change (liftM ((liftM c : StateT (FGSimState t DHNorm n_p n_ss η) ProbComp α).run st) :
        OracleComp (unifSpec + spec) (α × FGSimState t DHNorm n_p n_ss η)) = _
    rw [StateT.run_monadLift, liftM_bind]
    simp only [liftM_pure, monadLift_self]
  rw [hRun] at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  injection h with h1 _; injection h1 with _ h2; rw [h2]; exact hF

private theorem hookPreservesFlag_ite {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool) {c : Prop} [Decidable c]
    {a b : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α}
    (ha : HookPreservesFlag impl flag a) (hb : HookPreservesFlag impl flag b) :
    HookPreservesFlag impl flag (if c then a else b) := by
  split_ifs <;> assumption

private structure HooksPreserveFlag {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (flag : FGSimState t DHNorm n_p n_ss η → Bool)
    (H : FGSimHooks t DHNorm n_p n_ss η (OracleComp spec)) : Prop where
  openResp : ∀ lts sss u s1 s2 ht, HookPreservesFlag impl flag (H.openResp lts sss u s1 s2 ht)
  aliceRun : ∀ lts sss u i msg, HookPreservesFlag impl flag (H.aliceRun lts sss u i msg)
  bobRun : ∀ lts sss π s1 ht s h msg, HookPreservesFlag impl flag (H.bobRun lts sss π s1 ht s h msg)
  onCorrLT : ∀ lts u, HookPreservesFlag impl flag (H.onCorrLT lts u)
  onCorrSS : ∀ sss u s slot, HookPreservesFlag impl flag (H.onCorrSS sss u s slot)

/-- Monotonicity of `aborted` or `nonPartnerRefused` across an arbitrary `OracleComp` run
through `fgSimOpImpl` whenever every hook preserves the flag. -/
private theorem simQ_fgSim_flag_mono {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} [SampleableType t.Key] {n_p n_ss : ℕ}
    {impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp)}
    {prm : FGModelParams t n_p} {dhNorm : t.Pub → DHNorm}
    {H : FGSimHooks t DHNorm n_p n_ss η (OracleComp (unifSpec + spec))}
    {lts : Fin n_p → EC t} {sss : Fin n_p → Fin n_ss → SSBatch t} {btest : Bool}
    (flag : FGSimState t DHNorm n_p n_ss η → Bool)
    (hflag : flag = (fun s => s.aborted) ∨ flag = (fun s => s.nonPartnerRefused))
    {α : Type} {oa : OracleComp (unifSpec + AKE.FG.oracleSpec (Fin n_p) (Fin n_ss)
      (InitMsg t n_p) (RespMsg t n_p) (Bundle t) (Wire t) t.Priv (SSKeyPriv t) (TripleKey t)) α}
    {stA stB : FGSimState t DHNorm n_p n_ss η} {sA sB : σ} {a : α}
    (hF : flag stA = true)
    (h : ((a, stB), sB) ∈ support ((simulateQ impl ((simulateQ
      (fgSimOpImpl liftProbSpec prm dhNorm H lts sss btest) oa).run stA)).run sA))
    (hH : HooksPreserveFlag impl flag H) :
    flag stB = true := by
  induction oa using OracleComp.inductionOn generalizing stA sA with
  | pure y =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
      injection h with h1 _; injection h1 with _ hst; rw [hst]; exact hF
  | query_bind q k ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨⟨⟨r, stM⟩, sM⟩, h1, h2⟩ := h
      have hFM : flag stM = true := by
        rcases q with uq | op
        · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_monadLift,
            simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
          obtain ⟨_, -, h1⟩ := h1
          injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
        · rcases op with ⟨u, i, m⟩ | u | ⟨u, s, sl⟩ | ⟨u, i⟩ | ⟨u, i⟩
          · rcases m with ⟨sDH, sKEM, ht⟩ | msg | msg
            · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
              pure_bind] at h1
              cases hlu : stA.env.sessions.lookup (u, i) with
              | some _ =>
                  simp only [hlu] at h1
                  injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
              | none =>
                  simp only [hlu] at h1
                  cases hsig : (sss u sDH).spkSig with
                  | error _ =>
                      simp only [hsig, StateT.run_bind, StateT.run_modify, pure_bind] at h1
                      injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                      rcases hflag with rfl | rfl <;> exact hF
                  | ok σs =>
                      simp only [hsig, StateT.run_bind, StateT.run_get, pure_bind] at h1
                      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h1
                      obtain ⟨⟨⟨r?, st1⟩, s1⟩, hop, h1⟩ := h1
                      have hF1 := hH.openResp lts sss u sDH sKEM ht _ sA _ st1 s1 hF hop
                      cases r? with
                      | none =>
                          simp only [StateT.run_bind, StateT.run_set, pure_bind] at h1
                          injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                          rcases hflag with rfl | rfl <;> exact hF1
                      | some sh =>
                          rcases sh with ⟨s, h⟩
                          dsimp only at h1
                          split_ifs at h1 <;>
                            (simp only [StateT.run_bind, StateT.run_set, pure_bind] at h1
                             injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                             rcases hflag with rfl | rfl <;> exact hF1)
            · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
              pure_bind] at h1
              cases hlu : stA.env.sessions.lookup (u, i) with
              | some _ =>
                  simp only [hlu] at h1
                  injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
              | none =>
                  simp only [hlu, StateT.run_bind, StateT.run_get, pure_bind] at h1
                  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h1
                  obtain ⟨⟨⟨av?, st1⟩, s1⟩, hal, h1⟩ := h1
                  have hF1 := hH.aliceRun lts sss u i msg _ sA _ st1 s1 hF hal
                  cases av? <;>
                    (simp only [StateT.run_bind, StateT.run_set, pure_bind] at h1
                     injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                     rcases hflag with rfl | rfl <;> exact hF1)
            · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
              pure_bind] at h1
              cases hlu : stA.env.sessions.lookup (u, i) with
              | none =>
                  simp only [hlu] at h1
                  injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
              | some π =>
                  simp only [hlu] at h1
                  split_ifs at h1
                  · cases hpr : π.proto with
                    | empty | respDone =>
                        simp only [hpr] at h1
                        injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
                    | respAwaiting ssidDH _ htype s hh =>
                        simp only [hpr] at h1
                        split_ifs at h1
                        · simp only [StateT.run_bind, StateT.run_set, pure_bind] at h1
                          injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                          rcases hflag with rfl | rfl <;> exact hF
                        · simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
                          rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h1
                          obtain ⟨⟨⟨bv?, st1⟩, s1⟩, hbob, h1⟩ := h1
                          have hF1 :=
                            hH.bobRun lts sss π ssidDH htype s hh msg _ sA _ st1 s1 hF hbob
                          cases bv? <;>
                            (simp only [StateT.run_bind, StateT.run_set, pure_bind] at h1
                             injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                             rcases hflag with rfl | rfl <;> exact hF1)
                  · injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
          · simp only [fgSimOpImpl, QueryImpl.add_apply] at h1
            exact hH.onCorrLT lts u _ sA _ stM sM (by rcases hflag with rfl | rfl <;> exact hF) h1
          · simp only [fgSimOpImpl, QueryImpl.add_apply] at h1
            exact hH.onCorrSS sss u s sl _ sA _ stM sM
              (by rcases hflag with rfl | rfl <;> exact hF) h1
          · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
            pure_bind] at h1
            cases hlu : stA.env.sessions.lookup (u, i) with
            | none =>
                simp only [hlu] at h1
                injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
            | some π =>
                simp only [hlu] at h1
                split_ifs at h1
                · cases hky : π.key with
                  | none =>
                      simp only [hky] at h1
                      injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
                  | some _ =>
                      simp only [hky, StateT.run_bind, StateT.run_set, pure_bind] at h1
                      injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                      rcases hflag with rfl | rfl <;> exact hF
                · injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
          · simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
            pure_bind] at h1
            by_cases hts : stA.env.testSess.isSome = true
            · rw [ite_eq_left_iff.mpr (fun h => absurd hts h)] at h1
              erw [StateT.run_pure] at h1
              simp only [support_pure, Set.mem_singleton_iff] at h1
              injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hts)] at h1
              cases hlu : stA.env.sessions.lookup (u, i) with
              | none =>
                  simp only [hlu] at h1
                  injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
              | some π =>
                  simp only [hlu] at h1
                  by_cases hacc : π.stexec = .accepted ∧ π.role = .initiator
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hacc h)] at h1
                    cases hky : π.key with
                    | none =>
                        simp only [hky] at h1
                        injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
                    | some _ =>
                        simp only [hky, StateT.run_bind, StateT.run_monadLift, StateT.run_set,
                          StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure,
                          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h1
                        obtain ⟨_, -, h1⟩ := h1
                        injection h1 with h1 _; injection h1 with _ hst; rw [hst]
                        rcases hflag with rfl | rfl <;> exact hF
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hacc)] at h1
                    erw [StateT.run_pure] at h1
                    simp only [support_pure, Set.mem_singleton_iff] at h1
                    injection h1 with h1 _; injection h1 with _ hst; rw [hst]; exact hF
      exact ih r hFM h2

set_option maxHeartbeats 800000 in
-- Nine-step symbolic execution of `reencapA` through `fgSigRedCore`.
/-- Joint signature reduction `fgSigRedCore` achieves advantage `0` on `reencapA` (every
bundle submitted to `init` comes from `create` using pre-signed semi-static keys). -/
private theorem reencapA_sigAdv_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    (fgSigRedCore o prm id reencapA reencapBudget).advantage.toReal = 0 := by
  intro o prm
  unfold SignatureAlg.JointAdversary.advantage SignatureAlg.jointUnforgeableExp
  suffices h0 : Pr{let y ← (do
      let (pk, sk) ← (Protocols.Models.PQXDHGen.UAKE.sigOf o).keygen
      let ((m, σ), signed) ← (simulateQ
        (SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk)
        ((fgSigRedCore o prm id reencapA reencapBudget).main pk)).run []
      let ok ← (Protocols.Models.PQXDHGen.UAKE.sigOf o).verify pk m σ
      pure (ok && decide (m ∉ signed)))}[y = true] = 0 by
    rw [h0, ENNReal.toReal_zero]
  apply prEvent_eq_zero_of_support_false
  intro y hy
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
  obtain ⟨⟨pk, sk⟩, -, ⟨⟨m, σ⟩, signed⟩, hsim, ok, -, rfl⟩ := hy
  suffices hmem : m ∈ signed by simp [hmem]
  set impl := SignatureAlg.jointImpl (Protocols.Models.PQXDHGen.UAKE.sigOf o) o.agree pk sk
  dsimp only [fgSigRedCore] at hsim
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hsim
  obtain ⟨⟨dummy, s1⟩, -, ⟨σf, s2⟩, hsig, hrest⟩ := hsim
  have hm_in_s2 : o.encodeEC dummy.1 ∈ s2 := by
    have hsig' : (σf, s2) ∈ support ((simulateQ impl
        (query (spec := SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))
          (Sum.inr (Sum.inl (o.encodeEC dummy.1))))).run s1) := hsig
    rw [simQ_query] at hsig'
    have hsig'' : (σf, s2) ∈ support
        (((Protocols.Models.PQXDHGen.UAKE.sigOf o).sign pk sk (o.encodeEC dummy.1)) >>=
          fun r => pure (r, o.encodeEC dummy.1 :: s1)) := by
      simpa [impl, SignatureAlg.jointImpl, StateT.run_bind, StateT.run_modify, StateT.run_lift]
        using hsig'
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hsig''
    obtain ⟨_, -, heq⟩ := hsig''
    injection heq with _ hs2
    exact hs2 ▸ List.mem_cons_self
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨vStar, s3⟩, hv, ⟨lts, s4⟩, hl, ⟨⟨sss, initSigned⟩, s5⟩, hs,
    ⟨btest, s6⟩, hb, ⟨⟨_, st⟩, s7⟩, hrun, hfin⟩ := hrest
  have hm_in_s7 : o.encodeEC dummy.1 ∈ s7 :=
    jointImpl_signed_mono o pk sk _ _ _ hrun _
      (jointImpl_signed_mono o pk sk _ _ _ hb _
        (jointImpl_signed_mono o pk sk _ _ _ hs _
          (jointImpl_signed_mono o pk sk _ _ _ hl _
            (jointImpl_signed_mono o pk sk _ _ _ hv _ hm_in_s2))))
  -- Show that if `vStar = 1`, both encodings of `(sss 1 0)` are in `initSigned`.
  have hInitMem : vStar = 1 →
      o.encodeEC (sss 1 0).spk.1 ∈ initSigned ∧ o.encodePQ (sss 1 0).pqspk.1 ∈ initSigned := by
    intro hv1
    subst hv1
    let signFor (u : Fin 2) (m : (fgToyTypes 1024 Bool).Bytes) :
        StateT (List (fgToyTypes 1024 Bool).Bytes)
          (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)))
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig) :=
      if u = 1 then do
        modify (m :: ·)
        liftM (show OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
          (fgToyTypes 1024 Bool).Pub
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)) _ from
          query (spec := SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)) (Sum.inr (Sum.inl m)))
      else liftM (liftM (o.sign (lts u).2 m : ProbComp _) :
        OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
          (fgToyTypes 1024 Bool).Pub
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)) _)
    have hSF : ∀ u m L sA r L' sB,
        ((r, L'), sB) ∈ support ((simulateQ impl ((signFor u m).run L)).run sA) →
        (∀ x ∈ L, x ∈ L') ∧ (u = 1 → m ∈ L') := by
      intro u m L sA r L' sB h
      dsimp only [signFor] at h
      split_ifs at h with hu
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_monadLift, StateT.run_pure,
          pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := h
        injection h with h1 _; injection h1 with _ hL; rw [hL]
        exact ⟨fun x hx => List.mem_cons_of_mem m hx, fun _ => List.mem_cons_self⟩
      · simp only [StateT.run_monadLift, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          StateT.run_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
        obtain ⟨⟨_, _⟩, -, h⟩ := h
        injection h with h1 _; injection h1 with _ hL; rw [hL]
        exact ⟨fun _ hx => hx, fun h' => absurd h' hu⟩
    have hLiftProb : ∀ {α : Type} (c : ProbComp α) (L sA x L' sB),
        ((x, L'), sB) ∈ support ((simulateQ impl
          ((liftM c : StateT (List (fgToyTypes 1024 Bool).Bytes)
            (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
              (fgToyTypes 1024 Bool).Pub
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))) α).run L)).run sA) →
        L' = L := by
      intro α c L sA x L' sB h
      have hRun : ((liftM c : StateT (List (fgToyTypes 1024 Bool).Bytes)
            (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
              (fgToyTypes 1024 Bool).Pub
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))) α).run L) =
          (liftM c : OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)) α) >>=
            fun a => pure (a, L) := by
        change (liftM ((liftM c : StateT (List (fgToyTypes 1024 Bool).Bytes) ProbComp α).run L) :
            OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
              (fgToyTypes 1024 Bool).Pub
              (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))
              (α × List (fgToyTypes 1024 Bool).Bytes)) = _
        rw [StateT.run_monadLift, liftM_bind]
        simp only [liftM_pure, monadLift_self]
      rw [hRun] at h
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := h
      exact (Prod.mk.inj (Prod.mk.inj h).1).2
    have hDraw2 : ∀ {α : Type}
        (f : Fin 2 → StateT (List (fgToyTypes 1024 Bool).Bytes)
          (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))) α)
        (L sA) (v : Fin 2 → α) (L' sB),
        ((v, L'), sB) ∈ support ((simulateQ impl ((drawFinM 2 f).run L)).run sA) →
        ∃ L1 s1', ((v 0, L1), s1') ∈ support ((simulateQ impl ((f 0).run L)).run sA) ∧
          ((v 1, L'), sB) ∈ support ((simulateQ impl ((f 1).run L1)).run s1') := by
      intro α f L sA v L' sB h
      simp only [drawFinM, StateT.run_bind, StateT.run_pure, pure_bind,
        simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at h
      obtain ⟨⟨⟨a0, L1⟩, s1'⟩, ha0, ⟨⟨rest, L2⟩, s2'⟩,
        ⟨⟨⟨a1, L3⟩, s3'⟩, ha1, hrest⟩, hEq⟩ := h
      injection hrest with hrest1 hs2; injection hrest1 with hrestEq hL2
      subst hrestEq hL2 hs2
      injection hEq with hEq1 hsB; injection hEq1 with hv hL'
      subst hv hL' hsB
      exact ⟨L1, s1', ha0, ha1⟩
    have hCell : ∀ u L sA (bt : SSBatch (fgToyTypes 1024 Bool)) L' sB,
        ((bt, L'), sB) ∈ support ((simulateQ impl ((do
          let spk ← liftM (o.ecKeys : ProbComp (EC (fgToyTypes 1024 Bool)))
          let σspk ← signFor u (o.encodeEC spk.1)
          let pqspk ← liftM (o.pqKeys : ProbComp (PQ (fgToyTypes 1024 Bool)))
          let σpq ← signFor u (o.encodePQ pqspk.1)
          pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch (fgToyTypes 1024 Bool))).run L)).run sA) →
        (∀ x ∈ L, x ∈ L') ∧
        (u = 1 → o.encodeEC bt.spk.1 ∈ L' ∧ o.encodePQ bt.pqspk.1 ∈ L') := by
      intro u L sA bt L' sB h
      simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨⟨⟨spk, L1⟩, s1'⟩, h1, ⟨⟨σs, L2⟩, s2'⟩, h2, ⟨⟨pq, L3⟩, s3'⟩, h3,
        ⟨⟨σk, L4⟩, s4'⟩, h4, h5⟩ := h
      have hL1 : L1 = L := hLiftProb _ _ _ _ _ _ h1
      subst hL1
      have hL3 : L3 = L2 := hLiftProb _ _ _ _ _ _ h3
      subst hL3
      obtain ⟨h2m, h2in⟩ := hSF u (o.encodeEC spk.1) _ _ _ _ _ h2
      obtain ⟨h4m, h4in⟩ := hSF u (o.encodePQ pq.1) _ _ _ _ _ h4
      injection h5 with h5 _; injection h5 with hbt hL4; subst hbt hL4
      exact ⟨fun x hx => h4m _ (h2m _ hx), fun hu => ⟨h4m _ (h2in hu), h4in hu⟩⟩
    have hs' : ((sss, initSigned), s5) ∈ support ((simulateQ impl ((drawFinM 2 fun u =>
        drawFinM 2 fun _ => do
          let spk ← liftM (o.ecKeys : ProbComp (EC (fgToyTypes 1024 Bool)))
          let σspk ← signFor u (o.encodeEC spk.1)
          let pqspk ← liftM (o.pqKeys : ProbComp (PQ (fgToyTypes 1024 Bool)))
          let σpq ← signFor u (o.encodePQ pqspk.1)
          pure (⟨spk, σspk, pqspk, σpq⟩ : SSBatch (fgToyTypes 1024 Bool))).run
          [o.encodeEC dummy.1])).run s4) := hs
    obtain ⟨L1, s1', _, hr1⟩ := hDraw2 _ _ _ _ _ _ hs'
    obtain ⟨L10, s10', h10, h11⟩ := hDraw2 _ _ _ _ _ _ hr1
    obtain ⟨_, h10in⟩ := hCell 1 _ _ _ _ _ h10
    obtain ⟨h11m, _⟩ := hCell 1 _ _ _ _ _ h11
    exact ⟨h11m _ (h10in rfl).1, h11m _ (h10in rfl).2⟩
  -- Show `st.capturedForgery = none` across all steps of `reencapA`.
  have hNoForg : st.capturedForgery = none := by
    dsimp only [reencapA] at hrun
    have step : ∀ {β : Type}
        {H : FGSimHooks (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit
          (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)))}
        (op) (k : _ → OracleComp (ToyFGSpec 1024 Bool 2 2) β)
        (stA : FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit) (sA : List _),
        ∀ res, res ∈ support ((simulateQ impl ((simulateQ
          (fgSimOpImpl liftProbSpec prm id H lts sss btest)
          (query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr op) >>= k)).run stA)).run sA) →
        ∃ a stB sB,
          ((a, stB), sB) ∈ support ((simulateQ impl (((fgSimOpImpl liftProbSpec prm id H
            lts sss btest) (Sum.inr op)).run stA)).run sA) ∧
          res ∈ support ((simulateQ impl ((simulateQ
            (fgSimOpImpl liftProbSpec prm id H lts sss btest)
            (k a)).run stB)).run sB) := by
      intro β H op k stA sA res h
      rw [simQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨⟨⟨a, stB⟩, sB⟩, h1, h2⟩ := h
      exact ⟨a, stB, sB, h1, h2⟩
    have hLiftRun : ∀ {α : Type} (c : ProbComp α)
        (stX : FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit),
        ((liftM c : StateT (FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit)
          (OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))) α).run stX) =
          (liftM c : OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
            (fgToyTypes 1024 Bool).Pub
            (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes)) α) >>=
            fun a => pure (a, stX) := by
      intro α c stX
      change (liftM ((liftM c : StateT (FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit)
          ProbComp α).run stX) :
        OracleComp (SignatureAlg.JointSpec (fgToyTypes 1024 Bool).Bytes
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Sig)
          (fgToyTypes 1024 Bool).Pub
          (Ans (fgToyTypes 1024 Bool) (fgToyTypes 1024 Bool).Bytes))
          (α × FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit)) = _
      rw [StateT.run_monadLift, liftM_bind]
      simp only [liftM_pure, monadLift_self]
    -- Steps 1-3: corruptLT 0, corruptSS 1 0 .dh, corruptSS 1 0 .kem
    obtain ⟨_, st1, s1', hq1, hrun1⟩ := step _ _ _ _ _ hrun
    simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq1
    have h1 : st1.capturedForgery = none ∧ st1.signedMsgs = initSigned := by
      split_ifs at hq1 <;>
        (injection hq1 with h1 _; injection h1 with _ hst1; rw [hst1]; exact ⟨rfl, rfl⟩)
    obtain ⟨_, st2, s2', hq2, hrun2⟩ := step _ _ _ _ _ hrun1
    simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq2
    injection hq2 with h2 _; injection h2 with _ hst2; subst hst2
    obtain ⟨_, st3, s3', hq3, hrun3⟩ := step _ _ _ _ _ hrun2
    simp only [fgSimOpImpl, QueryImpl.add_apply, pure_bind] at hq3
    injection hq3 with h3 _; injection h3 with _ hst3; subst hst3
    -- Step 4: create 1 0 (.create 0 0 .reduced)
    obtain ⟨⟨outB0, _⟩, st4, s4', hq4, hrun4⟩ := step _ _ _ _ _ hrun3
    have h4 : st4.capturedForgery = none ∧ st4.signedMsgs = initSigned ∧
        (∀ B0, outB0 = .bundle B0 →
          B0.signed = (sss 1 0).spk.1 ∧ B0.kyber = (sss 1 0).pqspk.1) := by
      simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
        pure_bind] at hq4
      cases hlu : st1.env.sessions.lookup (1, 0) with
      | some _ =>
          simp only [hlu] at hq4
          injection hq4 with h4 _; injection h4 with h4p hst4; injection h4p with ho _
          rw [ho, hst4]
          exact ⟨h1.1, h1.2, fun _ h => by cases h⟩
      | none =>
          simp only [hlu] at hq4
          cases hsig : (sss 1 0).spkSig with
          | error _ =>
              simp only [hsig, StateT.run_bind, StateT.run_modify, pure_bind] at hq4
              injection hq4 with h4 _; injection h4 with h4p hst4; injection h4p with ho _
              rw [ho, hst4]
              exact ⟨h1.1, h1.2, fun _ h => by cases h⟩
          | ok σs =>
              simp only [hsig] at hq4
              cases hpqs : (sss 1 0).pqspkSig with
              | error _ =>
                  simp only [hpqs, StateT.run_bind, StateT.run_get, StateT.run_set,
                    pure_bind] at hq4
                  injection hq4 with h4 _; injection h4 with h4p hst4; injection h4p with ho _
                  rw [ho, hst4]
                  exact ⟨h1.1, h1.2, fun _ h => by cases h⟩
              | ok σk =>
                  simp only [hpqs, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
                    Option.isSome_none,
                    show (AKE.FG.HandshakeType.reduced == .full) = false from rfl,
                    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq4
                  injection hq4 with h4 _; injection h4 with h4p hst4; injection h4p with ho _
                  rw [ho, hst4]
                  refine ⟨h1.1, h1.2, fun B0 hB0 => ?_⟩
                  injection hB0 with hB0; subst hB0
                  simp [fgBundleOf]
    -- Step 5: create 1 1 (.create 0 1 .reduced)
    obtain ⟨⟨outB1, _⟩, st5, s5', hq5, hrun5⟩ := step _ _ _ _ _ hrun4
    have h5 : st5.capturedForgery = none ∧ st5.signedMsgs = initSigned := by
      simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
        pure_bind] at hq5
      cases hlu : st4.env.sessions.lookup (1, 1) with
      | some _ =>
          simp only [hlu] at hq5
          injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
          exact ⟨h4.1, h4.2.1⟩
      | none =>
          simp only [hlu] at hq5
          cases hsig : (sss 1 0).spkSig with
          | error _ =>
              simp only [hsig, StateT.run_bind, StateT.run_modify, pure_bind] at hq5
              injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
              exact ⟨h4.1, h4.2.1⟩
          | ok σs =>
              simp only [hsig] at hq5
              cases hpqs : (sss 1 1).pqspkSig with
              | error _ =>
                  simp only [hpqs, StateT.run_bind, StateT.run_get, StateT.run_set,
                    pure_bind] at hq5
                  injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
                  exact ⟨h4.1, h4.2.1⟩
              | ok σk =>
                  simp only [hpqs, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
                    Option.isSome_none,
                    show (AKE.FG.HandshakeType.reduced == .full) = false from rfl,
                    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hq5
                  injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
                  exact ⟨h4.1, h4.2.1⟩
    cases outB0 with
    | none | wire _ =>
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrun5
        injection hrun5 with hr _; injection hr with _ hst; rw [hst]; exact h5.1
    | bundle B0 =>
        cases outB1 with
        | none | wire _ =>
            simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
              at hrun5
            injection hrun5 with hr _; injection hr with _ hst; rw [hst]; exact h5.1
        | bundle B1 =>
            obtain ⟨hB0S, hB0K⟩ := h4.2.2 B0 rfl
            -- Step 6: init 0 0 (.init ⟨1, B0⟩)
            obtain ⟨⟨outW0, _⟩, st6, s6', hq6, hrun6⟩ := step _ _ _ _ _ hrun5
            have h6 : st6.capturedForgery = none := by
              simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                pure_bind] at hq6
              cases hlu : st5.env.sessions.lookup (0, 0) with
              | some _ =>
                  simp only [hlu] at hq6
                  injection hq6 with h6 _; injection h6 with _ hst6; rw [hst6]; exact h5.1
              | none =>
                  simp only [hlu] at hq6
                  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq6
                  obtain ⟨⟨⟨av?, st6a⟩, s6a⟩, hal, hq6⟩ := hq6
                  have hst6a : st6a.capturedForgery = none := by
                    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hal
                    have hSkip : (decide ((1 : Fin 2) = vStar) && !st5.env.corrLT vStar &&
                        decide (B0.identity = pk)) = true →
                        o.encodeEC B0.signed ∈ st5.signedMsgs ∧
                        o.encodePQ B0.kyber ∈ st5.signedMsgs := by
                      intro hcond
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      obtain ⟨hEC, hPQ⟩ := hInitMem hcond.1.1.symm
                      rw [← hB0S] at hEC; rw [← hB0K] at hPQ; rw [← h5.2] at hEC hPQ
                      exact ⟨hEC, hPQ⟩
                    cases hcond : (decide ((1 : Fin 2) = vStar) && !st5.env.corrLT vStar &&
                        decide (B0.identity = pk)) with
                    | false =>
                        simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                          simulateQ_bind, mem_support_bind_iff] at hal
                        obtain ⟨⟨⟨⟨key, enc⟩, st6a0⟩, _⟩, hal0, hal⟩ := hal
                        simp only [hLiftRun, simulateQ_bind, simulateQ_pure, StateT.run_bind,
                          StateT.run_pure, mem_support_bind_iff, support_pure,
                          Set.mem_singleton_iff] at hal0
                        obtain ⟨⟨_, _⟩, -, hal0⟩ := hal0
                        have hst6a0 : st6a0 = st5 := (Prod.mk.inj (Prod.mk.inj hal0).1).2
                        subst hst6a0
                        dsimp only at hal
                        split_ifs at hal with hu
                        · simp only [StateT.run_bind, StateT.run_monadLift, simulateQ_bind,
                            mem_support_bind_iff] at hal
                          obtain ⟨⟨⟨d1, st6b⟩, _⟩, hd1, hal⟩ := hal
                          simp only [simulateQ_pure, StateT.run_pure, support_pure,
                            Set.mem_singleton_iff] at hd1
                          obtain ⟨⟨_, _⟩, -, hd1⟩ := hd1
                          have hst6b : st6b = st6a0 := (Prod.mk.inj (Prod.mk.inj hd1).1).2
                          subst hst6b
                          dsimp only at hal
                          cases hal' :
                              fgAliceTryWithD1 o prm 0 1 (lts 0) (lts 1).1 B0 key enc d1 <;>
                            (simp only [hal', StateT.run_pure, simulateQ_pure, support_pure,
                              Set.mem_singleton_iff] at hal
                             rw [(Prod.mk.inj (Prod.mk.inj hal).1).2]; exact h5.1)
                        · cases hal' : fgAliceTry o prm 0 1 (lts 0) (lts 1).1 B0 key enc <;>
                            (simp only [hal', StateT.run_pure, simulateQ_pure, support_pure,
                              Set.mem_singleton_iff] at hal
                             rw [(Prod.mk.inj (Prod.mk.inj hal).1).2]; exact h5.1)
                    | true =>
                        obtain ⟨hEC, hPQ⟩ := hSkip hcond
                        simp only [hcond, hEC, hPQ, not_true_eq_false, decide_false, Bool.and_false,
                          Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
                          mem_support_bind_iff] at hal
                        obtain ⟨⟨⟨⟨key, enc⟩, st6a0⟩, _⟩, hal0, hal⟩ := hal
                        simp only [hLiftRun, simulateQ_bind, simulateQ_pure, StateT.run_bind,
                          StateT.run_pure, mem_support_bind_iff, support_pure,
                          Set.mem_singleton_iff] at hal0
                        obtain ⟨⟨_, _⟩, -, hal0⟩ := hal0
                        have hst6a0 : st6a0 = st5 := (Prod.mk.inj (Prod.mk.inj hal0).1).2
                        subst hst6a0
                        dsimp only at hal
                        split_ifs at hal with hu
                        · simp only [StateT.run_bind, StateT.run_monadLift, simulateQ_bind,
                            mem_support_bind_iff] at hal
                          obtain ⟨⟨⟨d1, st6b⟩, _⟩, hd1, hal⟩ := hal
                          simp only [simulateQ_pure, StateT.run_pure, support_pure,
                            Set.mem_singleton_iff] at hd1
                          obtain ⟨⟨_, _⟩, -, hd1⟩ := hd1
                          have hst6b : st6b = st6a0 := (Prod.mk.inj (Prod.mk.inj hd1).1).2
                          subst hst6b
                          dsimp only at hal
                          cases hal' :
                              fgAliceTryWithD1 o prm 0 1 (lts 0) (lts 1).1 B0 key enc d1 <;>
                            (simp only [hal', StateT.run_pure, simulateQ_pure, support_pure,
                              Set.mem_singleton_iff] at hal
                             rw [(Prod.mk.inj (Prod.mk.inj hal).1).2]; exact h5.1)
                        · cases hal' : fgAliceTry o prm 0 1 (lts 0) (lts 1).1 B0 key enc <;>
                            (simp only [hal', StateT.run_pure, simulateQ_pure, support_pure,
                              Set.mem_singleton_iff] at hal
                             rw [(Prod.mk.inj (Prod.mk.inj hal).1).2]; exact h5.1)
                  cases av? <;>
                    (simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind] at hq6
                     injection hq6 with h6 _; injection h6 with _ hst6; rw [hst6]; exact hst6a)
            cases outW0 with
            | none | bundle _ =>
                simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
                  at hrun6
                injection hrun6 with hr _; injection hr with _ hst; rw [hst]; exact h6
            | wire w0 =>
                cases hpay : w0.payload with
                | none =>
                    simp only [hpay, simulateQ_pure, StateT.run_pure, support_pure,
                      Set.mem_singleton_iff] at hrun6
                    injection hrun6 with hr _; injection hr with _ hst; rw [hst]; exact h6
                | some pay =>
                    rcases pay with ⟨_, _, _, ss⟩
                    simp only [hpay] at hrun6
                    -- Step 7: deliver 1 1 (never touches `capturedForgery`)
                    obtain ⟨_, st7, s7', hq7, hrun7⟩ := step _ _ _ _ _ hrun6
                    have h7 : st7.capturedForgery = none := by
                      simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                        pure_bind] at hq7
                      cases hlu : st6.env.sessions.lookup (1, 1) with
                      | none =>
                          simp only [hlu] at hq7
                          injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]; exact h6
                      | some π =>
                          simp only [hlu] at hq7
                          by_cases hrun7 : π.role = .responder ∧ π.stexec = .running
                          · rw [ite_eq_left_iff.mpr (fun h => absurd hrun7 h)] at hq7
                            cases hpr : π.proto with
                            | empty | respDone =>
                                simp only [hpr] at hq7
                                injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                                exact h6
                            | respAwaiting ssidDH _ htype s _ =>
                                simp only [hpr] at hq7
                                by_cases hmis : (w0.oneId.isSome != s.opk.isSome) = true
                                · rw [ite_eq_left_iff.mpr (fun h => absurd hmis h)] at hq7
                                  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq7
                                  injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                                  exact h6
                                · rw [ite_eq_right_iff.mpr (fun h => absurd h hmis)] at hq7
                                  cases hbf : fgBobPrefix o prm π.oid 0 (lts 0).1 (lts π.oid)
                                      (sss π.oid ssidDH).spk s
                                      { version := w0.version, oneId := w0.oneId,
                                        signedId := w0.signedId,
                                        payload := some (B1.kyber, B1.kyber, true, ss),
                                        base := w0.base, identity := w0.identity,
                                        tail := w0.tail } with
                                  | error _ =>
                                      simp only [hbf, StateT.run_bind, StateT.run_get,
                                        StateT.run_set, pure_bind] at hq7
                                      injection hq7 with h7 _; injection h7 with _ hst7
                                      rw [hst7]; exact h6
                                  | ok optP =>
                                      simp only [hbf] at hq7
                                      cases optP with
                                      | none =>
                                          simp only [StateT.run_bind, StateT.run_get,
                                            StateT.run_set, pure_bind] at hq7
                                          injection hq7 with h7 _; injection h7 with _ hst7
                                          rw [hst7]; exact h6
                                      | some p =>
                                          rw [StateT.run_bind, simulateQ_bind, StateT.run_bind,
                                            mem_support_bind_iff] at hq7
                                          obtain ⟨⟨⟨bv?, st7a⟩, s7a⟩, hbob, hq7⟩ := hq7
                                          have hst7a : st7a = st6 := by
                                            split_ifs at hbob
                                            · simp only [StateT.run_bind, StateT.run_monadLift,
                                                simulateQ_bind, mem_support_bind_iff] at hbob
                                              obtain ⟨⟨⟨d2, st7b⟩, _⟩, hd2, hbob⟩ := hbob
                                              simp only [simulateQ_pure, StateT.run_pure,
                                                support_pure, Set.mem_singleton_iff] at hd2
                                              obtain ⟨⟨_, _⟩, -, hd2⟩ := hd2
                                              have hst7b : st7b = st6 :=
                                                (Prod.mk.inj (Prod.mk.inj hd2).1).2
                                              subst hst7b
                                              dsimp only at hbob
                                              cases hbc : fgBobCoreWith o p d2 <;>
                                                (simp only [hbc, StateT.run_pure, simulateQ_pure,
                                                  support_pure, Set.mem_singleton_iff] at hbob
                                                 exact (Prod.mk.inj (Prod.mk.inj hbob).1).2)
                                            · cases hbc : fgBobCoreWith o p
                                                  (o.agree p.identity.2 p.base) <;>
                                                (simp only [hbc, StateT.run_pure, simulateQ_pure,
                                                  support_pure, Set.mem_singleton_iff] at hbob
                                                 exact (Prod.mk.inj (Prod.mk.inj hbob).1).2)
                                          subst hst7a
                                          cases bv? <;>
                                            (simp only [StateT.run_bind, StateT.run_get,
                                              StateT.run_set, pure_bind] at hq7
                                             injection hq7 with h7 _; injection h7 with _ hst7
                                             rw [hst7]; exact h6)
                          · rw [ite_eq_right_iff.mpr (fun h => absurd h hrun7)] at hq7
                            erw [StateT.run_pure] at hq7
                            simp only [support_pure, Set.mem_singleton_iff] at hq7
                            injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]; exact h6
                    -- Step 8: revealSessKey 1 1
                    obtain ⟨_, st8, s8', hq8, hrun8⟩ := step _ _ _ _ _ hrun7
                    have h8 : st8.capturedForgery = none := by
                      simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                        pure_bind] at hq8
                      cases hlu : st7.env.sessions.lookup (1, 1) with
                      | none =>
                          simp only [hlu] at hq8
                          injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]; exact h7
                      | some π =>
                          simp only [hlu] at hq8
                          split_ifs at hq8
                          · cases hky : π.key <;>
                              (simp only [hky, StateT.run_bind, StateT.run_set, pure_bind] at hq8
                               injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]
                               exact h7)
                          · injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]; exact h7
                    -- Step 9: test 0 0
                    obtain ⟨_, st9, s9', hq9, hrun9⟩ := step _ _ _ _ _ hrun8
                    have h9 : st9.capturedForgery = none := by
                      simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                        pure_bind] at hq9
                      by_cases hts : st8.env.testSess.isSome = true
                      · rw [ite_eq_left_iff.mpr (fun h => absurd hts h)] at hq9
                        erw [StateT.run_pure] at hq9
                        simp only [support_pure, Set.mem_singleton_iff] at hq9
                        injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]; exact h8
                      · rw [ite_eq_right_iff.mpr (fun h => absurd h hts)] at hq9
                        cases hlu : st8.env.sessions.lookup (0, 0) with
                        | none =>
                            simp only [hlu] at hq9
                            injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]; exact h8
                        | some π =>
                            simp only [hlu] at hq9
                            by_cases hacc : π.stexec = .accepted ∧ π.role = .initiator
                            · rw [ite_eq_left_iff.mpr (fun h => absurd hacc h)] at hq9
                              cases hky : π.key with
                              | none =>
                                  simp only [hky] at hq9
                                  injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                                  exact h8
                              | some k0 =>
                                  simp only [hky, StateT.run_bind, StateT.run_monadLift,
                                    StateT.run_set, StateT.run_pure, pure_bind, simulateQ_bind,
                                    simulateQ_pure, mem_support_bind_iff, support_pure,
                                    Set.mem_singleton_iff] at hq9
                                  obtain ⟨_, -, hq9⟩ := hq9
                                  injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                                  exact h8
                            · rw [ite_eq_right_iff.mpr (fun h => absurd h hacc)] at hq9
                              erw [StateT.run_pure] at hq9
                              simp only [support_pure, Set.mem_singleton_iff] at hq9
                              injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                              exact h8
                    simp only [simulateQ_pure, StateT.run_pure, support_pure,
                      Set.mem_singleton_iff] at hrun9
                    injection hrun9 with hr _; injection hr with _ hst; rw [hst]; exact h9
  rw [hNoForg] at hfin
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  injection hfin with hpair hs7; injection hpair with hm _; subst hm hs7
  exact hm_in_s7

/-- Predicate asserting that a `StateT (FGSimState ...)` computation never modifies `st.env`. -/
private def HookPreservesEnv {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (comp : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α) : Prop :=
  ∀ st s₀ x st' s',
    ((x, st'), s') ∈ support ((simulateQ impl (comp.run st)).run s₀) → st'.env = st.env

private theorem hookPreservesEnv_pure {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp)) (a : α) :
    HookPreservesEnv (t := t) (DHNorm := DHNorm) (n_p := n_p) (n_ss := n_ss) (η := η)
      impl (pure a) := by
  intro st s₀ x st' s' h
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; exact congrArg FGSimState.env h2

private theorem hookPreservesEnv_get {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp)) :
    HookPreservesEnv (t := t) (DHNorm := DHNorm) (n_p := n_p) (n_ss := n_ss) (η := η)
      impl get := by
  intro st s₀ x st' s' h
  simp only [StateT.run_get, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; exact congrArg FGSimState.env h2

private theorem hookPreservesEnv_modify {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (f : FGSimState t DHNorm n_p n_ss η → FGSimState t DHNorm n_p n_ss η)
    (hf : ∀ st, (f st).env = st.env) :
    HookPreservesEnv impl (modify f) := by
  intro st s₀ x st' s' h
  simp only [StateT.run_modify, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at h
  injection h with h1 _; injection h1 with _ h2; rw [h2, hf]

private theorem hookPreservesEnv_liftM {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    (c : OracleComp spec α) :
    HookPreservesEnv (t := t) (DHNorm := DHNorm) (n_p := n_p) (n_ss := n_ss) (η := η)
      impl (liftM c) := by
  intro st s₀ x st' s' h
  simp only [StateT.run_monadLift, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  injection h with h1 _; injection h1 with _ h2; exact congrArg FGSimState.env h2

private theorem hookPreservesEnv_bind {ι : Type} {spec : OracleSpec ι} {σ α β DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    {c : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α}
    {k : α → StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) β}
    (hc : HookPreservesEnv impl c) (hk : ∀ a, HookPreservesEnv impl (k a)) :
    HookPreservesEnv impl (c >>= k) := by
  intro st s₀ x st' s' h
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at h
  obtain ⟨⟨⟨a, st₁⟩, s₁⟩, h1, h2⟩ := h
  exact (hk a st₁ s₁ x st' s' h2).trans (hc st s₀ a st₁ s₁ h1)

private theorem hookPreservesEnv_liftProb {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp))
    (c : ProbComp α) :
    HookPreservesEnv (t := t) (DHNorm := DHNorm) (n_p := n_p) (n_ss := n_ss) (η := η)
      impl (liftM c) := by
  intro st s₀ x st' s' h
  have hRun : ((liftM c : StateT (FGSimState t DHNorm n_p n_ss η)
        (OracleComp (unifSpec + spec)) α).run st) =
      (liftM c : OracleComp (unifSpec + spec) α) >>= fun a => pure (a, st) := by
    change (liftM ((liftM c : StateT (FGSimState t DHNorm n_p n_ss η) ProbComp α).run st) :
        OracleComp (unifSpec + spec) (α × FGSimState t DHNorm n_p n_ss η)) = _
    rw [StateT.run_monadLift, liftM_bind]
    simp only [liftM_pure, monadLift_self]
  rw [hRun] at h
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  injection h with h1 _; injection h1 with _ h2; exact congrArg FGSimState.env h2

private theorem hookPreservesEnv_ite {ι : Type} {spec : OracleSpec ι} {σ α DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ} (impl : QueryImpl spec (StateT σ ProbComp))
    {c : Prop} [Decidable c]
    {a b : StateT (FGSimState t DHNorm n_p n_ss η) (OracleComp spec) α}
    (ha : HookPreservesEnv impl a) (hb : HookPreservesEnv impl b) :
    HookPreservesEnv impl (if c then a else b) := by
  split_ifs <;> assumption

/-- All five hooks of an `FGSimHooks` preserve `st.env`. -/
private structure HooksPreserveEnv {ι : Type} {spec : OracleSpec ι} {σ DHNorm η : Type}
    {t : Types} {n_p n_ss : ℕ}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (H : FGSimHooks t DHNorm n_p n_ss η (OracleComp spec)) : Prop where
  openResp : ∀ lts sss u s1 s2 ht, HookPreservesEnv impl (H.openResp lts sss u s1 s2 ht)
  aliceRun : ∀ lts sss u i msg, HookPreservesEnv impl (H.aliceRun lts sss u i msg)
  bobRun : ∀ lts sss π s1 ht s h msg, HookPreservesEnv impl (H.bobRun lts sss π s1 ht s h msg)
  onCorrLT : ∀ lts u, HookPreservesEnv impl (H.onCorrLT lts u)
  onCorrSS : ∀ sss u s slot, HookPreservesEnv impl (H.onCorrSS sss u s slot)

set_option maxHeartbeats 800000 in
-- Nine-step symbolic execution of `reencapA` over generic environment-preserving `FGSimHooks`.
/-- Generic environment postcondition for `reencapA` under ANY `FGSimHooks` whose hooks do not
mutate `st.env`: whenever `st.env.testSess = some id` and `st.env.sessions.lookup id = some π`,
necessarily `id = (0, 0)`, `π.oid = 0`, `π.role = .initiator`, `π.type = .reduced`,
`st.env.corrLT 0 = true`, and `corrSSDH st.env spk` holds for `π`'s `spk`.
This discharges all 10 distinguishing reductions of Cases A, C, D, E, and F at once. -/
private theorem reencapA_fgSim_env {ι : Type} {spec : OracleSpec ι} {σ η : Type}
    {impl : QueryImpl (unifSpec + spec) (StateT σ ProbComp)}
    {H : FGSimHooks (fgToyTypes 1024 Bool) (Fin 1024) 2 2 η (OracleComp (unifSpec + spec))}
    {lts : Fin 2 → EC (fgToyTypes 1024 Bool)}
    {sss : Fin 2 → Fin 2 → SSBatch (fgToyTypes 1024 Bool)}
    {btest : Bool} {b' : Bool}
    {st : FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 η} {s₀ s' : σ}
    (hrun : ((b', st), s') ∈ support ((simulateQ impl
      (runFGSim liftProbSpec (fgToyPrm 1024 2) id H lts sss btest reencapA)).run s₀))
    (hH : HooksPreserveEnv impl H) :
    ∀ id π, st.env.testSess = some id → st.env.sessions.lookup id = some π →
      id = (0, 0) ∧ π.oid = 0 ∧ π.role = .initiator ∧ π.type = .reduced ∧
      st.env.corrLT 0 = true ∧
      ∃ spk, π.sspks.map Prod.fst = some spk ∧ corrSSDH st.env spk := by
  unfold runFGSim at hrun
  dsimp only [reencapA] at hrun
  have step : ∀ {β : Type} (op) (k : _ → OracleComp (ToyFGSpec 1024 Bool 2 2) β)
      (stA : FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 η) (sA : σ),
      ∀ res, res ∈ support ((simulateQ impl ((simulateQ
        (fgSimOpImpl liftProbSpec (fgToyPrm 1024 2) id H lts sss btest)
        (query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr op) >>= k)).run stA)).run sA) →
      ∃ a stB sB,
        ((a, stB), sB) ∈ support ((simulateQ impl (((fgSimOpImpl liftProbSpec
          (fgToyPrm 1024 2) id H lts sss btest) (Sum.inr op)).run stA)).run sA) ∧
        res ∈ support ((simulateQ impl ((simulateQ
          (fgSimOpImpl liftProbSpec (fgToyPrm 1024 2) id H lts sss btest)
          (k a)).run stB)).run sB) := by
    intro β op k stA sA res h
    rw [simQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨⟨a, stB⟩, sB⟩, h1, h2⟩ := h
    exact ⟨a, stB, sB, h1, h2⟩
  -- Step 1: corruptLT 0
  obtain ⟨_, st1, s1, hq1, hrun1⟩ := step _ _ _ _ _ hrun
  have he1 : st1.env.corrLT 0 = true ∧ st1.env.corrSS = (fun _ _ _ => false) ∧
      st1.env.sspk = (fun u s => (sss u s).pub) ∧ st1.env.sessions = [] ∧
      st1.env.testSess = none := by
    simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init] at hq1
    have h := hH.onCorrLT lts 0 _ s₀ _ st1 s1 hq1
    rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- Step 2: corruptSS 1 0 .dh
  obtain ⟨_, st2, s2, hq2, hrun2⟩ := step _ _ _ _ _ hrun1
  have he2 : st2.env.corrLT 0 = true ∧ st2.env.corrSS 1 0 .dh = true ∧
      st2.env.sspk = (fun u s => (sss u s).pub) ∧ st2.env.sessions = [] ∧
      st2.env.testSess = none := by
    simp only [fgSimOpImpl, QueryImpl.add_apply] at hq2
    have h := hH.onCorrSS sss 1 0 .dh _ s1 _ st2 s2 hq2
    rw [h]; exact ⟨he1.1, rfl, he1.2.2.1, he1.2.2.2.1, he1.2.2.2.2⟩
  -- Step 3: corruptSS 1 0 .kem
  obtain ⟨_, st3, s3, hq3, hrun3⟩ := step _ _ _ _ _ hrun2
  have he3 : st3.env.corrLT 0 = true ∧ st3.env.corrSS 1 0 .dh = true ∧
      st3.env.sspk = (fun u s => (sss u s).pub) ∧ st3.env.sessions = [] ∧
      st3.env.testSess = none := by
    simp only [fgSimOpImpl, QueryImpl.add_apply] at hq3
    have h := hH.onCorrSS sss 1 0 .kem _ s2 _ st3 s3 hq3
    rw [h]; refine ⟨he2.1, ?_, he2.2.2.1, he2.2.2.2.1, he2.2.2.2.2⟩
    simpa using he2.2.1
  -- Step 4: create 1 0 (.create 0 0 .reduced)
  obtain ⟨⟨outB0, _⟩, st4, s4, hq4, hrun4⟩ := step _ _ _ _ _ hrun3
  have he4 : st4.env.corrLT 0 = true ∧ st4.env.corrSS 1 0 .dh = true ∧
      st4.env.sspk = (fun u s => (sss u s).pub) ∧ st4.env.sessions.lookup (0, 0) = none ∧
      st4.env.testSess = none ∧
      (∀ B0, outB0 = .bundle B0 → B0.one = none ∧ B0.signed = (sss 1 0).spk.1) := by
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind,
      he3.2.2.2.1, List.lookup] at hq4
    cases hsig : (sss 1 0).spkSig with
    | error _ =>
        simp only [hsig, StateT.run_bind, StateT.run_modify, pure_bind] at hq4
        injection hq4 with h4 _; injection h4 with hpair hst4; injection hpair with ho _
        rw [ho, hst4]
        refine ⟨he3.1, he3.2.1, he3.2.2.1, ?_, he3.2.2.2.2, fun _ h => by cases h⟩
        rw [he3.2.2.2.1]; rfl
    | ok σs =>
        simp only [hsig, StateT.run_bind, StateT.run_get, pure_bind] at hq4
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq4
        obtain ⟨⟨⟨r?, st4a⟩, s4a⟩, hopen, hq4⟩ := hq4
        have hEnv4a : st4a.env = st3.env := hH.openResp lts sss 1 0 0 .reduced _ s3 _ st4a s4a hopen
        cases r? with
        | none =>
            simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq4
            injection hq4 with h4 _; injection h4 with hpair hst4; injection hpair with ho _
            rw [ho, hst4]
            refine ⟨hEnv4a ▸ he3.1, hEnv4a ▸ he3.2.1, hEnv4a ▸ he3.2.2.1, ?_,
              hEnv4a ▸ he3.2.2.2.2, fun _ h => by cases h⟩
            rw [hEnv4a, he3.2.2.2.1]; rfl
        | some sh =>
            rcases sh with ⟨s, h⟩
            dsimp only at hq4
            split_ifs at hq4 with hmis
            · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq4
              injection hq4 with h4 _; injection h4 with hpair hst4; injection hpair with ho _
              rw [ho, hst4]
              refine ⟨hEnv4a ▸ he3.1, hEnv4a ▸ he3.2.1, hEnv4a ▸ he3.2.2.1, ?_,
                hEnv4a ▸ he3.2.2.2.2, fun _ h => by cases h⟩
              rw [hEnv4a, he3.2.2.2.1]; rfl
            · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq4
              injection hq4 with h4 _; injection h4 with hpair hst4; injection hpair with ho _
              rw [ho, hst4]
              refine ⟨hEnv4a ▸ he3.1, hEnv4a ▸ he3.2.1, hEnv4a ▸ he3.2.2.1, ?_,
                hEnv4a ▸ he3.2.2.2.2, fun B0 hB0 => ?_⟩
              · rw [hEnv4a, he3.2.2.2.1]; rfl
              · injection hB0 with hB0; subst hB0
                have hsOpk : s.opk = none := by
                  cases hso : s.opk with
                  | none => rfl
                  | some _ => simp [hso] at hmis
                simp [fgBundleOf, hsOpk]
  -- Step 5: create 1 1 (.create 0 1 .reduced)
  obtain ⟨⟨outB1, _⟩, st5, s5, hq5, hrun5⟩ := step _ _ _ _ _ hrun4
  have he5 : st5.env.corrLT 0 = true ∧ st5.env.corrSS 1 0 .dh = true ∧
      st5.env.sspk = (fun u s => (sss u s).pub) ∧ st5.env.sessions.lookup (0, 0) = none ∧
      st5.env.testSess = none := by
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind] at hq5
    cases hlu : st4.env.sessions.lookup (1, 1) with
    | some _ =>
        simp only [hlu] at hq5
        injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
        exact ⟨he4.1, he4.2.1, he4.2.2.1, he4.2.2.2.1, he4.2.2.2.2.1⟩
    | none =>
        simp only [hlu] at hq5
        cases hsig : (sss 1 0).spkSig with
        | error _ =>
            simp only [hsig, StateT.run_bind, StateT.run_modify, pure_bind] at hq5
            injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
            refine ⟨he4.1, he4.2.1, he4.2.2.1, ?_, he4.2.2.2.2.1⟩
            rw [lookup_upsertSession_ne _ _ _ _ (by decide), he4.2.2.2.1]
        | ok σs =>
            simp only [hsig, StateT.run_bind, StateT.run_get, pure_bind] at hq5
            rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq5
            obtain ⟨⟨⟨r?, st5a⟩, s5a⟩, hopen, hq5⟩ := hq5
            have hEnv5a : st5a.env = st4.env :=
              hH.openResp lts sss 1 0 1 .reduced _ s4 _ st5a s5a hopen
            cases r? with
            | none =>
                simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq5
                injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
                refine ⟨hEnv5a ▸ he4.1, hEnv5a ▸ he4.2.1, hEnv5a ▸ he4.2.2.1, ?_,
                  hEnv5a ▸ he4.2.2.2.2.1⟩
                rw [lookup_upsertSession_ne _ _ _ _ (by decide), hEnv5a, he4.2.2.2.1]
            | some sh =>
                rcases sh with ⟨s, h⟩
                dsimp only at hq5
                split_ifs at hq5 <;>
                  (simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq5
                   injection hq5 with h5 _; injection h5 with _ hst5; rw [hst5]
                   refine ⟨hEnv5a ▸ he4.1, hEnv5a ▸ he4.2.1, hEnv5a ▸ he4.2.2.1, ?_,
                     hEnv5a ▸ he4.2.2.2.2.1⟩
                   rw [lookup_upsertSession_ne _ _ _ _ (by decide), hEnv5a, he4.2.2.2.1])
  cases outB0 with
  | none | wire _ =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrun5
      injection hrun5 with hr _; injection hr with _ hst; rw [hst]
      intro id π hts; rw [he5.2.2.2.2] at hts; cases hts
  | bundle B0 =>
      cases outB1 with
      | none | wire _ =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrun5
          injection hrun5 with hr _; injection hr with _ hst; rw [hst]
          intro id π hts; rw [he5.2.2.2.2] at hts; cases hts
      | bundle B1 =>
          obtain ⟨hB0One, hB0Signed⟩ := he4.2.2.2.2.2 B0 rfl
          -- Step 6: init 0 0 (.init ⟨1, B0⟩)
          obtain ⟨⟨outW0, _⟩, st6, s6, hq6, hrun6⟩ := step _ _ _ _ _ hrun5
          have he6 : st6.env.corrLT 0 = true ∧ st6.env.corrSS 1 0 .dh = true ∧
              st6.env.sspk = (fun u s => (sss u s).pub) ∧ st6.env.testSess = none ∧
              (∀ w0, outW0 = .wire w0 → ∃ πA,
                st6.env.sessions.lookup (0, 0) = some πA ∧
                πA.oid = 0 ∧ πA.role = .initiator ∧ πA.type = .reduced ∧
                πA.sspks.map Prod.fst = some (sss 1 0).spk.1) := by
            simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, pure_bind,
              he5.2.2.2.1] at hq6
            rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq6
            obtain ⟨⟨⟨av?, st6a⟩, s6a⟩, halice, hq6⟩ := hq6
            have hEnv6a : st6a.env = st5.env :=
              hH.aliceRun lts sss 0 0 ⟨1, B0⟩ _ s5 _ st6a s6a halice
            cases av? with
            | none =>
                simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq6
                injection hq6 with h6 _; injection h6 with hpair hst6; injection hpair with ho _
                rw [ho, hst6]
                exact ⟨hEnv6a ▸ he5.1, hEnv6a ▸ he5.2.1, hEnv6a ▸ he5.2.2.1,
                  hEnv6a ▸ he5.2.2.2.2, fun _ h => by cases h⟩
            | some av =>
                simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq6
                injection hq6 with h6 _; injection h6 with hpair hst6; injection hpair with ho _
                rw [ho, hst6]
                refine ⟨hEnv6a ▸ he5.1, hEnv6a ▸ he5.2.1, hEnv6a ▸ he5.2.2.1,
                  hEnv6a ▸ he5.2.2.2.2, fun w0 _ => ?_⟩
                refine ⟨_, lookup_upsertSession_self _ (0, 0) _, ?_, ?_, ?_, ?_⟩ <;>
                  simp [AKE.FG.sanitizeNewSession, hB0One, hB0Signed]
          cases outW0 with
          | none | bundle _ =>
              simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
                at hrun6
              injection hrun6 with hr _; injection hr with _ hst; rw [hst]
              intro id π hts; rw [he6.2.2.2.1] at hts; cases hts
          | wire w0 =>
              obtain ⟨πA, hluA6, hAoid, hArole, hAtype, hAspk⟩ := he6.2.2.2.2 w0 rfl
              cases hpay : w0.payload with
              | none =>
                  simp only [hpay, simulateQ_pure, StateT.run_pure, support_pure,
                    Set.mem_singleton_iff] at hrun6
                  injection hrun6 with hr _; injection hr with _ hst; rw [hst]
                  intro id π hts; rw [he6.2.2.2.1] at hts; cases hts
              | some pay =>
                  rcases pay with ⟨_, _, _, ss⟩
                  simp only [hpay] at hrun6
                  -- Step 7: deliver 1 1
                  obtain ⟨_, st7, s7, hq7, hrun7⟩ := step _ _ _ _ _ hrun6
                  have he7 : st7.env.corrLT 0 = true ∧ st7.env.corrSS 1 0 .dh = true ∧
                      st7.env.sspk = (fun u s => (sss u s).pub) ∧ st7.env.testSess = none ∧
                      st7.env.sessions.lookup (0, 0) = some πA := by
                    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                      pure_bind] at hq7
                    cases hlu : st6.env.sessions.lookup (1, 1) with
                    | none =>
                        simp only [hlu] at hq7
                        injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                        exact ⟨he6.1, he6.2.1, he6.2.2.1, he6.2.2.2.1, hluA6⟩
                    | some π =>
                        simp only [hlu] at hq7
                        split_ifs at hq7
                        · cases hpr : π.proto with
                          | empty | respDone =>
                              simp only [hpr] at hq7
                              injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                              exact ⟨he6.1, he6.2.1, he6.2.2.1, he6.2.2.2.1, hluA6⟩
                          | respAwaiting ssidDH _ htype s h =>
                              simp only [hpr] at hq7
                              split_ifs at hq7
                              · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq7
                                injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                                refine ⟨he6.1, he6.2.1, he6.2.2.1, he6.2.2.2.1, ?_⟩
                                rw [lookup_upsertSession_ne _ _ _ _ (by decide), hluA6]
                              · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq7
                                rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq7
                                obtain ⟨⟨⟨bv?, st7a⟩, s7a⟩, hbob, hq7⟩ := hq7
                                have hEnv7a : st7a.env = st6.env :=
                                  hH.bobRun lts sss π ssidDH htype s h _ _ s6 _ st7a s7a hbob
                                cases bv? <;>
                                  (simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq7
                                   injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                                   refine ⟨hEnv7a ▸ he6.1, hEnv7a ▸ he6.2.1, hEnv7a ▸ he6.2.2.1,
                                     hEnv7a ▸ he6.2.2.2.1, ?_⟩
                                   rw [lookup_upsertSession_ne _ _ _ _ (by decide), hEnv7a, hluA6])
                        · injection hq7 with h7 _; injection h7 with _ hst7; rw [hst7]
                          exact ⟨he6.1, he6.2.1, he6.2.2.1, he6.2.2.2.1, hluA6⟩
                  -- Step 8: revealSessKey 1 1
                  obtain ⟨_, st8, s8, hq8, hrun8⟩ := step _ _ _ _ _ hrun7
                  have he8 : st8.env.corrLT 0 = true ∧ st8.env.corrSS 1 0 .dh = true ∧
                      st8.env.sspk = (fun u s => (sss u s).pub) ∧ st8.env.testSess = none ∧
                      st8.env.sessions.lookup (0, 0) = some πA := by
                    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                      pure_bind] at hq8
                    cases hlu : st7.env.sessions.lookup (1, 1) with
                    | none =>
                        simp only [hlu] at hq8
                        injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]; exact he7
                    | some π =>
                        simp only [hlu] at hq8
                        split_ifs at hq8
                        · cases hky : π.key with
                          | none =>
                              simp only [hky] at hq8
                              injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]
                              exact he7
                          | some k =>
                              simp only [hky, StateT.run_bind, StateT.run_set, pure_bind] at hq8
                              injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]
                              refine ⟨he7.1, he7.2.1, he7.2.2.1, he7.2.2.2.1, ?_⟩
                              rw [lookup_upsertSession_ne _ _ _ _ (by decide), he7.2.2.2.2]
                        · injection hq8 with h8 _; injection h8 with _ hst8; rw [hst8]; exact he7
                  -- Step 9: test 0 0
                  obtain ⟨_, st9, s9, hq9, hrun9⟩ := step _ _ _ _ _ hrun8
                  simp only [simulateQ_pure, StateT.run_pure, support_pure,
                    Set.mem_singleton_iff] at hrun9
                  injection hrun9 with hr _; injection hr with _ hst; rw [hst]
                  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
                    pure_bind, he8.2.2.2.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    he8.2.2.2.2] at hq9
                  by_cases hacc : πA.stexec = .accepted ∧ πA.role = .initiator
                  · rw [ite_eq_left_iff.mpr (fun h => absurd hacc h)] at hq9
                    cases hky : πA.key with
                    | none =>
                        simp only [hky] at hq9
                        injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                        intro id π hts; rw [he8.2.2.2.1] at hts; cases hts
                    | some k0 =>
                        simp only [hky, StateT.run_bind, StateT.run_monadLift, StateT.run_set,
                          StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure,
                          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq9
                        obtain ⟨_, -, hq9⟩ := hq9
                        injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                        intro id π hts hlu
                        injection hts with hid; subst hid
                        rw [he8.2.2.2.2, Option.some.injEq] at hlu; subst hlu
                        exact ⟨rfl, hAoid, hArole, hAtype, he8.1, (sss 1 0).spk.1, hAspk,
                          ⟨1, 0, by rw [he8.2.2.1]; rfl, he8.2.1⟩⟩
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hacc)] at hq9
                    erw [StateT.run_pure] at hq9
                    simp only [support_pure, Set.mem_singleton_iff] at hq9
                    injection hq9 with h9 _; injection h9 with _ hst9; rw [hst9]
                    intro id π hts; rw [he8.2.2.2.1] at hts; cases hts

private theorem fgDistOutput_false_of_casePred_false {t : Types} {DHNorm η : Type} {n_p n_ss : ℕ}
    [DecidableEq t.Key] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq DHNorm]
    (clean : AKE.FG.Clean (Fin n_p) (FGEnv t DHNorm n_p n_ss η) (FGSession t DHNorm n_p n_ss η))
    (casePred : FGEnv t DHNorm n_p n_ss η → Fin n_p × ℕ → FGSession t DHNorm n_p n_ss η → Prop)
    (b' : Bool) (st : FGSimState t DHNorm n_p n_ss η)
    (h : ∀ id π, st.env.testSess = some id → st.env.sessions.lookup id = some π →
      ¬ casePred st.env id π) :
    fgDistOutput clean casePred b' st = false := by
  unfold fgDistOutput
  by_cases h1 : (st.chalUsed && !st.nonPartnerRefused && !st.aborted) = true
  · simp only [h1, ↓reduceIte]
    cases hcs : st.chalSessId with
    | none => rfl
    | some id =>
        by_cases hts : st.env.testSess = some id
        · simp only [hts, ↓reduceIte]
          cases hlu : st.env.sessions.lookup id with
          | none => rfl
          | some π =>
              have hnc := h id π hts hlu
              simp [hnc]
        · simp [hts]
  · simp [h1]

private theorem reencapA_odh2_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    genODH2Advantage true fgToyGood (fgOdh2Red_LTSS o prm id reencapA reencapBudget) = 0 := by
  intro o prm
  apply genODH2Advantage_zero_of_false
  intro a b real x hx
  dsimp only [fgOdh2Red_LTSS] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ reencapBudget.initSends = 0) by decide,
    ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
              simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
                simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                  mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
                obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
                have hEnv := reencapA_fgSim_env hrun (by
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
                    repeat (first
                      | with_reducible exact hookPreservesEnv_pure _ _
                      | with_reducible exact hookPreservesEnv_get _
                      | with_reducible exact hookPreservesEnv_liftM _ _
                      | with_reducible exact hookPreservesEnv_liftProb _ _
                      | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                      | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                      | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                      | split))
                dsimp only
                refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
                  fun id π hts hlu => ?_
                obtain ⟨-, hoid, hrole, -, hcorr, -⟩ := hEnv id π hts hlu
                rintro (⟨-, hc, -⟩ | ⟨hr, -⟩)
                · rw [hoid, hcorr] at hc; cases hc
                · rw [hrole] at hr; cases hr

private theorem reencapA_odhESS_zero (reqMode : AKE.FG.HandshakeType) :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
      (fgOdhRedESSCore o prm id reqMode reencapA reencapBudget) = 0 := by
  intro o prm
  apply genODHAdvantage_zero_of_false
  intro b real x hx
  dsimp only [fgOdhRedESSCore] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ reencapBudget.initSends = 0) by decide,
    ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
              simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
              obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
              have hEnv := reencapA_fgSim_env hrun (by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
                  repeat (first
                    | with_reducible exact hookPreservesEnv_pure _ _
                    | with_reducible exact hookPreservesEnv_get _
                    | with_reducible exact hookPreservesEnv_liftM _ _
                    | with_reducible exact hookPreservesEnv_liftProb _ _
                    | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                    | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                    | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                    | split))
              dsimp only
              refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
                fun id π hts hlu => ?_
              obtain ⟨-, -, hrole, -, -, spk, hspk, hcorr⟩ := hEnv id π hts hlu
              cases reqMode <;>
                · rintro ⟨(⟨-, ⟨spk', hspk', hnc⟩, -⟩ | ⟨hr, -⟩), -⟩
                  · rw [hspk, Option.some.injEq] at hspk'; subst hspk'; exact hnc hcorr
                  · rw [hrole] at hr; cases hr

private theorem reencapA_ccaSS_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 1024)
      (fgCcaRed_ESS_red o prm id reencapA reencapBudget) = 0 := by
  intro o prm
  apply genCCAAdvantage_zero_of_false
  intro pk sk real x hx
  dsimp only [fgCcaRed_ESS_red, fgCcaRedSSCore] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ reencapBudget.initSends = 0) by decide,
    ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
          simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
            simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
              simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
              obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
              have hEnv := reencapA_fgSim_env hrun (by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
                  repeat (first
                    | with_reducible exact hookPreservesEnv_pure _ _
                    | with_reducible exact hookPreservesEnv_get _
                    | with_reducible exact hookPreservesEnv_liftM _ _
                    | with_reducible exact hookPreservesEnv_liftProb _ _
                    | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                    | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                    | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                    | split))
              dsimp only
              refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
                fun id π hts hlu => ?_
              obtain ⟨-, -, hrole, -, -, spk, hspk, hcorr⟩ := hEnv id π hts hlu
              rintro ⟨(⟨-, ⟨spk', hspk', hnc⟩, -⟩ | ⟨hr, -⟩), -⟩
              · rw [hspk, Option.some.injEq] at hspk'; subst hspk'; exact hnc hcorr
              · rw [hrole] at hr; cases hr

private theorem reencapA_prfSS_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 1024)
      (fgPrfRed_ESS_red o prm id reencapA reencapBudget) = 0 := by
  intro o prm
  apply genPRFAdvantage_zero_of_false
  intro ss real x hx
  dsimp only [fgPrfRed_ESS_red, fgPrfRedSSCore] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 0 ∨ reencapBudget.initSends = 0) by decide,
    ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
          have hEnv := reencapA_fgSim_env hrun (by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
              repeat (first
                | with_reducible exact hookPreservesEnv_pure _ _
                | with_reducible exact hookPreservesEnv_get _
                | with_reducible exact hookPreservesEnv_liftM _ _
                | with_reducible exact hookPreservesEnv_liftProb _ _
                | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                | split))
          dsimp only
          refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
            fun id π hts hlu => ?_
          obtain ⟨-, -, hrole, -, -, spk, hspk, hcorr⟩ := hEnv id π hts hlu
          rintro ⟨(⟨-, ⟨spk', hspk', hnc⟩, -⟩ | ⟨hr, -⟩), -⟩
          · rw [hspk, Option.some.injEq] at hspk'; subst hspk'; exact hnc hcorr
          · rw [hrole] at hr; cases hr

private theorem reencapA_odhEE_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    genSlotODHAdvantage .dh4 false fgToyGood
      (fgOdhRed_EE_peer o prm id reencapA reencapBudget) = 0 := by
  intro o prm
  apply genSlotODHAdvantage_zero_of_false
  intro b real x hx
  dsimp only [fgOdhRed_EE_peer] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ reencapBudget.initSends = 0 ∨ reencapBudget.respCreates = 0)
    by decide, ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
          have hEnv := reencapA_fgSim_env hrun (by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
              repeat (first
                | with_reducible exact hookPreservesEnv_pure _ _
                | with_reducible exact hookPreservesEnv_get _
                | with_reducible exact hookPreservesEnv_liftM _ _
                | with_reducible exact hookPreservesEnv_liftProb _ _
                | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                | split))
          dsimp only
          refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
            fun id π hts hlu => ?_
          obtain ⟨-, -, -, htype, -⟩ := hEnv id π hts hlu
          intro h; have hf := h.2.1; rw [htype] at hf; cases hf

private theorem reencapA_ccaEE_zero
    (casePred : FGEnv (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Bool → Fin 2 × ℕ →
      FGSession (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Bool → Prop)
    (hFull : ∀ env id π, casePred env id π → π.type = .full) :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 1024)
      (fgCcaRedEECore o prm id cleanPQXDH casePred reencapA reencapBudget) = 0 := by
  intro o prm
  apply genCCAAdvantage_zero_of_false
  intro pk sk real x hx
  dsimp only [fgCcaRedEECore] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ reencapBudget.initSends = 0 ∨ reencapBudget.respCreates = 0)
    by decide, ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
          have hEnv := reencapA_fgSim_env hrun (by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
              repeat (first
                | with_reducible exact hookPreservesEnv_pure _ _
                | with_reducible exact hookPreservesEnv_get _
                | with_reducible exact hookPreservesEnv_liftM _ _
                | with_reducible exact hookPreservesEnv_liftProb _ _
                | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                | split))
          dsimp only
          refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
            fun id π hts hlu => ?_
          obtain ⟨-, -, -, htype, -⟩ := hEnv id π hts hlu
          intro h; have hf := hFull _ _ _ h; rw [htype] at hf; cases hf

private theorem reencapA_prfEE_zero
    (casePred : FGEnv (fgToyTypes 1024 Bool) (Fin 1024) 2 2 (Option (Fin 1024)) → Fin 2 × ℕ →
      FGSession (fgToyTypes 1024 Bool) (Fin 1024) 2 2 (Option (Fin 1024)) → Prop)
    (hFull : ∀ env id π, casePred env id π → π.type = .full) :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 1024)
      (fgPrfRedEECore o prm id cleanPQXDH casePred reencapA reencapBudget) = 0 := by
  intro o prm
  apply genPRFAdvantage_zero_of_false
  intro ss real x hx
  dsimp only [fgPrfRedEECore] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ reencapBudget.initSends = 0 ∨ reencapBudget.respCreates = 0)
    by decide, ↓reduceDIte] at hx
  exact simQ_bind_false _ _ _ _ x hx fun _ _ _ hy =>
    simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
      simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy =>
        simQ_bind_false _ _ _ _ _ hy fun _ _ _ hy => by
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨⟨⟨b', st⟩, s'⟩, hrun, rfl⟩ := hy
          have hEnv := reencapA_fgSim_env hrun (by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
              repeat (first
                | with_reducible exact hookPreservesEnv_pure _ _
                | with_reducible exact hookPreservesEnv_get _
                | with_reducible exact hookPreservesEnv_liftM _ _
                | with_reducible exact hookPreservesEnv_liftProb _ _
                | with_reducible exact hookPreservesEnv_modify _ _ (fun _ => rfl)
                | with_reducible refine hookPreservesEnv_ite _ ?_ ?_
                | with_reducible refine hookPreservesEnv_bind _ ?_ (fun _ => ?_)
                | split))
          dsimp only
          refine fgDistOutput_false_of_casePred_false cleanPQXDH _ b' st
            fun id π hts hlu => ?_
          obtain ⟨-, -, -, htype, -⟩ := hEnv id π hts hlu
          intro h; have hf := hFull _ _ _ h; rw [htype] at hf; cases hf

/-- Support-aware `genSlotODHAdvantage` zero lemma (retains `b ∈ support o.ecKeys`). -/
private theorem genSlotODHAdvantage_zero_of_support_false {t : Types}
    [DecidableEq t.Bytes] [SampleableType t.Key]
    (s : DHSlotKind) (withSign : Bool) (o : Ops t) (good : t.Bytes → Prop)
    (A : GenSlotODHAdversary o s withSign)
    (h : ∀ b ∈ support o.ecKeys, ∀ real x, x ∈ support ((simulateQ
      (AEAD.withUnif (slotODHImpl s withSign o good b real))
      (A.run b.1)).run ⟨[], none, false⟩) → x.1 = false) :
    genSlotODHAdvantage s withSign good A = 0 := by
  unfold genSlotODHAdvantage
  have hz : ∀ real,
      Pr{let b ← (GenSlotODHExp s withSign o good A real)}[b = true] = 0 :=
    fun real => by
      apply prEvent_eq_zero_of_support_false
      intro res hres
      unfold GenSlotODHExp at hres
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨b, hb, ⟨out, st⟩, hx, rfl⟩ := hres
      rw [h b hb real (out, st) hx]
      rfl
  rw [hz true, hz false, ENNReal.toReal_zero, sub_self, abs_zero]

set_option maxHeartbeats 1200000 in
-- Concrete symbolic trace of `reencapA` through `fgOdhRed_ELT` for `v* = 0` and `v* = 1`.
/-- Case B (`fgOdhRed_ELT`) achieves advantage `0` on `reencapA`: for `v* = 0`, `corruptLT 0`
immediately sets `aborted = true`; for `v* = 1`, `deliver 1 1` submits the re-encapsulated
ciphertext producing the exact same KDF input as the challenge session with a distinct `sid`,
causing `slotODHImpl` to return `.refused` and setting `nonPartnerRefused = true`. -/
private theorem reencapA_odhELT_zero :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    genSlotODHAdvantage .dh2 true fgToyGood
      (fgOdhRed_ELT o prm id reencapA reencapBudget) = 0 := by
  intro o prm
  apply genSlotODHAdvantage_zero_of_support_false
  intro b hb real x hx
  have hbEq : b.1 = b.2 := by
    simp only [o, fgToyOps, support_map, Set.mem_image] at hb
    obtain ⟨v, -, rfl⟩ := hb; rfl
  set impl := AEAD.withUnif (slotODHImpl .dh2 true o fgToyGood b real)
  dsimp only [fgOdhRed_ELT] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ reencapBudget.initSends = 0) by decide, ↓reduceDIte,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨vStar, s1⟩, hv, ⟨iStar, s2⟩, hi, ⟨dummyEC, s3⟩, hdum,
    ⟨lts, s4⟩, hlts, ⟨sss, s5⟩, hsss, ⟨⟨b', st⟩, s6⟩, hrun, hfin⟩ := hx
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  subst hfin
  -- Helper: `simulateQ impl` on pure `ProbComp` lifts leaves the `GODHState` unchanged.
  have hUnifSt : ∀ {α : Type} (c : ProbComp α) (sA : Protocols.Models.PQXDHGen.UAKE.GODHState _)
      (a : α) (sB : Protocols.Models.PQXDHGen.UAKE.GODHState _),
      (a, sB) ∈ support ((simulateQ impl
        (liftM c : OracleComp (SlotSpec (fgToyTypes 1024 Bool) .dh2) α)).run sA) →
      a ∈ support c ∧ sB = sA := by
    intro α c sA a sB h
    induction c using OracleComp.inductionOn generalizing sA with
    | pure y =>
        simp only [liftM_pure, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at h
        injection h with ha hs; subst ha hs; exact ⟨by simp, rfl⟩
    | query_bind q k ih =>
        rw [liftM_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
        obtain ⟨⟨r, sM⟩, hr, hk⟩ := h
        have hqSim : (simulateQ impl
            (liftM (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) :
              OracleComp (SlotSpec (fgToyTypes 1024 Bool) .dh2) (unifSpec.Range q))).run sA =
            (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) >>=
              fun r' => pure (r', sA) := by
          change (simulateQ impl
            (liftM ((SlotSpec (fgToyTypes 1024 Bool) .dh2).query (Sum.inl q)))).run sA = _
          rw [simulateQ_spec_query]
          rfl
        rw [hqSim, mem_support_bind_iff] at hr
        obtain ⟨r', hr', heq⟩ := hr
        simp only [support_pure, Set.mem_singleton_iff] at heq
        injection heq with hrEq hsM
        subst hrEq
        rw [hsM] at hk
        obtain ⟨hkA, hsB⟩ := ih r sA hk
        exact ⟨by rw [mem_support_bind_iff]; exact ⟨r, hr', hkA⟩, hsB⟩
  obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hv
  obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hi
  obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hdum
  have hiZero : iStar.val = 0 := Nat.lt_one_iff.mp iStar.isLt
  -- Characterize `lts` and `sss`, plus `s5 = ⟨[], none, false⟩`.
  have hLtsPost : s4 = ⟨[], none, false⟩ ∧
      (∀ u : Fin 2, u = vStar → lts u = (b.1, dummyEC.2)) ∧
      (∀ u : Fin 2, u ≠ vStar → (lts u).1 = (lts u).2) := by
    simp only [drawFinM, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hlts
    obtain ⟨⟨x0, s4a⟩, hx0, ⟨x1, s4b⟩, hx1, hEq⟩ := hlts
    injection hEq with hltsEq hs4; subst hltsEq
    have h0 : s4a = ⟨[], none, false⟩ ∧
        ((0 : Fin 2) = vStar → x0 = (b.1, dummyEC.2)) ∧
        ((0 : Fin 2) ≠ vStar → x0.1 = x0.2) := by
      split_ifs at hx0 with h0v
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx0
        injection hx0 with h1 h2; subst h1 h2; exact ⟨rfl, fun _ => rfl, fun h => absurd h0v h⟩
      · obtain ⟨hx0s, hs⟩ := hUnifSt _ _ _ _ hx0
        simp only [o, fgToyOps, support_map, Set.mem_image] at hx0s
        obtain ⟨v, -, rfl⟩ := hx0s
        exact ⟨hs, fun h => absurd h h0v, fun _ => rfl⟩
    have h1 : s4b = s4a ∧
        ((1 : Fin 2) = vStar → x1 = (b.1, dummyEC.2)) ∧
        ((1 : Fin 2) ≠ vStar → x1.1 = x1.2) := by
      split_ifs at hx1 with h1v
      · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx1
        injection hx1 with h1 h2; subst h1 h2; exact ⟨rfl, fun _ => rfl, fun h => absurd h1v h⟩
      · obtain ⟨hx1s, hs⟩ := hUnifSt _ _ _ _ hx1
        simp only [o, fgToyOps, support_map, Set.mem_image] at hx1s
        obtain ⟨v, -, rfl⟩ := hx1s
        exact ⟨hs, fun h => absurd h h1v, fun _ => rfl⟩
    refine ⟨hs4.trans (h1.1.trans h0.1), fun u hu => ?_, fun u hu => ?_⟩
    · fin_cases u
      · exact h0.2.1 hu
      · exact h1.2.1 hu
    · fin_cases u
      · exact h0.2.2 hu
      · exact h1.2.2 hu
  obtain ⟨hs4, hLtsEqV, hLtsNeV⟩ := hLtsPost
  subst hs4
  have hSlotSign : ∀ (m : Bool × Fin 1024)
      (sA : Protocols.Models.PQXDHGen.UAKE.GODHState _) (opt sM),
      (opt, sM) ∈ support ((simulateQ impl
        (query (spec := SlotSpec (fgToyTypes 1024 Bool) .dh2)
          (Sum.inr (Sum.inr (Sum.inr m))))).run sA) →
      opt = some (.ok (b.2, m)) ∧ sM = sA := by
    intro m sA opt sM hq
    rw [simQ_query] at hq
    simp only [impl, AEAD.withUnif, slotODHImpl, QueryImpl.add_apply, o, fgToyOps] at hq
    injection hq with hopt hsM
    exact ⟨hopt, hsM⟩
  have hSssPost : s5 = ⟨[], none, false⟩ ∧
      (vStar = 1 →
        (sss 1 0).spk.1 = (sss 1 0).spk.2 ∧
        (sss 1 0).spkSig = .ok (b.2, (false, (sss 1 0).spk.1)) ∧
        (sss 1 0).pqspk.1 = (sss 1 0).pqspk.2 ∧
        (sss 1 0).pqspkSig = .ok (b.2, (true, (sss 1 0).pqspk.1)) ∧
        (sss 1 1).pqspk.1 = (sss 1 1).pqspk.2 ∧
        (sss 1 1).pqspkSig = .ok (b.2, (true, (sss 1 1).pqspk.1))) := by
    have hDraw2 : ∀ {α : Type}
        (f : Fin 2 → OracleComp (SlotSpec (fgToyTypes 1024 Bool) .dh2) α)
        (sA) (v : Fin 2 → α) (sB),
        (v, sB) ∈ support ((simulateQ impl (drawFinM 2 f)).run sA) →
        ∃ sM, (v 0, sM) ∈ support ((simulateQ impl (f 0)).run sA) ∧
              (v 1, sB) ∈ support ((simulateQ impl (f 1)).run sM) := by
      intro α f sA v sB h
      simp only [drawFinM, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨⟨a0, sM⟩, ha0, ⟨rest, sM2⟩, ⟨⟨a1, sM3⟩, ha1, hrest⟩, hEq⟩ := h
      injection hrest with hrestEq hsM2; subst hrestEq hsM2
      injection hEq with hv hsB; subst hv hsB
      exact ⟨sM, ha0, ha1⟩
    dsimp only at hsss
    obtain ⟨s5a, hr0, hr1⟩ := hDraw2 _ _ _ _ hsss
    obtain ⟨s5a1, h00, h01⟩ := hDraw2 _ _ _ _ hr0
    obtain ⟨s5c1, h10, h11⟩ := hDraw2 _ _ _ _ hr1
    -- Unpack each of the four `(u, j)` cells directly without cross-binder unification.
    have h00' : s5a1 = ⟨[], none, false⟩ := by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h00
      obtain ⟨⟨spk, sX1⟩, hspk, ⟨σs, sX2⟩, hσs, ⟨pq, sX3⟩, hpq, ⟨σk, sX4⟩, hσk, hfin1⟩ := h00
      obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hspk
      have hs2 : sX2 = ⟨[], none, false⟩ := by
        split_ifs at hσs
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσs
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσs
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          exact (Prod.mk.inj hcont).2
        · exact (hUnifSt _ _ _ _ hσs).2
      subst hs2
      obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hpq
      have hs4 : sX4 = ⟨[], none, false⟩ := by
        split_ifs at hσk
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσk
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσk
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          exact (Prod.mk.inj hcont).2
        · exact (hUnifSt _ _ _ _ hσk).2
      subst hs4
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin1
      exact (Prod.mk.inj hfin1).2
    subst h00'
    have h01' : s5a = ⟨[], none, false⟩ := by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h01
      obtain ⟨⟨spk, sX1⟩, hspk, ⟨σs, sX2⟩, hσs, ⟨pq, sX3⟩, hpq, ⟨σk, sX4⟩, hσk, hfin1⟩ := h01
      obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hspk
      have hs2 : sX2 = ⟨[], none, false⟩ := by
        split_ifs at hσs
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσs
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσs
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          exact (Prod.mk.inj hcont).2
        · exact (hUnifSt _ _ _ _ hσs).2
      subst hs2
      obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hpq
      have hs4 : sX4 = ⟨[], none, false⟩ := by
        split_ifs at hσk
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσk
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσk
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          exact (Prod.mk.inj hcont).2
        · exact (hUnifSt _ _ _ _ hσk).2
      subst hs4
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin1
      exact (Prod.mk.inj hfin1).2
    subst h01'
    have h10' : s5c1 = ⟨[], none, false⟩ ∧
        (sss 1 0).spk.1 = (sss 1 0).spk.2 ∧ (sss 1 0).pqspk.1 = (sss 1 0).pqspk.2 ∧
        (vStar = 1 →
          (sss 1 0).spkSig = .ok (b.2, (false, (sss 1 0).spk.1)) ∧
          (sss 1 0).pqspkSig = .ok (b.2, (true, (sss 1 0).pqspk.1))) := by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h10
      obtain ⟨⟨spk, sX1⟩, hspk, ⟨σs, sX2⟩, hσs, ⟨pq, sX3⟩, hpq, ⟨σk, sX4⟩, hσk, hfin1⟩ := h10
      obtain ⟨hspkS, rfl⟩ := hUnifSt _ _ _ _ hspk
      have hσsP : sX2 = ⟨[], none, false⟩ ∧ (vStar = 1 → σs = .ok (b.2, o.encodeEC spk.1)) := by
        split_ifs at hσs with hu
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσs
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσs
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcont
          exact ⟨rfl, fun _ => rfl⟩
        · exact ⟨(hUnifSt _ _ _ _ hσs).2, fun hv1 => absurd hv1.symm hu⟩
      obtain ⟨rfl, hσsEq⟩ := hσsP
      obtain ⟨hpqS, rfl⟩ := hUnifSt _ _ _ _ hpq
      have hσkP : sX4 = ⟨[], none, false⟩ ∧ (vStar = 1 → σk = .ok (b.2, o.encodePQ pq.1)) := by
        split_ifs at hσk with hu
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσk
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσk
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcont
          exact ⟨rfl, fun _ => rfl⟩
        · exact ⟨(hUnifSt _ _ _ _ hσk).2, fun hv1 => absurd hv1.symm hu⟩
      obtain ⟨rfl, hσkEq⟩ := hσkP
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin1
      obtain ⟨hbt, hs5c1⟩ := Prod.mk.inj hfin1
      rw [hbt, hs5c1]
      simp only [o, fgToyOps, support_map, Set.mem_image] at hspkS hpqS
      obtain ⟨_, -, rfl⟩ := hspkS
      obtain ⟨_, -, rfl⟩ := hpqS
      exact ⟨rfl, rfl, rfl, fun hv1 => ⟨hσsEq hv1, hσkEq hv1⟩⟩
    obtain ⟨rfl, hspk10, hpq10, hsig10⟩ := h10'
    have h11' : s5 = ⟨[], none, false⟩ ∧ (sss 1 1).pqspk.1 = (sss 1 1).pqspk.2 ∧
        (vStar = 1 → (sss 1 1).pqspkSig = .ok (b.2, (true, (sss 1 1).pqspk.1))) := by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h11
      obtain ⟨⟨spk, sX1⟩, hspk, ⟨σs, sX2⟩, hσs, ⟨pq, sX3⟩, hpq, ⟨σk, sX4⟩, hσk, hfin1⟩ := h11
      obtain ⟨-, rfl⟩ := hUnifSt _ _ _ _ hspk
      have hs2 : sX2 = ⟨[], none, false⟩ := by
        split_ifs at hσs
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσs
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσs
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          exact (Prod.mk.inj hcont).2
        · exact (hUnifSt _ _ _ _ hσs).2
      subst hs2
      obtain ⟨hpqS, rfl⟩ := hUnifSt _ _ _ _ hpq
      have hσkP : sX4 = ⟨[], none, false⟩ ∧ (vStar = 1 → σk = .ok (b.2, o.encodePQ pq.1)) := by
        split_ifs at hσk with hu
        · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hσk
          obtain ⟨⟨opt, sM⟩, hq, hcont⟩ := hσk
          obtain ⟨rfl, rfl⟩ := hSlotSign _ _ _ _ hq
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcont
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcont
          exact ⟨rfl, fun _ => rfl⟩
        · exact ⟨(hUnifSt _ _ _ _ hσk).2, fun hv1 => absurd hv1.symm hu⟩
      obtain ⟨rfl, hσkEq⟩ := hσkP
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin1
      obtain ⟨hbt, hs5⟩ := Prod.mk.inj hfin1
      rw [hbt, hs5]
      simp only [o, fgToyOps, support_map, Set.mem_image] at hpqS
      obtain ⟨_, -, rfl⟩ := hpqS
      exact ⟨rfl, rfl, fun hv1 => hσkEq hv1⟩
    obtain ⟨rfl, hpq11, hsig11⟩ := h11'
    exact ⟨rfl, fun hv1 => ⟨hspk10, (hsig10 hv1).1, hpq10, (hsig10 hv1).2, hpq11, hsig11 hv1⟩⟩
  obtain ⟨hs5, hSss1⟩ := hSssPost
  subst hs5
  have step : ∀ {β : Type}
      {H : FGSimHooks (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit
        (OracleComp (SlotSpec (fgToyTypes 1024 Bool) .dh2))}
      (op) (k : _ → OracleComp (ToyFGSpec 1024 Bool 2 2) β)
      (stA : FGSimState (fgToyTypes 1024 Bool) (Fin 1024) 2 2 Unit)
      (sA : Protocols.Models.PQXDHGen.UAKE.GODHState _),
      ∀ res, res ∈ support ((simulateQ impl ((simulateQ
        (fgSimOpImpl liftProbSpec prm id H lts sss false)
        (query (spec := ToyFGSpec 1024 Bool 2 2) (Sum.inr op) >>= k)).run stA)).run sA) →
      ∃ a stB sB,
        ((a, stB), sB) ∈ support ((simulateQ impl (((fgSimOpImpl liftProbSpec
          prm id H lts sss false) (Sum.inr op)).run stA)).run sA) ∧
        res ∈ support ((simulateQ impl ((simulateQ
          (fgSimOpImpl liftProbSpec prm id H lts sss false)
          (k a)).run stB)).run sB) := by
    intro β H op k stA sA res h
    rw [simQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨⟨a, stB⟩, sB⟩, h1, h2⟩ := h
    exact ⟨a, stB, sB, h1, h2⟩
  -- Split on `vStar = 0` vs `vStar = 1`.
  unfold runFGSim at hrun
  dsimp only [reencapA] at hrun
  fin_cases vStar
  · -- `vStar = 0`: `corruptLT 0` sets `aborted := true`, preserved to the end.
    obtain ⟨_, st1, s1', hq1, hrun1⟩ := step _ _ _ _ _ hrun
    simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init] at hq1
    injection hq1 with h1 _; injection h1 with _ hst1; subst hst1
    have hAb := simQ_fgSim_flag_mono (fun s => s.aborted) (Or.inl rfl) rfl hrun1 (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
        repeat (first
          | with_reducible exact hookPreservesFlag_pure _ _ _
          | with_reducible exact hookPreservesFlag_get _ _
          | with_reducible exact hookPreservesFlag_liftM _ _ _
          | with_reducible exact hookPreservesFlag_liftProb _ _ _
          | with_reducible exact hookPreservesFlag_modify _ _ _ (fun _ h => by exact h)
          | with_reducible exact hookPreservesFlag_modify _ _ _ (fun _ _ => rfl)
          | with_reducible refine hookPreservesFlag_ite _ _ ?_ ?_
          | with_reducible refine hookPreservesFlag_bind _ _ ?_ (fun _ => ?_)
          | split))
    simp [fgDistOutput, hAb]
  · -- `vStar = 1`: `init 0 0` sets `chal` & `chalSid`, `deliver 1 1` hits `.refused` with
    -- non-matching `candSid`, setting `nonPartnerRefused := true`.
    obtain ⟨hSpk10, hSpkSig10, hPq10, hPqSig10, hPq11, hPqSig11⟩ := hSss1 rfl
    have hLts0 : (lts 0).1 = (lts 0).2 := hLtsNeV 0 (by decide)
    have hLts1 : lts 1 = (b.1, dummyEC.2) := hLtsEqV 1 rfl
    have hLts1Pub : (lts 1).1 = b.1 := by rw [hLts1]
    obtain ⟨_, st1, s1', hq1, hrun1⟩ := step _ _ _ _ _ hrun
    simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init] at hq1
    injection hq1 with h1 hs1'; injection h1 with _ hst1; subst hst1 hs1'
    obtain ⟨_, st2, s2', hq2, hrun2⟩ := step _ _ _ _ _ hrun1
    simp only [fgSimOpImpl, QueryImpl.add_apply] at hq2
    injection hq2 with h2 hs2'; injection h2 with _ hst2; subst hst2 hs2'
    obtain ⟨_, st3, s3', hq3, hrun3⟩ := step _ _ _ _ _ hrun2
    simp only [fgSimOpImpl, QueryImpl.add_apply] at hq3
    injection hq3 with h3 hs3'; injection h3 with _ hst3; subst hst3 hs3'
    obtain ⟨⟨outB0, _⟩, st4, s4', hq4, hrun4⟩ := step _ _ _ _ _ hrun3
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, StateT.run_set,
      List.lookup, pure_bind, hSpkSig10, hPqSig10, Option.isSome_none,
      show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession] at hq4
    injection hq4 with h4 hs4'; injection h4 with h4p hst4; injection h4p with houtB0 _
    subst houtB0 hst4 hs4'
    obtain ⟨⟨outB1, _⟩, st5, s5', hq5, hrun5⟩ := step _ _ _ _ _ hrun4
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, StateT.run_set,
      List.lookup, pure_bind, hSpkSig10, hPqSig11,
      show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl, Option.isSome_none,
      show (AKE.FG.HandshakeType.reduced == .full) = false from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((1 : Fin 2), 1) by decide] at hq5
    injection hq5 with h5 hs5'; injection h5 with h5p hst5; injection h5p with houtB1 _
    subst houtB1 hst5 hs5'
    obtain ⟨⟨outW0, _⟩, st6, s6', hq6, hrun6⟩ := step _ _ _ _ _ hrun5
    have hPubOk : fgAlicePublicOk o prm 0 1 (lts 0) (lts 1).1
        (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 (b.2, (false, (sss 1 0).spk.1))
          ⟨none, (sss 1 0).pqspk, (b.2, (true, (sss 1 0).pqspk.1))⟩) = true := by
      simp [fgAlicePublicOk, o, fgToyOps, fgBundleOf, hLts1Pub, hbEq, Except.toBool]
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, List.lookup,
      pure_bind, hiZero, hPubOk, Fin.mk_one,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 1)) = false from rfl,
      show ((0 : Fin 2) = 1) ↔ False by decide, show ((1 : Fin 2) = 0) ↔ False by decide,
      decide_true, Bool.not_false, Bool.and_self, ↓reduceIte] at hq6
    simp only [fgBundleOf, Option.map_none,
      o, fgToyOps, Except.toOption, Option.map_some, monadLift_self,
      StateT.run_bind, StateT.run_monadLift, pure_bind, simulateQ_bind, bind_assoc] at hq6
    erw [mem_support_bind_iff] at hq6
    obtain ⟨⟨r?, s6a⟩, hchal, hq6⟩ := hq6
    change (r?, s6a) ∈ support ((simulateQ impl
      (query (spec := SlotSpec (fgToyTypes 1024 Bool) .dh2)
        (Sum.inr (Sum.inr (Sum.inl _))))).run _) at hchal
    rw [simQ_query] at hchal
    simp only [impl, AEAD.withUnif, slotODHImpl, QueryImpl.add_apply, fgToyGood,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, o, fgToyOps_aliceDraw,
      bind_assoc, pure_bind, mem_support_bind_iff] at hchal
    obtain ⟨ekA, -, ssA, -, hchal⟩ := hchal
    simp only [fgToyOps, Except.toOption, Option.mapM_none, Option.bind_eq_bind, Option.bind,
      StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, bind_assoc, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hchal
    obtain ⟨keys, -, hchal⟩ := hchal
    injection hchal with hr? hs6a; subst hr? hs6a
    have hAlOk : fgAliceTry { o with derive := fun _ _ _ _ _ => .ok keys } prm 0 1 (lts 0)
        (lts 1).1
        (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 (b.2, (false, (sss 1 0).spk.1))
          ⟨none, (sss 1 0).pqspk, (b.2, (true, (sss 1 0).pqspk.1))⟩)
        (.ok (ekA, dummyEC.2))
        (.ok ((false, ssA), ((sss 1 0).pqspk.1, false, ssA))) =
      .ok ⟨⟨lts 0, (ekA, dummyEC.2), (lts 1).1, (sss 1 0).spk.1, none, (sss 1 0).spk.1,
        (sss 1 0).pqspk.1, false⟩, keys, ((sss 1 0).pqspk.1, false, ssA)⟩ := by
      unfold fgAliceTry Protocols.Models.PQXDHGen.aliceStep
      simp [o, fgToyOps, fgBundleOf, hLts1Pub, hbEq, liftExcept, ExceptT.run, ExceptT.mk]
      rfl
    dsimp only [o, fgToyOps, fgBundleOf, Option.map_none] at hAlOk
    dsimp only at hq6
    rw [hAlOk] at hq6
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_set, StateT.run_pure, pure_bind,
      simulateQ_pure, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide,
      show ((1 : Fin 2), 1) ≠ ((0 : Fin 2), 0) by decide] at hq6
    injection hq6 with h6 hs6'; injection h6 with h6p hst6; injection h6p with houtW0 _
    subst houtW0 hst6 hs6'
    dsimp only [fgWireOf, fgBundleOf, fgToyPrm] at hrun6
    obtain ⟨_, st7, s7', hq7, hrun7⟩ := step _ _ _ _ _ hrun6
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get, List.lookup,
      pure_bind, Fin.mk_one, show (((1 : Fin 2), 1) == ((1 : Fin 2), 0)) = false from rfl,
      Option.isSome_none, bne_self_eq_false, beq_self_eq_true, and_self, Bool.false_eq_true,
      ↓reduceIte, fgWireOf, fgBundleOf] at hq7
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hq7
    obtain ⟨⟨⟨bv?, st7a⟩, s7a⟩, hbob, hq7⟩ := hq7
    have hPref : fgBobPrefix o prm 1 0 (lts 0).1 (lts 1) (sss 1 0).spk
        ⟨none, (sss 1 1).pqspk, (b.2, (true, (sss 1 1).pqspk.1))⟩
        { identity := (lts 0).1, base := ekA, signedId := prm.idEC (sss 1 0).spk.1, oneId := none,
          payload := some ((sss 1 1).pqspk.1, ((sss 1 1).pqspk.1, true, ssA)),
          version := prm.version, tail := prm.tail } =
      .ok (some ⟨lts 1, (sss 1 0).spk, none, (sss 1 1).pqspk, (lts 0).1, ekA,
        ((sss 1 1).pqspk.1, true, ssA), false⟩) := by
      dsimp only [fgBobPrefix, o, fgToyOps, fgStoresOf, prm, fgToyPrm,
        Protocols.Models.PQXDHGen.orError]
      simp
    have hDecOk : o.decaps (sss 1 1).pqspk.2 ((sss 1 1).pqspk.1, true, ssA) = .ok (false, ssA) := by
      simp [o, fgToyOps, hPq11]
    rw [hPref] at hbob
    dsimp only at hbob
    rw [hDecOk] at hbob
    simp only [o, fgToyOps, Option.mapM_none, Except.pure_apply, Option.map_none, ↓reduceIte,
      StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind, simulateQ_bind,
      bind_assoc] at hbob
    rw [mem_support_bind_iff] at hbob
    obtain ⟨⟨dOut, s7b⟩, hder, hbob⟩ := hbob
    change (dOut, s7b) ∈ support ((simulateQ impl
      (query (spec := SlotSpec (fgToyTypes 1024 Bool) .dh2)
        (Sum.inr (Sum.inl _)))).run _) at hder
    rw [simQ_query] at hder
    have hInpEq :
        ((false, (sss 1 0).spk.2 + (lts 0).1), (false, b.2 + ekA),
          (false, (sss 1 0).spk.2 + ekA), (none : Option (Bool × Fin 1024)), (false, ssA)) =
        ((false, (lts 0).2 + (sss 1 0).spk.1), (false, ekA + b.1),
          (false, ekA + (sss 1 0).spk.1), none, (false, ssA)) := by
      rw [hSpk10, hLts0, hbEq, add_comm (sss 1 0).spk.2 (lts 0).2, add_comm b.2 ekA,
        add_comm (sss 1 0).spk.2 ekA]
    simp only [impl, AEAD.withUnif, slotODHImpl, QueryImpl.add_apply, fgToyGood, o, fgToyOps,
      Except.toOption, Option.mapM_none, Option.pure_def, Option.bind_eq_bind, Option.bind,
      ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hInpEq] at hder
    injection hder with hdOut hs7b; subst hdOut hs7b
    have hSidNe :
        some (⟨0, 1, id (lts 0).1, id (lts 1).1, id (sss 1 0).spk.1, some (sss 1 0).pqspk.1, none,
          id ekA, ((sss 1 0).pqspk.1, false, ssA)⟩ : Sid (fgToyTypes 1024 Bool) (Fin 1024) 2) ≠
        some (fgCandidateRespSid id 1 0 .reduced
          ⟨none, (sss 1 1).pqspk, (b.2, (true, (sss 1 1).pqspk.1))⟩
          ⟨lts 1, (sss 1 0).spk, none, (sss 1 1).pqspk, (lts 0).1, ekA,
            ((sss 1 1).pqspk.1, true, ssA), false⟩) := by
      intro h
      injection h with h
      have hct := congrArg (fun z => z.ct.2.1) h
      simp [fgCandidateRespSid] at hct
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
      hSidNe, ↓reduceIte] at hbob
    injection hbob with h7b hs7a; injection h7b with hbv hst7a; subst hbv hst7a hs7a
    simp only [StateT.run_bind, StateT.run_set, pure_bind] at hq7
    injection hq7 with h7 _; injection h7 with _ hst7; subst hst7
    have hNPR := simQ_fgSim_flag_mono (fun s => s.nonPartnerRefused) (Or.inr rfl) rfl hrun7 (by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp -zeta only <;>
        repeat (first
          | with_reducible exact hookPreservesFlag_pure _ _ _
          | with_reducible exact hookPreservesFlag_get _ _
          | with_reducible exact hookPreservesFlag_liftM _ _ _
          | with_reducible exact hookPreservesFlag_liftProb _ _ _
          | with_reducible exact hookPreservesFlag_modify _ _ _ (fun _ h => by exact h)
          | with_reducible exact hookPreservesFlag_modify _ _ _ (fun _ _ => rfl)
          | with_reducible refine hookPreservesFlag_ite _ _ ?_ ?_
          | with_reducible refine hookPreservesFlag_bind _ _ ?_ (fun _ => ?_)
          | split))
    simp [fgDistOutput, hNPR]

/-- **Fixture 4 (`fg_binding_term_necessary`):** On `Fin 1024`, `Key = Bool`, `n_p = 2, n_ss = 2`,
the non-binding toy KEM (`fgToyOps 1024 false`) satisfies all classical premises
`FGThm51Reqs`, and `reencapA` (within `reencapBudget`) achieves `Adv = 7 / 16` while the entire
non-binding right-hand side of `pqxdh_fg_secure_classic` evaluates to `165 / 1024 < 7 / 16`,
with `genLeakBindAdvantage = 1` restoring the inequality `7 / 16 ≤ 165 / 1024 + 1`. -/
theorem fg_binding_term_necessary :
    let o := fgToyOps 1024 (false : Bool)
    let prm := fgToyPrm 1024 (Key := Bool) 2
    let S := fgModelScheme o prm id 2
    let β := reencapBudget
    let N_DH := fgNumDH 2 2 β
    let N_KEM := fgNumKEM 2 2 β
    let ε_ecpk : ℝ := 1 / 1024
    let ε_pk : ℝ := 1 / 1024
    let ε_dh : ℝ := 1 / 1024
    let δ : ℝ≥0∞ := 0
    let dhHit := (β.respDelivers + β.initSends : ℝ) * ε_dh
    let ssHit := (β.respDelivers + β.initSends : ℝ) / (Fintype.card (Fin 1024) : ℝ)
    let nonBindRHS :=
      (N_DH : ℝ) ^ 2 * ε_ecpk
      + (N_KEM : ℝ) ^ 2 * ε_pk
      + (β.initSends * N_KEM : ℝ) * δ.toReal
      + ((2 : ℕ) : ℝ) * ((fgSigRed_LTSS o prm id reencapA β).advantage.toReal
          + ((2 : ℕ) * (2 : ℕ) * β.initSends : ℝ) *
              (genODH2Advantage true fgToyGood (fgOdh2Red_LTSS o prm id reencapA β) + dhHit))
      + ((2 : ℕ) * β.initSends : ℝ) *
          (genSlotODHAdvantage .dh2 true fgToyGood (fgOdhRed_ELT o prm id reencapA β) + dhHit)
      + ((2 : ℕ) : ℝ) * ((fgSigRed_ESS_full o prm id reencapA β).advantage.toReal
          + ((2 : ℕ) * β.initSends : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                (fgOdhRed_ESS_full o prm id reencapA β) + dhHit))
      + ((2 : ℕ) : ℝ) * ((fgSigRed_ESS_red o prm id reencapA β).advantage.toReal
          + ((2 : ℕ) * β.initSends : ℝ) *
              min (Protocols.Models.PQXDHGen.UAKE.genODHAdvantage fgToyGood
                    (fgOdhRed_ESS_red o prm id reencapA β) + dhHit)
                  (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 1024)
                      (fgCcaRed_ESS_red o prm id reencapA β)
                   + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 1024)
                      (fgPrfRed_ESS_red o prm id reencapA β)
                   + ssHit))
      + (β.initSends * β.respCreates : ℝ) *
          min (genSlotODHAdvantage .dh4 false fgToyGood
                (fgOdhRed_EE_peer o prm id reencapA β) + dhHit)
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 1024)
                  (fgCcaRed_EE_peer o prm id reencapA β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 1024)
                  (fgPrfRed_EE_peer o prm id reencapA β)
               + ssHit)
      + ((2 : ℕ) : ℝ) * ((fgSigRed_EE_sig o prm id reencapA β).advantage.toReal
          + (β.initSends * β.respCreates : ℝ) *
              (Protocols.Models.PQXDHGen.UAKE.genCCAAdvantage (fgToyEnc 1024)
                  (fgCcaRed_EE_sig o prm id reencapA β)
               + Protocols.Models.PQXDHGen.UAKE.genPRFAdvantage fgToyGood (fgToyEnc 1024)
                  (fgPrfRed_EE_sig o prm id reencapA β)
               + ssHit))
    let bindTerm := genLeakBindAdvantage o (max 2 N_KEM) (fgBindRed51 o prm id reencapA β)
    FGThm51Reqs o (fgToyEnc 1024) fgToyValid fgToyShape fgToyGood fgToyCipher id
        ε_ecpk ε_pk ε_dh δ ∧
    reencapA.Within β ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S reencapA = 7 / 16 ∧
    bindTerm = 1 ∧
    nonBindRHS = 165 / 1024 ∧
    nonBindRHS < AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S reencapA ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S reencapA ≤
      nonBindRHS + bindTerm := by
  intro o prm S β N_DH N_KEM ε_ecpk ε_pk ε_dh δ dhHit ssHit nonBindRHS bindTerm
  have hReqs := fgToy_thm51Reqs 1024 false
  have hAdv : AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH S reencapA =
      7 / 16 := reencapA_exp_adv
  have hBind : bindTerm = 1 := reencapA_bindAdv_one
  have hSig : (fgSigRedCore o prm id reencapA β).advantage.toReal = 0 := reencapA_sigAdv_zero
  have hNonBind : nonBindRHS = 165 / 1024 := by
    dsimp only [nonBindRHS, fgSigRed_LTSS, fgSigRed_ESS_full, fgSigRed_ESS_red, fgSigRed_EE_sig,
      fgOdhRed_ESS_full, fgOdhRed_ESS_red, fgCcaRed_EE_peer, fgPrfRed_EE_peer,
      fgCcaRed_EE_sig, fgPrfRed_EE_sig]
    rw [hSig, reencapA_odh2_zero, reencapA_odhELT_zero, reencapA_odhESS_zero .full,
      reencapA_odhESS_zero .reduced, reencapA_ccaSS_zero, reencapA_prfSS_zero,
      reencapA_odhEE_zero,
      reencapA_ccaEE_zero cleanCaseE (fun _ _ _ h => h.2.1),
      reencapA_prfEE_zero cleanCaseE (fun _ _ _ h => h.2.1),
      reencapA_ccaEE_zero cleanCaseF (fun _ _ _ h => h.2.1),
      reencapA_prfEE_zero cleanCaseF (fun _ _ _ h => h.2.1)]
    dsimp only [N_DH, N_KEM, fgNumDH, fgNumKEM, ε_ecpk, ε_pk, ε_dh, δ, dhHit, ssHit, β,
      reencapBudget]
    simp only [Fintype.card_fin, ENNReal.toReal_zero]
    norm_num
  refine ⟨hReqs, reencapA_within, hAdv, hBind, hNonBind, ?_, ?_⟩
  · rw [hNonBind, hAdv]; norm_num
  · rw [hNonBind, hAdv, hBind]; norm_num

/-! ## Section 5: Fixture 5 — Necessity of the fault term `Pr[⊥]` under divergence -/

/-- Test-only FG hooks over `codeTypes` parameterised by `EntryPoints (List U8)`, using
deterministic dummy keys so reaching `E.initiate` invokes no opaque external axiom. -/
def fgDivHooks (E : EntryPoints (List U8)) :
    FGHooks codeTypes 1 1 Unit (RustOracleComp unifSpec) where
  setup :=
    let ec0 : EC codeTypes :=
      (⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
       ⟨.DjbPrivateKey (Array.repeat 32#usize 0#u8)⟩)
    let b0 : SSBatch codeTypes :=
      ⟨ec0, .ok (Slice.from [] (by scalar_tac)), pqRep fixturePQ,
        .ok (Slice.from [] (by scalar_tac))⟩
    pure (fun _ => ec0, fun _ _ => b0)
  openResp _ _ _ _ _ := pure none
  bobRun _ _ _ _ _ _ _ _ := pure none
  aliceRun _ _ ikU ltpkV B := do
    let ip : pqxdh.InitiatorParameters :=
      { our_identity_key_pair := identityKeyPairOf ⟨ikU.1, ikU.2⟩
        our_ephemeral_key_pair := ⟨ikU.1, ikU.2⟩
        their_identity_key := { public_key := ltpkV }
        their_signed_pre_key := B.signed
        their_one_time_pre_key := B.one
        their_ratchet_key := B.signed
        their_kyber_pre_key := B.kyber
        self_session := false }
    let (res, _) ← liftResult (E.initiate bufRng bufCryptoRng ip [])
    match res with
    | .Ok _ => pure none
    | .Err _ => pure none

/-- Test-only FG experiment parameterised by `EntryPoints (List U8)` reaching `E.initiate`. -/
def fgDivExp (E : EntryPoints (List U8)) (d : libsignal_core.address.DeviceId)
    (A : FGAdversary codeTypes 1 1) : RustOracleComp unifSpec Bool :=
  let prm : FGModelParams codeTypes 1 :=
    ⟨fun _ => (toyPrm d).a, (toyPrm d).version, (toyPrm d).tail, (toyPrm d).idEC, (toyPrm d).idPQ⟩
  AKE.FG.Exp (ProbCompLift.ofMonadLift (RustOracleComp unifSpec)) .initiatorOnly cleanPQXDH
    (fgSim prm codeDHNorm (fgDivHooks E)) A

/-- Matching total `ProbComp` model hooks whose `aliceRun` returns `none` without diverging. -/
def fgDivModelHooks : FGHooks codeTypes 1 1 Unit ProbComp where
  setup :=
    let ec0 : EC codeTypes :=
      (⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
       ⟨.DjbPrivateKey (Array.repeat 32#usize 0#u8)⟩)
    let b0 : SSBatch codeTypes :=
      ⟨ec0, .ok (Slice.from [] (by scalar_tac)), pqRep fixturePQ,
        .ok (Slice.from [] (by scalar_tac))⟩
    pure (fun _ => ec0, fun _ _ => b0)
  openResp _ _ _ _ _ := pure none
  bobRun _ _ _ _ _ _ _ _ := pure none
  aliceRun _ _ _ _ _ := pure none

/-- Adversary making a single `Send 0 0 (.init ...)` call that reaches `E.initiate`. -/
def divFGA : FGAdversary codeTypes 1 1 where
  run _ _ := do
    let _ ← query (spec := FGSpec 1 1)
      (Sum.inr (.send 0 0 (.init ⟨0, toyFittingBundle⟩)))
    pure false

private theorem rustDiv_bind {α β : Type} (f : α → RustOracleComp unifSpec β) :
    (RustOracleComp.div >>= f) = (RustOracleComp.div : RustOracleComp unifSpec β) := by
  apply ExceptT.ext
  rw [ExceptT.run_bind]
  simp [RustOracleComp.div, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run]

/-- **Fixture 5 (`fg_divergence_requires_fault_term`):** Substituting
`EntryPoints.alwaysDiverge` into the test-only FG experiment `fgDivExp` reaches `Result.div`,
yielding `Pr[⊥] = 1` and advantage `1 / 2`, while the corresponding total `ProbComp` experiment
has advantage `0` — showing that the additive `Pr[⊥]` fault term cannot be dropped when
divergence is reachable. -/
theorem fg_divergence_requires_fault_term (d : libsignal_core.address.DeviceId) :
    let prm : FGModelParams codeTypes 1 :=
      ⟨fun _ => (toyPrm d).a, (toyPrm d).version, (toyPrm d).tail, (toyPrm d).idEC, (toyPrm d).idPQ⟩
    rustRuntime.prFail (fgDivExp EntryPoints.alwaysDiverge d divFGA) = 1 ∧
    |(rustRuntime.evalDist (fgDivExp EntryPoints.alwaysDiverge d divFGA) {true}).toReal - 1 / 2| =
      1 / 2 ∧
    AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
      (fgSim prm codeDHNorm fgDivModelHooks) divFGA = 0 := by
  intro prm
  have hDivEq : fgDivExp EntryPoints.alwaysDiverge d divFGA =
      ((liftM ($ᵗ Bool : ProbComp Bool) : RustOracleComp unifSpec Bool) >>=
        fun _ => (RustOracleComp.div : RustOracleComp unifSpec Bool)) := by
    unfold fgDivExp AKE.FG.Exp AKE.FG.ExpWithEnv divFGA fgDivHooks
    simp only [fgSim, EntryPoints.alwaysDiverge, pure_bind, bind_assoc]
    refine congrArg (fun k =>
      ((ProbCompLift.ofMonadLift (RustOracleComp unifSpec)).liftProbComp ($ᵗ Bool)) >>= k)
      (funext fun btest => ?_)
    change (StateT.run (simulateQ _
      (liftM ((FGSpec 1 1).query (Sum.inr (.send 0 0 (.init ⟨0, toyFittingBundle⟩)))) >>=
        fun _ => pure false)) _) >>= _ = _
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fgOracleImpl_inr]
    simp only [AKE.FG.opImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_get, StateT.run_set, List.lookup, pure_bind, liftResult_div, rustDiv_bind]
  have hRunSupp : ∀ r ∈ support (fgDivExp EntryPoints.alwaysDiverge d divFGA).run,
      r = Except.error Fault.divergence := by
    intro r hr
    rw [hDivEq, ExceptT.run_bind, ExceptT.run_liftM, bind_map_left, mem_support_bind_iff] at hr
    obtain ⟨_, -, hr⟩ := hr
    simp only [RustOracleComp.div, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run,
      support_pure, Set.mem_singleton_iff] at hr
    exact hr
  have hFail : rustRuntime.prFail (fgDivExp EntryPoints.alwaysDiverge d divFGA) = 1 := by
    rw [probFailure_rustRuntime, prEvent_eq_one_iff]
    intro r hr
    rw [hRunSupp r hr]
    rfl
  have hOutZero :
      rustRuntime.evalDist (fgDivExp EntryPoints.alwaysDiverge d divFGA) {true} = 0 := by
    rw [probOutput_rustRuntime, prEvent_eq_zero_iff]
    intro r hr
    rw [hRunSupp r hr]
    intro h; cases h
  have hAdvHalf : |(rustRuntime.evalDist (fgDivExp EntryPoints.alwaysDiverge d divFGA)
      {true}).toReal - 1 / 2| = 1 / 2 := by
    rw [hOutZero, ENNReal.toReal_zero]
    norm_num
  have hModelZero : AKE.FG.advantage ProbCompRuntime.probComp .initiatorOnly cleanPQXDH
      (fgSim prm codeDHNorm fgDivModelHooks) divFGA = 0 := by
    unfold AKE.FG.advantage AKE.FG.Exp AKE.FG.ExpWithEnv divFGA fgDivModelHooks
    rw [ProbCompRuntime.probComp_evalDist, ← prEvent_eq_evalDist_singleton]
    simp only [ProbCompRuntime.probComp, ProbCompLift.id,
      fgSim, simQ_query_bind, fgOracleImpl_inr, AKE.FG.opImpl, simulateQ_pure, StateT.run_bind,
      StateT.run_get, StateT.run_set, StateT.run_pure, List.lookup, AKE.FG.sanitizeNewSession,
      AKE.FG.upsertSession, bind_assoc, pure_bind]
    let env0 : FGEnv codeTypes (Option (Slice U8)) 1 1 Unit :=
      ⟨fun _ => ⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
       fun _ _ => ⟨⟨.DjbPublicKey (Array.repeat 32#usize 0#u8)⟩,
         .ok (Slice.from [] (by scalar_tac)), fixturePQ.public_key,
         .ok (Slice.from [] (by scalar_tac))⟩,
       fun _ => false, fun _ _ _ => false,
       [((0, 0), ⟨0, some 0, .initiator, .rejected, .reduced, none, none, none, none, none,
         false, false, .empty⟩)], none⟩
    have hscore : ∀ btest : Bool, AKE.FG.score cleanPQXDH false btest env0 =
        decide (false = btest) := by
      intro btest
      unfold AKE.FG.score
      have hsnd : AKE.FG.sound env0 := by
        refine ⟨?_, ?_, ?_⟩
        · intro p₁ hp₁ p₂ hp₂ hne
          simp only [env0, List.mem_singleton] at hp₁ hp₂; subst hp₁ hp₂; exact absurd rfl hne
        · intro p₁ hp₁ p₂ hp₂ hne
          simp only [env0, List.mem_singleton] at hp₁ hp₂; subst hp₁ hp₂; exact absurd rfl hne
        · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12
          simp only [env0, List.mem_singleton] at hp₁ hp₂; subst hp₁ hp₂; exact absurd rfl h12
      have hnf : ¬ AKE.FG.fresh cleanPQXDH env0 := by
        simp [AKE.FG.fresh, env0]
      simp [hsnd, hnf]
    have hPr : Pr{let b ← (($ᵗ Bool : ProbComp Bool) >>= fun btest =>
        pure (AKE.FG.score cleanPQXDH false btest env0))}[b = true] = 1 / 2 := by
      simp_rw [hscore]
      have hmap : (($ᵗ Bool : ProbComp Bool) >>= fun btest => pure (decide (false = btest))) =
          (fun btest => decide (false = btest)) <$> ($ᵗ Bool : ProbComp Bool) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hmap, prEvent_map]
      exact prEvent_decide_false_eq_bool
    change |(Pr{let b ← (($ᵗ Bool : ProbComp Bool) >>= fun btest =>
      pure (AKE.FG.score cleanPQXDH false btest env0))}[b = true]).toReal - 1 / 2| = 0
    rw [hPr]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
    rw [hhalf, sub_self, abs_zero]
  exact ⟨hFail, hAdvHalf, hModelZero⟩

/-- Witness that `FGExtractedKEMContracts` is definitionally equal to the shared
`ExtractedKEMContracts` record at `P.toParams`. -/
theorem fg_kemContracts_eq_shared {Rand : Type} (P : FGParams Rand) (ε : ℝ) (δ : ℝ≥0) :
    FGExtractedKEMContracts P ε δ = ExtractedKEMContracts P.toParams ε δ :=
  rfl

/-! ## Section 6: Ephemeral KEM PRF and Case E `dhNorm` reduction triggers -/

/-- Helper: simulating a lifted `ProbComp` through `AEAD.withUnif impl` preserves the oracle
state and keeps the returned value in `support c`. -/
private theorem simQ_withUnif_liftM {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : ProbComp α) (sA : σ) (a : α) (sB : σ)
    (h : (a, sB) ∈ support ((simulateQ (AEAD.withUnif impl)
      (liftM c : OracleComp (unifSpec + spec) α)).run sA)) :
    a ∈ support c ∧ sB = sA := by
  induction c using OracleComp.inductionOn generalizing sA with
  | pure y =>
      simp only [liftM_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      injection h with ha hs; subst ha hs; exact ⟨by simp, rfl⟩
  | query_bind q k ih =>
      rw [liftM_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨⟨r, sM⟩, hr, hk⟩ := h
      have hqSim : (simulateQ (AEAD.withUnif impl)
          (liftM (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) :
            OracleComp (unifSpec + spec) (unifSpec.Range q))).run sA =
          (liftM (unifSpec.query q) : ProbComp (unifSpec.Range q)) >>=
            fun r' => pure (r', sA) := by
        change (simulateQ (AEAD.withUnif impl)
          (liftM ((unifSpec + spec).query (Sum.inl q)))).run sA = _
        rw [simulateQ_spec_query]
        rfl
      rw [hqSim, mem_support_bind_iff] at hr
      obtain ⟨r', hr', heq⟩ := hr
      simp only [support_pure, Set.mem_singleton_iff] at heq
      injection heq with hrEq hsM
      subst hrEq
      rw [hsM] at hk
      obtain ⟨hkA, hsB⟩ := ih r sA hk
      exact ⟨by rw [mem_support_bind_iff]; exact ⟨r, hr', hkA⟩, hsB⟩

/-- Helper: simulating a `ProbComp` lifted into `StateT σ' (OracleComp (unifSpec + spec))`
through `AEAD.withUnif impl` preserves both states and keeps the returned value in `support c`. -/
private theorem simQ_withUnif_stateLift_prob {ι σ σ' α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : ProbComp α)
    (stA : σ') (sA : σ) (a : α) (stB : σ') (sB : σ)
    (h : ((a, stB), sB) ∈ support ((simulateQ (AEAD.withUnif impl)
      ((liftM c : StateT σ' (OracleComp (unifSpec + spec)) α).run stA)).run sA)) :
    a ∈ support c ∧ stB = stA ∧ sB = sA := by
  have ⟨hp, hs⟩ := simQ_withUnif_liftM impl (c >>= fun x => pure (x, stA)) sA (a, stB) sB h
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨x, hx, heq⟩ := hp
  injection heq with hxa hst
  subst hxa hst
  exact ⟨hx, rfl, hs⟩

/-- Helper: simulating `liftM (liftProbSpec.liftProbComp c)` through `AEAD.withUnif impl`
preserves both states and keeps the returned value in `support c`. -/
private theorem simQ_withUnif_stateLift_liftProb {ι σ σ' α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : ProbComp α)
    (stA : σ') (sA : σ) (a : α) (stB : σ') (sB : σ)
    (h : ((a, stB), sB) ∈ support ((simulateQ (AEAD.withUnif impl)
      ((liftM ((liftProbSpec (spec := spec)).liftProbComp c) :
        StateT σ' (OracleComp (unifSpec + spec)) α).run stA)).run sA)) :
    a ∈ support c ∧ stB = stA ∧ sB = sA := by
  simp only [liftProbSpec, ProbCompLift.ofMonadLift, StateT.run_monadLift, monadLift_self,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨x, sM⟩, hx, hfin⟩ := h
  obtain ⟨hxc, rfl⟩ := simQ_withUnif_liftM impl c sA x sM hx
  injection hfin with h1 h2; injection h1 with hxa hst
  subst hxa hst h2
  exact ⟨hxc, rfl, rfl⟩

/-- Query budget for `prfRejInitA`: one responder create, one rejected responder deliver, one
initiator send, and one test query. -/
private def prfRejInitBudget : AKE.FG.Budget := ⟨1, 1, 1, 0, 0, 0, 1, 0⟩

/-- Adversary that creates full-mode responder `(1, 0)`, delivers a mode-mismatched wire so
`(1, 0)` transitions to `.rejected` / `.respDone`, then initiates `(0, 0)` on `(1, 0)`'s
original bundle and tests `(0, 0)`. -/
private def prfRejInitA : FGAdversary (fgToyTypes 4 Bool) 2 1 where
  run _ _ := do
    let (outB, _) ← query (spec := ToyFGSpec 4 Bool 2 1)
      (Sum.inr (.send 1 0 (.create 0 0 .full)))
    match outB with
    | .bundle B =>
        let badW : Wire (fgToyTypes 4 Bool) :=
          ⟨(), none, B.signedId, none, 0, 0, ()⟩
        let _ ← query (spec := ToyFGSpec 4 Bool 2 1)
          (Sum.inr (.send 1 0 (.deliver ⟨0, badW⟩)))
        let _ ← query (spec := ToyFGSpec 4 Bool 2 1)
          (Sum.inr (.send 0 0 (.init ⟨1, B⟩)))
        let _ ← query (spec := ToyFGSpec 4 Bool 2 1)
          (Sum.inr (.test 0 0))
        pure true
    | _ => pure false

private theorem isQueryBoundP_prfRejInitA
    (p : (ℕ ⊕ AKE.FG.Op (Fin 2) (Fin 1) (InitMsg (fgToyTypes 4 Bool) 2)
      (RespMsg (fgToyTypes 4 Bool) 2)) → Prop) [DecidablePred p]
    (cC cD cI cT : ℕ)
    (hC : p (Sum.inr (.send 1 0 (.create 0 0 .full))) → cC = 1)
    (hD : ∀ m, p (Sum.inr (.send 1 0 (.deliver m))) → cD = 1)
    (hI : ∀ m, p (Sum.inr (.send 0 0 (.init m))) → cI = 1)
    (hT : p (Sum.inr (.test 0 0)) → cT = 1) :
    ∀ ltpk sspk, (prfRejInitA.run ltpk sspk).IsQueryBoundP p (cC + cD + cI + cT) := by
  intro _ _
  have hStep : ∀ {α : Type} {i} {k : (ToyFGSpec 4 Bool 2 1).Range i →
      OracleComp (ToyFGSpec 4 Bool 2 1) α} (c rest : ℕ),
      (p i → c = 1) → (∀ x, (k x).IsQueryBoundP p rest) →
      (query (spec := ToyFGSpec 4 Bool 2 1) i >>= k).IsQueryBoundP p (c + rest) := by
    intro α i k c rest hc hk
    refine isQueryBoundP_query_bind_step (c + rest)
      (fun _ x => (hk x).mono (Nat.le_add_left rest c))
      (fun hp => ⟨rest, by rw [hc hp]; omega, hk⟩)
  dsimp only [prfRejInitA]
  have hEq : cC + cD + cI + cT = cC + (cD + (cI + cT)) := by omega
  rw [hEq]
  refine hStep cC _ hC fun x1 => ?_
  rcases x1 with ⟨outB, _⟩
  dsimp only
  cases outB <;> try (simp; done)
  refine hStep cD _ (hD _) fun _ =>
    hStep cI _ (hI _) fun _ => ?_
  rw [← Nat.add_zero cT]
  exact hStep cT 0 hT fun _ => by simp

private theorem prfRejInitA_within : prfRejInitA.Within prfRejInitBudget := by
  intro ltpk sspk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsInitSendQuery
      0 0 1 0 (by simp) (fun _ h => by simp at h) (fun _ _ => rfl) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsRespCreateQuery
      1 0 0 0 (fun _ => rfl) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsRespDeliverQuery
      0 1 0 0 (by simp) (fun _ _ => rfl) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsCorrLTQuery
      0 0 0 0 (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsCorrSSQuery
      0 0 0 0 (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsRevealQuery
      0 0 0 0 (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsTestQuery
      0 0 0 1 (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ => rfl) ltpk sspk
  · simpa [prfRejInitBudget] using isQueryBoundP_prfRejInitA AKE.FG.IsUnifQuery
      0 0 0 0 (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h) (by simp) ltpk sspk

/-- **Fixture 6a (`fg_prfEE_rejected_resp_triggers`):** After a mode-mismatched delivery
transitions the target responder `r*` (`(1, 0)`) to `.rejected` and `.respDone`, a subsequent
`cleanQCaseEE` initiator `(0, 0)` on `r*`'s original bundle still triggers `fgPrfRedEECore`
(`chalUsed = true`), so `fgPrfRed52_EE` outputs `true` with probability `1` in real `GenPRFExp`. -/
theorem fg_prfEE_rejected_resp_triggers :
    let o := fgToyOps 4 (false : Bool)
    let prm := fgToyPrm 4 (Key := Bool) 2
    prfRejInitA.Within prfRejInitBudget ∧
    (∀ (st : FGSimState (fgToyTypes 4 Bool) (Fin 4) 2 1 (Option (Fin 4))) (b' : Bool),
      fgDistOutput cleanPQXDHQ cleanQCaseEE b' st = true →
      st.chalUsed = true ∧
        ∃ id π, st.env.testSess = some id ∧ st.env.sessions.lookup id = some π ∧
          cleanQCaseEE st.env id π) ∧
    Pr{let b ← Protocols.Models.PQXDHGen.UAKE.GenPRFExp o fgToyGood (fgToyEnc 4)
        (fgPrfRed52_EE o prm id prfRejInitA prfRejInitBudget) true}[b = true] = 1 := by
  intro o prm
  refine ⟨prfRejInitA_within, ?_, ?_⟩
  · intro st b' h
    unfold fgDistOutput at h
    cases hc : st.chalUsed
    · simp [hc] at h
    · simp only [hc, Bool.true_and] at h
      split_ifs at h with hflag
      cases hcs : st.chalSessId with
      | none => simp [hcs] at h
      | some id =>
          simp only [hcs] at h
          split_ifs at h with hts
          cases hlu : st.env.sessions.lookup id with
          | none => simp [hlu] at h
          | some π =>
              simp only [hlu] at h
              split_ifs at h with hcond
              exact ⟨rfl, id, π, hts, hlu, hcond.2.2⟩
  · apply prEvent_eq_one_of_support_true
    intro res hres
    unfold Protocols.Models.PQXDHGen.UAKE.GenPRFExp at hres
    simp only [StateT.run', mem_support_bind_iff, support_map, Set.mem_image] at hres
    obtain ⟨k, -, ⟨out, sFin⟩, hx, rfl⟩ := hres
    change (out, sFin) ∈ support ((simulateQ
      (AEAD.withUnif (Protocols.Models.PQXDHGen.UAKE.gprfImpl o fgToyGood (fgToyEnc 4) k true))
      (fgPrfRed52_EE o prm id prfRejInitA prfRejInitBudget).run).run []) at hx
    set impl := AEAD.withUnif
      (Protocols.Models.PQXDHGen.UAKE.gprfImpl o fgToyGood (fgToyEnc 4) k true)
    dsimp only [fgPrfRed52_EE, fgPrfRedEECore] at hx
    simp only [show ¬ ((2 : ℕ) = 0 ∨ prfRejInitBudget.initSends = 0 ∨
      prfRejInitBudget.respCreates = 0) by decide, ↓reduceDIte,
      simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
    obtain ⟨⟨rStar, s1⟩, hr1, ⟨iStar, s2⟩, hr2, ⟨tgt, s3⟩, hr3,
      ⟨⟨lts, sss⟩, s4⟩, hr4, ⟨⟨b', st⟩, s5⟩, hrun, hfin⟩ := hx
    have hrStar : rStar.val = 0 := Nat.lt_one_iff.mp rStar.isLt
    have hiStar : iStar.val = 0 := Nat.lt_one_iff.mp iStar.isLt
    obtain ⟨-, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr1
    obtain ⟨-, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr2
    obtain ⟨hTgtS, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr3
    obtain ⟨hSetupS, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr4
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
    simp only [o, fgToyOps, support_map, Set.mem_image] at hTgtS
    obtain ⟨kTgt, -, rfl⟩ := hTgtS
    obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hSetupS
    have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
    obtain ⟨-, hSpkSig1, -, -⟩ := hSssEq 1 0
    have step : ∀ {β : Type}
        {H : FGSimHooks (fgToyTypes 4 Bool) (Fin 4) 2 1 (Option (Fin 4))
          (OracleComp (Protocols.Models.PQXDHGen.UAKE.GPRFSpec (fgToyTypes 4 Bool)))}
        (op) (cont : _ → OracleComp (ToyFGSpec 4 Bool 2 1) β)
        (stA : FGSimState (fgToyTypes 4 Bool) (Fin 4) 2 1 (Option (Fin 4)))
        (sA : List _),
        ∀ r, r ∈ support ((simulateQ impl ((simulateQ
          (fgSimOpImpl liftProbSpec prm id H lts sss false)
          (query (spec := ToyFGSpec 4 Bool 2 1) (Sum.inr op) >>= cont)).run stA)).run sA) →
        ∃ a stB sB,
          ((a, stB), sB) ∈ support ((simulateQ impl (((fgSimOpImpl liftProbSpec
            prm id H lts sss false) (Sum.inr op)).run stA)).run sA) ∧
          r ∈ support ((simulateQ impl ((simulateQ
            (fgSimOpImpl liftProbSpec prm id H lts sss false)
            (cont a)).run stB)).run sB) := by
      intro β H op cont stA sA r h
      rw [simQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
      obtain ⟨⟨⟨a, stB⟩, sB⟩, h1, h2⟩ := h
      exact ⟨a, stB, sB, h1, h2⟩
    unfold runFGSim at hrun
    dsimp only [prfRejInitA] at hrun
    -- Step 1: create responder `(1, 0)` at `respCount = 0 = rStar.val` (plants `tgt`).
    obtain ⟨⟨outB, _⟩, st1, sA1, hq1, hrun1⟩ := step _ _ _ _ _ hrun
    simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init, StateT.run_bind, StateT.run_get,
      List.lookup, pure_bind, hSpkSig1, hrStar, and_self, ↓reduceIte,
      simulateQ_bind, bind_assoc] at hq1
    erw [mem_support_bind_iff] at hq1
    obtain ⟨⟨⟨opk, st1a⟩, sA1a⟩, hopk, hq1⟩ := hq1
    obtain ⟨hOpkS, rfl, rfl⟩ := simQ_withUnif_stateLift_prob _ _ _ _ _ _ _ hopk
    simp only [o, fgToyOps, support_map, Set.mem_image] at hOpkS
    obtain ⟨op, -, rfl⟩ := hOpkS
    erw [mem_support_bind_iff] at hq1
    obtain ⟨⟨⟨sigAns, st1b⟩, sA1b⟩, hsig, hq1⟩ := hq1
    obtain ⟨hSigS, rfl, rfl⟩ := simQ_withUnif_stateLift_prob _ _ _ _ _ _ _ hsig
    simp only [o, fgToyOps, support_pure, Set.mem_singleton_iff] at hSigS
    subst hSigS
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
      Option.isSome_some, show (AKE.FG.HandshakeType.full == .full) = true from rfl,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession,
      simulateQ_pure] at hq1
    injection hq1 with h1 hsA1; injection h1 with h1p hst1; injection h1p with houtB _
    subst houtB hst1 hsA1
    -- Step 2: deliver mode-mismatched wire (`oneId := none`), moving `(1, 0)` to `.respDone`.
    obtain ⟨_, st2, sA2, hq2, hrun2⟩ := step _ _ _ _ _ hrun1
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
      pure_bind, List.lookup, beq_self_eq_true, Option.isSome_none, Option.isSome_some,
      show (false != true) = true from rfl, ↓reduceIte, AKE.FG.upsertSession] at hq2
    injection hq2 with h2 hsA2; injection h2 with _ hst2; subst hst2 hsA2
    -- Step 3: initiate `(0, 0)` on `B`; despite `(1, 0)` being `.respDone`, `B.kyber = kTgt`
    -- triggers `fgPrfQ` and sets `chalUsed := true`.
    obtain ⟨_, st3, sA3, hq3, hrun3⟩ := step _ _ _ _ _ hrun2
    have hPubOk : fgAlicePublicOk o prm 0 1 (lts 0) (lts 1).1
        (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨some (op, op), (kTgt, kTgt), ((lts 1).2, (true, kTgt))⟩) = true := by
      simp [fgAlicePublicOk, o, fgToyOps, fgBundleOf, hLts1, Except.toBool]
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
      List.lookup, pure_bind, hiStar,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
      hPubOk, decide_true, Bool.not_false, Bool.and_self,
      simulateQ_bind, bind_assoc] at hq3
    erw [mem_support_bind_iff] at hq3
    obtain ⟨⟨⟨⟨keyA, encA⟩, st3a⟩, sA3a⟩, hdraw, hq3⟩ := hq3
    obtain ⟨hDrawS, rfl, rfl⟩ := simQ_withUnif_stateLift_prob _ _ _ _ _ _ _ hdraw
    simp only [o, fgToyOps_aliceDraw, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hDrawS
    obtain ⟨ekA, -, ssA, -, heqDraw⟩ := hDrawS
    injection heqDraw with hKeyA hEncA; subst hKeyA hEncA
    simp only [fgBundleOf, Option.map_some, Option.isSome_some, decide_true, Bool.and_self,
      ↓reduceIte, o, fgToyOps, Option.mapM_some,
      show (some <$> (Except.ok (false, ekA + op) : Except Unit (Bool × Fin 4))) =
        Except.ok (some (false, ekA + op)) from rfl] at hq3
    erw [mem_support_bind_iff] at hq3
    obtain ⟨⟨⟨av?, st3b⟩, sA3b⟩, hAl, hq3⟩ := hq3
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind,
      simulateQ_bind, bind_assoc] at hAl
    erw [mem_support_bind_iff] at hAl
    obtain ⟨⟨k?, sA3c⟩, hprfQ, hAl⟩ := hAl
    change (k?, sA3c) ∈ support ((simulateQ impl
      (query (spec := Protocols.Models.PQXDHGen.UAKE.GPRFSpec (fgToyTypes 4 Bool))
        (Sum.inr _))).run _) at hprfQ
    rw [simQ_query] at hprfQ
    simp only [impl, AEAD.withUnif, Protocols.Models.PQXDHGen.UAKE.gprfImpl, QueryImpl.add_apply,
      Protocols.Models.PQXDHGen.UAKE.goodIn, fgToyGood, o, fgToyOps, Except.toOption,
      implies_true, true_and, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hprfQ
    injection hprfQ with hk? hsA3c; subst hk? hsA3c
    have hAlOk : fgAliceTry { o with derive := fun _ _ _ _ _ => .ok ⟨false, false, 0, false⟩ } prm
        0 1 (lts 0) (lts 1).1
        (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨some (op, op), (kTgt, kTgt), ((lts 1).2, (true, kTgt))⟩)
        (.ok (ekA, ekA)) (.ok ((false, ssA), (kTgt, false, ssA))) =
      .ok ⟨⟨lts 0, (ekA, ekA), (lts 1).1, (sss 1 0).spk.1, some op, (sss 1 0).spk.1, kTgt, false⟩,
        ⟨false, false, 0, false⟩, (kTgt, false, ssA)⟩ := by
      unfold fgAliceTry Protocols.Models.PQXDHGen.aliceStep Protocols.Models.PQXDHGen.aliceCore
      simp [o, fgToyOps, fgBundleOf, hLts1, liftExcept, ExceptT.run, ExceptT.mk]
      rfl
    dsimp only [o, fgToyOps, fgBundleOf, Option.map_some] at hAlOk
    dsimp only at hAl
    rw [hAlOk] at hAl
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
      simulateQ_pure] at hAl
    injection hAl with hAl1 hsA3b; injection hAl1 with hav? hst3b; subst hav? hst3b hsA3b
    simp only [StateT.run_bind, StateT.run_set, pure_bind,
      ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
      show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide] at hq3
    injection hq3 with h3 hsA3; injection h3 with _ hst3; subst hst3 hsA3
    -- Step 4: test `(0, 0)` and finish.
    obtain ⟨_, st4, sA4, hq4, hrun4⟩ := step _ _ _ _ _ hrun3
    simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
      List.lookup, pure_bind,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
      Option.isSome_none, Bool.false_eq_true, and_self, ↓reduceIte,
      simulateQ_bind, bind_assoc] at hq4
    erw [mem_support_bind_iff] at hq4
    obtain ⟨⟨⟨_, st4a⟩, sA4a⟩, htk, hq4⟩ := hq4
    obtain ⟨-, rfl, rfl⟩ := simQ_withUnif_stateLift_liftProb _ _ _ _ _ _ _ htk
    simp only [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure] at hq4
    injection hq4 with h4 hsA4; injection h4 with _ hst4; subst hst4 hsA4
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrun4
    injection hrun4 with hfin4 _; injection hfin4 with hb' hstFin
    rw [hb']
    -- Evaluate `fgDistOutput`: `st.chalUsed = true`, `sound`, `fresh cleanPQXDHQ`, `cleanQCaseEE`.
    have hSound : AKE.FG.sound st.env := by
      rw [hstFin]
      refine ⟨?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · cases hs₁
        · cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · exact absurd rfl hne
        · cases hs₁
        · cases hs₂
        · exact absurd rfl hne
      · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23 _ _ _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
          rcases hp₃ with rfl | rfl <;>
          first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
    let π0 : FGSession (fgToyTypes 4 Bool) (Fin 4) 2 1 (Option (Fin 4)) :=
      ⟨0, some 1, .initiator, .accepted, .full,
        some ⟨0, 1, id (lts 0).1, id (lts 1).1, id (sss 1 0).spk.1, none,
          some (id op, kTgt), id ekA, (kTgt, false, ssA)⟩,
        some ⟨1, id (lts 1).1, id (sss 1 0).spk.1, none, some (id op, kTgt)⟩,
        some ((sss 1 0).spk.1, none), some (op, kTgt),
        some (tripleOf ⟨false, false, 0, false⟩), false, false, .empty⟩
    have hCleanQ : cleanQCaseEE st.env (0, 0) π0 := by
      rw [hstFin]
      refine ⟨Or.inl ⟨rfl, ?_⟩, rfl⟩
      refine ⟨((1, 0), _), List.mem_cons_self, show ((1 : Fin 2), 0) ≠ (0, 0) by decide,
        rfl, rfl, rfl⟩
    have hFresh : AKE.FG.fresh cleanPQXDHQ st.env := by
      refine ⟨(0, 0), π0, by rw [hstFin], ?_, rfl, rfl, ?_, hCleanQ.1⟩
      · rw [hstFin]
        simp [π0, List.lookup, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl]
      · rw [hstFin]; intro p hp hne ⟨s, _, hps⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · cases hps
        · exact absurd rfl hne
    rw [hstFin] at hSound hFresh hCleanQ ⊢
    dsimp only
    simp only [fgDistOutput, List.lookup,
      show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact absurd ⟨hSound, hFresh, hCleanQ⟩ h

/-- Toy `Ops` over `Fin 4` whose agreement depends only on `pk % 2`, with canonical keys `0, 1`. -/
private def dhNormToyOps : Ops (fgToyTypes 4 Bool) :=
  { fgToyOps 4 false with
    agree := fun _ pk => .ok (false, ⟨pk.val % 2, by omega⟩)
    canonical := fun pk => decide (pk.val < 2) }

/-- Toy agreement normalisation `pk ↦ pk % 2` on `Fin 4`. -/
private def dhNormToy (pk : Fin 4) : ℕ := pk.val % 2

private theorem dhNormToy_spec : DHNormSpec dhNormToyOps (fun _ => True) dhNormToy where
  agree_eq_of_norm := by
    intro x Y Z _ h
    simp only [dhNormToyOps, dhNormToy] at *
    simp [h]
  norm_eq_of_agree_ok := by
    intro x Y Z dd _ h1 h2
    simp only [dhNormToyOps, dhNormToy] at *
    rw [← h2] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h1
    exact h1
  inj_canonical := by decide

/-- Query budget for `odhNormSubA`: one LT corruption, one responder create, one initiator send,
and one test query. -/
private def odhNormSubBudget : AKE.FG.Budget := ⟨1, 1, 0, 1, 0, 0, 1, 0⟩

/-- Adversary that corrupts responder `1`'s long-term key (placing the session in Case E),
creates full-mode responder `(1, 0)`, substitutes the non-equal `dhNorm`-equivalent one-time key
`bpub + 2` into the bundle, initiates `(0, 0)`, and tests `(0, 0)`. -/
private def odhNormSubA : FGAdversary (fgToyTypes 4 Bool) 2 1 where
  run _ _ := do
    let _ ← query (spec := ToyFGSpec 4 Bool 2 1) (Sum.inr (.corruptLT 1))
    let (outB, _) ← query (spec := ToyFGSpec 4 Bool 2 1)
      (Sum.inr (.send 1 0 (.create 0 0 .full)))
    match outB with
    | .bundle B =>
        let B' : Bundle (fgToyTypes 4 Bool) := { B with one := B.one.map (· + 2) }
        let _ ← query (spec := ToyFGSpec 4 Bool 2 1)
          (Sum.inr (.send 0 0 (.init ⟨1, B'⟩)))
        let _ ← query (spec := ToyFGSpec 4 Bool 2 1)
          (Sum.inr (.test 0 0))
        pure true
    | _ => pure false

private theorem isQueryBoundP_odhNormSubA
    (p : (ℕ ⊕ AKE.FG.Op (Fin 2) (Fin 1) (InitMsg (fgToyTypes 4 Bool) 2)
      (RespMsg (fgToyTypes 4 Bool) 2)) → Prop) [DecidablePred p]
    (cLT cC cI cT : ℕ)
    (hLT : p (Sum.inr (.corruptLT 1)) → cLT = 1)
    (hC : p (Sum.inr (.send 1 0 (.create 0 0 .full))) → cC = 1)
    (hI : ∀ m, p (Sum.inr (.send 0 0 (.init m))) → cI = 1)
    (hT : p (Sum.inr (.test 0 0)) → cT = 1) :
    ∀ ltpk sspk, (odhNormSubA.run ltpk sspk).IsQueryBoundP p (cLT + cC + cI + cT) := by
  intro _ _
  have hStep : ∀ {α : Type} {i} {k : (ToyFGSpec 4 Bool 2 1).Range i →
      OracleComp (ToyFGSpec 4 Bool 2 1) α} (c rest : ℕ),
      (p i → c = 1) → (∀ x, (k x).IsQueryBoundP p rest) →
      (query (spec := ToyFGSpec 4 Bool 2 1) i >>= k).IsQueryBoundP p (c + rest) := by
    intro α i k c rest hc hk
    refine isQueryBoundP_query_bind_step (c + rest)
      (fun _ x => (hk x).mono (Nat.le_add_left rest c))
      (fun hp => ⟨rest, by rw [hc hp]; omega, hk⟩)
  dsimp only [odhNormSubA]
  have hEq : cLT + cC + cI + cT = cLT + (cC + (cI + cT)) := by omega
  rw [hEq]
  refine hStep cLT _ hLT fun _ =>
    hStep cC _ hC fun x1 => ?_
  rcases x1 with ⟨outB, _⟩
  dsimp only
  cases outB <;> try (simp; done)
  refine hStep cI _ (hI _) fun _ => ?_
  rw [← Nat.add_zero cT]
  exact hStep cT 0 hT fun _ => by simp

private theorem odhNormSubA_within : odhNormSubA.Within odhNormSubBudget := by
  intro ltpk sspk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsInitSendQuery
      0 0 1 0 (by simp) (by simp) (fun _ _ => rfl) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsRespCreateQuery
      0 1 0 0 (by simp) (fun _ => rfl) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsRespDeliverQuery
      0 0 0 0 (by simp) (by simp) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsCorrLTQuery
      1 0 0 0 (fun _ => rfl) (by simp) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsCorrSSQuery
      0 0 0 0 (by simp) (by simp) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsRevealQuery
      0 0 0 0 (by simp) (by simp) (fun _ h => by simp at h) (by simp) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsTestQuery
      0 0 0 1 (by simp) (by simp) (fun _ h => by simp at h) (fun _ => rfl) ltpk sspk
  · simpa [odhNormSubBudget] using isQueryBoundP_odhNormSubA AKE.FG.IsUnifQuery
      0 0 0 0 (by simp) (by simp) (fun _ h => by simp at h) (by simp) ltpk sspk

/-- **Fixture 6b (`fg_odhEE_dhNorm_equiv_triggers`):** Under `DHNormSpec` (`dhNormToy`),
substituting a non-equal `dhNorm`-equivalent one-time key `bpub + 2 ≠ bpub` preserves `cid`
partnering and Case E (`cleanCaseE`), misses a raw equality check, and triggers
`fgOdhRed_EE_peer` (`chalUsed = true`) so real `GenSlotODHExp .dh4 false` outputs `true` with
probability `1`. -/
theorem fg_odhEE_dhNorm_equiv_triggers :
    let prm := fgToyPrm 4 (Key := Bool) 2
    DHNormSpec dhNormToyOps (fun _ => True) dhNormToy ∧
    odhNormSubA.Within odhNormSubBudget ∧
    (∀ bpub : Fin 4,
      bpub + 2 ≠ bpub ∧
      dhNormToy (bpub + 2) = dhNormToy bpub ∧
      decide ((some (bpub + 2) : Option (Fin 4)) = some bpub) = false ∧
      decide ((some (bpub + 2) : Option (Fin 4)).map dhNormToy = some (dhNormToy bpub)) = true) ∧
    Pr{let b ← GenSlotODHExp .dh4 false dhNormToyOps fgToyGood
        (fgOdhRed_EE_peer dhNormToyOps prm dhNormToy odhNormSubA odhNormSubBudget) true}[b = true] =
      1 := by
  intro prm
  have hNorm : ∀ bpub : Fin 4,
      bpub + 2 ≠ bpub ∧
      dhNormToy (bpub + 2) = dhNormToy bpub ∧
      decide ((some (bpub + 2) : Option (Fin 4)) = some bpub) = false ∧
      decide ((some (bpub + 2) : Option (Fin 4)).map dhNormToy = some (dhNormToy bpub)) = true := by
    intro bpub; fin_cases bpub <;> decide
  refine ⟨dhNormToy_spec, odhNormSubA_within, hNorm, ?_⟩
  apply prEvent_eq_one_of_support_true
  intro res hres
  unfold GenSlotODHExp at hres
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
  obtain ⟨b, hb, ⟨out, sFin⟩, hx, rfl⟩ := hres
  simp only [dhNormToyOps, fgToyOps, support_map, Set.mem_image] at hb
  obtain ⟨bval, -, rfl⟩ := hb
  set impl := AEAD.withUnif (slotODHImpl .dh4 false dhNormToyOps fgToyGood (bval, bval) true)
  dsimp only [fgOdhRed_EE_peer] at hx
  simp only [show ¬ ((2 : ℕ) = 0 ∨ odhNormSubBudget.initSends = 0 ∨
    odhNormSubBudget.respCreates = 0) by decide, ↓reduceDIte,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨rStar, s1⟩, hr1, ⟨iStar, s2⟩, hr2, ⟨dummyEC, s3⟩, hr3,
    ⟨⟨lts, sss⟩, s4⟩, hr4, ⟨⟨b', st⟩, s5⟩, hrun, hfin⟩ := hx
  have hrStar : rStar.val = 0 := Nat.lt_one_iff.mp rStar.isLt
  have hiStar : iStar.val = 0 := Nat.lt_one_iff.mp iStar.isLt
  obtain ⟨-, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr1
  obtain ⟨-, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr2
  obtain ⟨-, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr3
  obtain ⟨hSetupS, rfl⟩ := simQ_withUnif_liftM _ _ _ _ _ hr4
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hfin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfin
  obtain ⟨hLtsEq, hSssEq⟩ := fgToy_setup_support false hSetupS
  have hLts1 : (lts 1).1 = (lts 1).2 := hLtsEq 1
  obtain ⟨-, hSpkSig1, -, -⟩ := hSssEq 1 0
  have step : ∀ {β : Type}
      {H : FGSimHooks (fgToyTypes 4 Bool) ℕ 2 1 Bool
        (OracleComp (SlotSpec (fgToyTypes 4 Bool) .dh4))}
      (op) (cont : _ → OracleComp (ToyFGSpec 4 Bool 2 1) β)
      (stA : FGSimState (fgToyTypes 4 Bool) ℕ 2 1 Bool)
      (sA : Protocols.Models.PQXDHGen.UAKE.GODHState _),
      ∀ r, r ∈ support ((simulateQ impl ((simulateQ
        (fgSimOpImpl liftProbSpec prm dhNormToy H lts sss false)
        (query (spec := ToyFGSpec 4 Bool 2 1) (Sum.inr op) >>= cont)).run stA)).run sA) →
      ∃ a stB sB,
        ((a, stB), sB) ∈ support ((simulateQ impl (((fgSimOpImpl liftProbSpec
          prm dhNormToy H lts sss false) (Sum.inr op)).run stA)).run sA) ∧
        r ∈ support ((simulateQ impl ((simulateQ
          (fgSimOpImpl liftProbSpec prm dhNormToy H lts sss false)
          (cont a)).run stB)).run sB) := by
    intro β H op cont stA sA r h
    rw [simQ_query_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨⟨a, stB⟩, sB⟩, h1, h2⟩ := h
    exact ⟨a, stB, sB, h1, h2⟩
  unfold runFGSim at hrun
  dsimp only [odhNormSubA] at hrun
  -- Step 1: corruptLT 1.
  obtain ⟨_, st1, sA1, hq1, hrun1⟩ := step _ _ _ _ _ hrun
  simp only [fgSimOpImpl, QueryImpl.add_apply, FGSimState.init] at hq1
  injection hq1 with h1 hsA1; injection h1 with _ hst1; subst hst1 hsA1
  -- Step 2: create responder `(1, 0)` planting `bval` as `opk`.
  obtain ⟨⟨outB, _⟩, st2, sA2, hq2, hrun2⟩ := step _ _ _ _ _ hrun1
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
    List.lookup, pure_bind, hSpkSig1, hrStar, and_self, ↓reduceIte,
    simulateQ_bind, bind_assoc] at hq2
  erw [mem_support_bind_iff] at hq2
  obtain ⟨⟨⟨pq, st2a⟩, sA2a⟩, hpq, hq2⟩ := hq2
  obtain ⟨hPqS, rfl, rfl⟩ := simQ_withUnif_stateLift_prob _ _ _ _ _ _ _ hpq
  simp only [dhNormToyOps, fgToyOps, support_map, Set.mem_image] at hPqS
  obtain ⟨kPq, -, rfl⟩ := hPqS
  erw [mem_support_bind_iff] at hq2
  obtain ⟨⟨⟨sigAns, st2b⟩, sA2b⟩, hsig, hq2⟩ := hq2
  obtain ⟨hSigS, rfl, rfl⟩ := simQ_withUnif_stateLift_prob _ _ _ _ _ _ _ hsig
  simp only [dhNormToyOps, fgToyOps, support_pure, Set.mem_singleton_iff] at hSigS
  subst hSigS
  simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    Option.isSome_some, show (AKE.FG.HandshakeType.full == .full) = true from rfl,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, AKE.FG.upsertSession,
    simulateQ_pure] at hq2
  injection hq2 with h2 hsA2; injection h2 with h2p hst2; injection h2p with houtB _
  subst houtB hst2 hsA2
  -- Step 3: initiate `(0, 0)` with `B'.one = some (bval + 2)` (`bval + 2 ≠ bval`, same `dhNorm`).
  obtain ⟨_, st3, sA3, hq3, hrun3⟩ := step _ _ _ _ _ hrun2
  have hPubOk : fgAlicePublicOk dhNormToyOps prm 0 1 (lts 0) (lts 1).1
      { fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨some (bval, dummyEC.2), (kPq, kPq), ((lts 1).2, (true, kPq))⟩ with
        one := Option.map (· + 2) (fgBundleOf prm (lts 1).1 (sss 1 0).spk.1
          ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨some (bval, dummyEC.2), (kPq, kPq), ((lts 1).2, (true, kPq))⟩).one } = true := by
    simp [fgAlicePublicOk, dhNormToyOps, fgToyOps, fgBundleOf, hLts1, Except.toBool]
  have hNormEq : dhNormToy (bval + 2) = dhNormToy bval := (hNorm bval).2.1
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
    List.lookup, pure_bind, hiStar,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
    hPubOk, decide_true, Bool.not_false, Bool.and_self] at hq3
  simp only [fgBundleOf, Option.map_some, Option.isSome_some, hNormEq, decide_true, Bool.and_self,
    ↓reduceIte, dhNormToyOps, fgToyOps, StateT.run_bind, StateT.run_monadLift, monadLift_self,
    pure_bind, simulateQ_bind, bind_assoc] at hq3
  erw [mem_support_bind_iff] at hq3
  obtain ⟨⟨r?, sA3a⟩, hchal, hq3⟩ := hq3
  change (r?, sA3a) ∈ support ((simulateQ impl
    (query (spec := SlotSpec (fgToyTypes 4 Bool) .dh4)
      (Sum.inr (Sum.inr (Sum.inl _))))).run _) at hchal
  rw [simQ_query] at hchal
  simp only [impl, AEAD.withUnif, slotODHImpl, QueryImpl.add_apply, fgToyGood,
    StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, dhNormToyOps, fgToyOps_aliceDraw,
    bind_assoc, pure_bind, mem_support_bind_iff] at hchal
  obtain ⟨ekA, -, ssA, -, hchal⟩ := hchal
  simp only [fgToyOps, Except.toOption, Option.bind_eq_bind, Option.bind,
    List.not_mem_nil, decide_false] at hchal
  injection hchal with hr? hsA3a; subst hr? hsA3a
  have hAlOk : fgAliceTry
      { dhNormToyOps with derive := fun _ _ _ _ _ => .ok ⟨false, false, 0, false⟩ }
      prm 0 1 (lts 0) (lts 1).1
      { fgBundleOf prm (lts 1).1 (sss 1 0).spk.1 ((lts 1).2, (false, (sss 1 0).spk.1))
          ⟨some (bval, dummyEC.2), (kPq, kPq), ((lts 1).2, (true, kPq))⟩ with
        one := some (bval + 2) }
      (.ok (ekA, dummyEC.2)) (.ok ((false, ssA), (kPq, false, ssA))) =
    .ok ⟨⟨lts 0, (ekA, dummyEC.2), (lts 1).1, (sss 1 0).spk.1, some (bval + 2),
      (sss 1 0).spk.1, kPq, false⟩, ⟨false, false, 0, false⟩, (kPq, false, ssA)⟩ := by
    unfold fgAliceTry Protocols.Models.PQXDHGen.aliceStep Protocols.Models.PQXDHGen.aliceCore
    simp [dhNormToyOps, fgToyOps, fgBundleOf, hLts1, liftExcept, ExceptT.run, ExceptT.mk]
    rfl
  dsimp only [dhNormToyOps, fgToyOps, fgBundleOf, Option.map_some] at hAlOk
  dsimp only at hq3
  rw [hAlOk] at hq3
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_set, StateT.run_pure, pure_bind,
    simulateQ_pure, ↓reduceIte, AKE.FG.sanitizeNewSession, AKE.FG.upsertSession,
    show ((1 : Fin 2), 0) ≠ ((0 : Fin 2), 0) by decide] at hq3
  injection hq3 with h3 hsA3; injection h3 with _ hst3; subst hst3 hsA3
  -- Step 4: test `(0, 0)` and finish.
  obtain ⟨_, st4, sA4, hq4, hrun4⟩ := step _ _ _ _ _ hrun3
  simp only [fgSimOpImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_get,
    List.lookup, pure_bind,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl, beq_self_eq_true,
    Option.isSome_none, Bool.false_eq_true, and_self, ↓reduceIte,
    simulateQ_bind, bind_assoc] at hq4
  erw [mem_support_bind_iff] at hq4
  obtain ⟨⟨⟨_, st4a⟩, sA4a⟩, htk, hq4⟩ := hq4
  obtain ⟨-, rfl, rfl⟩ := simQ_withUnif_stateLift_liftProb _ _ _ _ _ _ _ htk
  simp only [StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure] at hq4
  injection hq4 with h4 hsA4; injection h4 with _ hst4; subst hst4 hsA4
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hrun4
  injection hrun4 with hfin4 hsFin; injection hfin4 with hb' hstFin
  rw [hb', hsFin]
  -- Evaluate `fgDistOutput cleanPQXDH cleanCaseE true st && !false`.
  have hSound : AKE.FG.sound st.env := by
    rw [hstFin]
    refine ⟨?_, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · cases hs₁
      · cases hs₂
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ hne s hs₁ hs₂ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · cases hs₁
      · cases hs₂
      · exact absurd rfl hne
    · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23 _ _ _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂ hp₃
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        rcases hp₃ with rfl | rfl <;>
        first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
  let π0 : FGSession (fgToyTypes 4 Bool) ℕ 2 1 Bool :=
    ⟨0, some 1, .initiator, .accepted, .full,
      some ⟨0, 1, dhNormToy (lts 0).1, dhNormToy (lts 1).1, dhNormToy (sss 1 0).spk.1, none,
        some (dhNormToy bval, kPq), dhNormToy ekA, (kPq, false, ssA)⟩,
      some ⟨1, dhNormToy (lts 1).1, dhNormToy (sss 1 0).spk.1, none,
        some (dhNormToy bval, kPq)⟩,
      some ((sss 1 0).spk.1, none), some (bval + 2, kPq),
      some (tripleOf ⟨false, false, 0, false⟩), false, true, .empty⟩
  have hCaseE : cleanCaseE st.env (0, 0) π0 := by
    rw [hstFin]
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · exact Or.inl ⟨rfl, ((1, 0), _), List.mem_cons_self, show ((1 : Fin 2), 0) ≠ (0, 0) by decide,
        rfl, rfl, rfl⟩
    · rintro (⟨-, -, -, hpc⟩ | ⟨hr, -⟩)
      · cases hpc
      · cases hr
    · rintro (⟨-, v, hv, hnc⟩ | ⟨hr, -⟩)
      · injection hv with hv; subst hv; simp at hnc
      · cases hr
    · rintro (⟨-, -, -, hpc, -⟩ | ⟨hr, -⟩)
      · cases hpc
      · cases hr
  have hFresh : AKE.FG.fresh cleanPQXDH st.env := by
    refine ⟨(0, 0), π0, by rw [hstFin], ?_, rfl, rfl, ?_, Or.inr (Or.inl hCaseE.1)⟩
    · rw [hstFin]
      simp [π0, List.lookup, show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl]
    · rw [hstFin]; intro p hp hne ⟨s, _, hps⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · cases hps
      · exact absurd rfl hne
  rw [hstFin] at hSound hFresh hCaseE ⊢
  dsimp only
  simp only [fgDistOutput, List.lookup,
    show (((0 : Fin 2), 0) == ((1 : Fin 2), 0)) = false from rfl,
    beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.and_true, ↓reduceIte]
  split_ifs with h
  · rfl
  · exact absurd ⟨hSound, hFresh, hCaseE⟩ h

end

end Protocols.PQXDH.FGFixtures

/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.EvalDist.Sum
import VCVio.OracleComp.Constructions.SampleableType.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Multi-user KEM binding games and reductions

This file formalises the KEM binding notions of Fiedler and Günther
(*Security Analysis of Signal's PQXDH Handshake*, PKC 2025, Def. 3.5, Fig. 5, and
Theorems 3.6–3.8), together with one local generalization that the paper does not define
(the indexed `n`-user `LEAK-BIND` game):

* `LEAK+r-BIND-SS-{CT,PK}` (`leakPlusRBindExp`, `leakPlusRBindAdvantage`): the adversary
  receives `n` honestly generated triples `(pk_k, sk_k, r_k)` (including key-generation
  randomness `r_k`) and wins if it outputs `(i, ct_i, j, ct_j)` such that both
  decapsulations succeed with the same shared secret while `ct_i ≠ ct_j ∨ pk_i ≠ pk_j`.
  There is no requirement `i ≠ j`: distinct ciphertexts under the same key pair count.
* `LEAK-BIND-SS-{CT,PK}` (`leak₂BindExp`, `leak₂BindAdvantage`): the `LEAK` game of Fig. 5
  (right), with two honestly generated key pairs in fixed slots and no key-generation coins
  exposed, on any probabilistic key generator `keygen : ProbComp (PK × SK)`.
* Indexed `n`-user `LEAK-BIND-SS-{CT,PK}` (`leakBindExp`, `leakBindAdvantage`): a local
  generalization that the paper does not define. The adversary receives `n` honestly generated
  pairs `(pk_k, sk_k)` without coins and chooses both indices, with no requirement `i ≠ j`, so
  distinct ciphertexts under one key pair count. It is the `LEAK+r` game of Fig. 5 (left) with
  the coins removed. Every fixed-two-key adversary embeds into it at `n = 2` with equal
  advantage (`leak₂BindAdvantage_eq_leak`), so a bound on the indexed game is at least as strong
  an assumption as a bound on the `LEAK` game of Fig. 5; no converse is stated here.
* `MAL-BIND-SS-{CT,PK}` (`malBindExp`, `malBindAdvantage`): the adversary chooses both key
  pairs and both ciphertexts freely.

Adversaries return `Option (...)` where `none` represents an explicit abort (losing
immediately), so reductions never need an inhabited ciphertext type or a nonempty `Fin 0`
witness; total adversaries lift faithfully via `some`.

Every relation in this file is proved with zero `sorry`:
* Theorem 3.6 (`leakPlusRBindAdvantage_eq_mal`): `LEAK+r-BIND` equals `MAL-BIND` via the
  explicit reduction `malOfLeakPlusR`.
* Theorem 3.7 (`leak₂BindAdvantage_eq_leakPlusR`): whenever `keygen = kgen <$> rDist`, every
  fixed-two-key `LEAK` adversary `A` of Fig. 5 has the same advantage as its adapter
  `leakPlusROfLeak 2 (leakOfLeak₂ A)` in the `2`-user `LEAK+r-BIND` game, which ignores the
  coins and uses slots `0` and `1`. A `LEAK+r-BIND` bound therefore gives a `LEAK` bound; the
  converse is not stated, and neither is the paper's running-time comparison. Composing with
  `leakPlusRBindAdvantage_two_eq_n`, which embeds the adapter into the first two of `n` slots,
  gives the same comparison for every `n ≥ 2`.
* Indexed analogue (`leakBindAdvantage_eq_leakPlusR`): whenever `keygen = kgen <$> rDist`, every
  adversary `A` of the local indexed `n`-user `LEAK-BIND` game has the same advantage as its
  coin-dropping adapter `leakPlusROfLeak n A` in `n`-user `LEAK+r-BIND`. This transfers a
  `LEAK+r-BIND` bound to the indexed game, not conversely. It applies the argument of the proof
  of Theorem 3.7 to the local game; the paper does not state it.
* Theorem 3.8 (`leakPlusRBindAdvantage_two_eq_n` and `leakPlusRBindAdvantage_le_sq_two`):
  for `2 ≤ n`, the `2`-user and `n`-user `LEAK+r-BIND` games are equivalent up to the
  exact `n ^ 2` guessing loss.
-/

open OracleSpec OracleComp ENNReal

namespace KEMBinding

noncomputable section

/-- Non-dependent `Fin.cons` helper for `Fin n → α`. -/
def finCons {α : Type} {n : ℕ} (x : α) (f : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases (motive := fun _ => α) x f

@[simp] private theorem finCons_zero {α : Type} {n : ℕ} (x : α) (f : Fin n → α) :
    finCons x f 0 = x := rfl

@[simp] private theorem finCons_succ {α : Type} {n : ℕ} (x : α) (f : Fin n → α) (i : Fin n) :
    finCons x f i.succ = f i := rfl

@[simp] private theorem finCons_one {α : Type} {n : ℕ} (x y : α) (f : Fin n → α) :
    finCons x (finCons y f) 1 = y := rfl

/-- Draw `n` independent samples from `d`, returned as a function `Fin n → α`. -/
def drawVec {α : Type} (d : ProbComp α) : (n : ℕ) → ProbComp (Fin n → α)
  | 0 => pure Fin.elim0
  | n + 1 => do
      let x ← d
      let f ← drawVec d n
      pure (finCons x f)

/-- Winning predicate of `BIND-SS-{CT,PK}` on two `(pk, sk, ct)` triples: both
decapsulations return `some` with the same shared secret, while either the ciphertexts or
the public keys differ. -/
def bindWins {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (dec : SK → CT → Option SS) (pk₀ : PK) (sk₀ : SK) (ct₀ : CT)
    (pk₁ : PK) (sk₁ : SK) (ct₁ : CT) : Bool :=
  match dec sk₀ ct₀, dec sk₁ ct₁ with
  | some ss₀, some ss₁ =>
      decide (ss₀ = ss₁) && (decide (ct₀ ≠ ct₁) || decide (pk₀ ≠ pk₁))
  | _, _ => false

/-- Multi-user `LEAK+r-BIND-SS-{CT,PK}` adversary: receives `n` triples `(pk_k, sk_k, r_k)`
and outputs `some (i, ct_i, j, ct_j)` or `none` (abort). -/
structure LeakPlusRAdversary (PK SK R CT : Type) (n : ℕ) where
  run : (Fin n → PK × SK × R) → ProbComp (Option (Fin n × CT × Fin n × CT))

/-- Lift a total `LEAK+r-BIND` adversary (returning no abort) into `LeakPlusRAdversary`. -/
def LeakPlusRAdversary.ofTotal {PK SK R CT : Type} {n : ℕ}
    (run : (Fin n → PK × SK × R) → ProbComp (Fin n × CT × Fin n × CT)) :
    LeakPlusRAdversary PK SK R CT n where
  run f := some <$> run f

/-- Adversary for the indexed `n`-user `LEAK-BIND-SS-{CT,PK}` game, a local generalization of
the fixed-two-key game of Fiedler–Günther Fig. 5 (right): receives `n` pairs `(pk_k, sk_k)`
without key-generation randomness and outputs `some (i, ct_i, j, ct_j)` (possibly `i = j`) or
`none`. -/
structure LeakAdversary (PK SK CT : Type) (n : ℕ) where
  run : (Fin n → PK × SK) → ProbComp (Option (Fin n × CT × Fin n × CT))

/-- Lift a total `LEAK-BIND` adversary into `LeakAdversary`. -/
def LeakAdversary.ofTotal {PK SK CT : Type} {n : ℕ}
    (run : (Fin n → PK × SK) → ProbComp (Fin n × CT × Fin n × CT)) :
    LeakAdversary PK SK CT n where
  run f := some <$> run f

/-- Fixed-two-key `LEAK-BIND-SS-{CT,PK}` adversary (Fiedler–Günther Fig. 5 right):
receives two key pairs `(pk₀, sk₀)` and `(pk₁, sk₁)` and outputs `some (ct₀, ct₁)` or `none`. -/
structure Leak₂Adversary (PK SK CT : Type) where
  run : PK → SK → PK → SK → ProbComp (Option (CT × CT))

/-- `MAL-BIND-SS-{CT,PK}` adversary (Fiedler–Günther Fig. 5 right): outputs two key pairs
and two ciphertexts, or `none` to abort. -/
structure MalAdversary (PK SK CT : Type) where
  run : ProbComp (Option (PK × SK × CT × PK × SK × CT))

/-- Helper sampling one `(pk, sk, r)` triple from `rDist` and deterministic `kgen`. -/
def drawKeyTriple {PK SK R : Type} (rDist : ProbComp R) (kgen : R → PK × SK) :
    ProbComp (PK × SK × R) := do
  let r ← rDist
  let (pk, sk) := kgen r
  pure (pk, sk, r)

/-- The `n`-user `LEAK+r-BIND-SS-{CT,PK}` experiment. -/
def leakPlusRBindExp {PK SK R CT SS : Type} [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakPlusRAdversary PK SK R CT n) : ProbComp Bool := do
  let f ← drawVec (drawKeyTriple rDist kgen) n
  match ← A.run f with
  | none => pure false
  | some (i, cti, j, ctj) =>
      pure (bindWins dec (f i).1 (f i).2.1 cti (f j).1 (f j).2.1 ctj)

/-- Advantage in the `n`-user `LEAK+r-BIND-SS-{CT,PK}` game. -/
def leakPlusRBindAdvantage {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakPlusRAdversary PK SK R CT n) : ℝ :=
  (Pr{let b ← leakPlusRBindExp rDist kgen dec n A}[b = true]).toReal

/-- The indexed `n`-user `LEAK-BIND-SS-{CT,PK}` experiment on any probabilistic `keygen`. This
is a local generalization of the fixed-two-key `LEAK` game of Fiedler–Günther Fig. 5 (right,
`leak₂BindExp`): the adversary chooses both key indices, possibly equal. -/
def leakBindExp {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (keygen : ProbComp (PK × SK)) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakAdversary PK SK CT n) : ProbComp Bool := do
  let f ← drawVec keygen n
  match ← A.run f with
  | none => pure false
  | some (i, cti, j, ctj) =>
      pure (bindWins dec (f i).1 (f i).2 cti (f j).1 (f j).2 ctj)

/-- Advantage in the `n`-user indexed `LEAK-BIND-SS-{CT,PK}` game. -/
def leakBindAdvantage {PK SK CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (keygen : ProbComp (PK × SK)) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakAdversary PK SK CT n) : ℝ :=
  (Pr{let b ← leakBindExp keygen dec n A}[b = true]).toReal

/-- The fixed-two-key `LEAK-BIND-SS-{CT,PK}` experiment. -/
def leak₂BindExp {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (keygen : ProbComp (PK × SK)) (dec : SK → CT → Option SS)
    (A : Leak₂Adversary PK SK CT) : ProbComp Bool := do
  let (pk₀, sk₀) ← keygen
  let (pk₁, sk₁) ← keygen
  match ← A.run pk₀ sk₀ pk₁ sk₁ with
  | none => pure false
  | some (ct₀, ct₁) => pure (bindWins dec pk₀ sk₀ ct₀ pk₁ sk₁ ct₁)

/-- Advantage in the fixed-two-key `LEAK-BIND-SS-{CT,PK}` game. -/
def leak₂BindAdvantage {PK SK CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (keygen : ProbComp (PK × SK)) (dec : SK → CT → Option SS)
    (A : Leak₂Adversary PK SK CT) : ℝ :=
  (Pr{let b ← leak₂BindExp keygen dec A}[b = true]).toReal

/-- The `MAL-BIND-SS-{CT,PK}` experiment. -/
def malBindExp {PK SK CT SS : Type} [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (dec : SK → CT → Option SS) (A : MalAdversary PK SK CT) : ProbComp Bool := do
  match ← A.run with
  | none => pure false
  | some (pk₀, sk₀, ct₀, pk₁, sk₁, ct₁) =>
      pure (bindWins dec pk₀ sk₀ ct₀ pk₁ sk₁ ct₁)

/-- Advantage in the `MAL-BIND-SS-{CT,PK}` game. -/
def malBindAdvantage {PK SK CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (dec : SK → CT → Option SS) (A : MalAdversary PK SK CT) : ℝ :=
  (Pr{let b ← malBindExp dec A}[b = true]).toReal

/-! ### Distribution helper lemmas for `drawVec` -/

private theorem drawVec_map {α β : Type} (d : ProbComp α) (g : α → β) :
    ∀ n : ℕ, drawVec (g <$> d) n = (fun f k => g (f k)) <$> drawVec d n
  | 0 => by
      simp only [drawVec, map_pure]
      congr 1
      funext k
      exact Fin.elim0 k
  | n + 1 => by
      simp only [drawVec, drawVec_map d g n, map_bind, bind_map_left, map_pure]
      refine bind_congr fun x => bind_congr fun f => ?_
      congr 1
      funext k
      refine Fin.cases ?_ ?_ k <;> simp

/-- Marginalising `drawVec d (n + 1)` to its prefix of length `n` preserves the distribution. -/
private theorem prEvent_drawVec_castSucc {α : Type} (d : ProbComp α) :
    ∀ (n : ℕ) (k : (Fin n → α) → ProbComp Prop),
      prEvent (do
        let f ← drawVec d (n + 1)
        k (fun i => f i.castSucc)) =
      prEvent (do
        let f ← drawVec d n
        k f)
  | 0, k => by
      simp only [drawVec, bind_assoc, pure_bind]
      have hconst : ∀ x : α,
          (fun i : Fin 0 => finCons x Fin.elim0 i.castSucc) = Fin.elim0 := by
        intro x
        funext i
        exact Fin.elim0 i
      simp only [hconst]
      exact prEvent_bind_const d (k Fin.elim0)
  | m + 1, k => by
      simp only [drawVec, bind_assoc, pure_bind]
      refine prEvent_bind_congr_of_support d _ _ fun x _ => ?_
      have hcons : ∀ (f : Fin (m + 1) → α),
          (fun i : Fin (m + 1) => finCons x f i.castSucc) =
          finCons x (fun j : Fin m => f j.castSucc) := by
        intro f
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [Fin.castSucc_zero]
        · intro j
          simp [Fin.castSucc_succ]
      have hstep := prEvent_drawVec_castSucc d m (fun f => k (finCons x f))
      simpa only [drawVec, bind_assoc, pure_bind, hcons] using hstep

/-- Marginalising `drawVec d n` to its first `m ≤ n` coordinates preserves the distribution. -/
private theorem prEvent_drawVec_castLE {α : Type} (d : ProbComp α) {m n : ℕ} (hmn : m ≤ n)
    (k : (Fin m → α) → ProbComp Prop) :
    prEvent (do
      let f ← drawVec d n
      k (fun i => f (Fin.castLE hmn i))) =
    prEvent (do
      let f ← drawVec d m
      k f) := by
  induction hmn with
  | refl =>
      rfl
  | @step n' hle ih =>
      have h1 := prEvent_drawVec_castSucc d n' (fun f => k (fun i => f (Fin.castLE hle i)))
      simpa only [Fin.castSucc_castLE] using h1.trans ih

/-- Updating a single coordinate `g` of `drawVec d n` with an independent fresh sample from `d`
leaves the distribution of the vector unchanged. -/
private theorem prEvent_drawVec_update {α : Type} (d : ProbComp α) :
    ∀ (n : ℕ) (g : Fin n) (k : (Fin n → α) → ProbComp Prop),
      prEvent (do
        let x ← d
        let rest ← drawVec d n
        k (Function.update rest g x)) =
      prEvent (do
        let f ← drawVec d n
        k f)
  | 0, g, _ => Fin.elim0 g
  | n + 1, g, k => by
      refine Fin.cases ?_ ?_ g
      · simp only [drawVec, bind_assoc, pure_bind]
        refine prEvent_bind_congr_of_support d _ _ fun x _ => ?_
        have hupd : ∀ (y : α) (f : Fin n → α),
            Function.update (finCons y f) 0 x = finCons x f := by
          intro y f
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        simp only [hupd]
        exact prEvent_bind_const d (drawVec d n >>= fun f => k (finCons x f))
      · intro j
        simp only [drawVec, bind_assoc, pure_bind]
        rw [prEvent_bind_bind_swap d d]
        refine prEvent_bind_congr_of_support d _ _ fun y _ => ?_
        have hupd : ∀ (x : α) (f : Fin n → α),
            Function.update (finCons y f) j.succ x = finCons y (Function.update f j x) := by
          intro x f
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.update, Ne.symm (Fin.succ_ne_zero j)]
          · intro r
            by_cases hr : r = j
            · subst hr; simp
            · simp [hr]
        simp only [hupd]
        exact prEvent_drawVec_update d n j (fun f => k (finCons y f))

/-- Updating two coordinates `g₁`, `g₂` of `drawVec d n` with two independent fresh samples
from `d` leaves the distribution of the vector unchanged. -/
private theorem prEvent_drawVec_update_two {α : Type} (d : ProbComp α) (n : ℕ)
    (g₁ g₂ : Fin n) (k : (Fin n → α) → ProbComp Prop) :
    prEvent (do
      let x ← d
      let y ← d
      let rest ← drawVec d n
      k (Function.update (Function.update rest g₂ y) g₁ x)) =
    prEvent (do
      let f ← drawVec d n
      k f) := by
  rw [← prEvent_drawVec_update d n g₁ k]
  refine prEvent_bind_congr_of_support d _ _ fun x _ => ?_
  exact prEvent_drawVec_update d n g₂ (fun f => k (Function.update f g₁ x))

/-- Embedding a `Fin 2 → α` sample at coordinates `(g₁, g₂)` (equal or distinct) of
`drawVec d n` leaves the distribution of `drawVec d n` unchanged. -/
private theorem prEvent_drawVec_embed_pair {α : Type} (d : ProbComp α) (n : ℕ)
    (g₁ g₂ : Fin n) (k : (Fin n → α) → ProbComp Prop) :
    prEvent (do
      let f₂ ← drawVec d 2
      let rest ← drawVec d n
      k (fun i => if i = g₁ then f₂ 0 else if i = g₂ then f₂ 1 else rest i)) =
    prEvent (do
      let f ← drawVec d n
      k f) := by
  simp only [drawVec, bind_assoc, pure_bind]
  by_cases hEq : g₁ = g₂
  · subst hEq
    have hfun : ∀ (x y : α) (rest : Fin n → α),
        (fun i => if i = g₁ then finCons x (finCons y Fin.elim0) 0
          else if i = g₁ then finCons x (finCons y Fin.elim0) 1 else rest i) =
        Function.update rest g₁ x := by
      intro x y rest
      funext i
      by_cases hi : i = g₁ <;> simp [hi]
    simp only [hfun]
    calc
      prEvent (d >>= fun x => d >>= fun _ => drawVec d n >>= fun rest =>
          k (Function.update rest g₁ x))
        = prEvent (d >>= fun x => drawVec d n >>= fun rest =>
            k (Function.update rest g₁ x)) :=
          prEvent_bind_congr_of_support d _ _ fun x _ => prEvent_bind_const d _
      _ = prEvent (drawVec d n >>= k) := prEvent_drawVec_update d n g₁ k
  · have hfun : ∀ (x y : α) (rest : Fin n → α),
        (fun i => if i = g₁ then finCons x (finCons y Fin.elim0) 0
          else if i = g₂ then finCons x (finCons y Fin.elim0) 1 else rest i) =
        Function.update (Function.update rest g₂ y) g₁ x := by
      intro x y rest
      funext i
      by_cases h1 : i = g₁
      · subst h1; simp
      · by_cases h2 : i = g₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [hfun]
    exact prEvent_drawVec_update_two d n g₁ g₂ k

/-! ### Theorem 3.6: `MAL-BIND-SS-{CT,PK}` implies `LEAK+r-BIND-SS-{CT,PK}` -/

/-- Reduction from `LEAK+r-BIND` to `MAL-BIND` (Fiedler–Günther Theorem 3.6): generates `n`
key triples honestly and forwards `A`'s output key pairs and ciphertexts. -/
def malOfLeakPlusR {PK SK R CT : Type} (rDist : ProbComp R) (kgen : R → PK × SK) (n : ℕ)
    (A : LeakPlusRAdversary PK SK R CT n) : MalAdversary PK SK CT where
  run := do
    let f ← drawVec (drawKeyTriple rDist kgen) n
    match ← A.run f with
    | none => pure none
    | some (i, cti, j, ctj) => pure (some ((f i).1, (f i).2.1, cti, (f j).1, (f j).2.1, ctj))

/-- Exact equality of experiments for Theorem 3.6. -/
theorem leakPlusRBindExp_eq_mal {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakPlusRAdversary PK SK R CT n) :
    leakPlusRBindExp rDist kgen dec n A =
      malBindExp dec (malOfLeakPlusR rDist kgen n A) := by
  unfold leakPlusRBindExp malBindExp malOfLeakPlusR
  simp only [bind_assoc]
  refine bind_congr fun f => bind_congr fun res => ?_
  cases res with
  | none => rfl
  | some p => rfl

/-- **Fiedler–Günther Theorem 3.6 (`MAL-BIND` ⇒ `LEAK+r-BIND`, exact equality).** -/
theorem leakPlusRBindAdvantage_eq_mal {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakPlusRAdversary PK SK R CT n) :
    leakPlusRBindAdvantage rDist kgen dec n A =
      malBindAdvantage dec (malOfLeakPlusR rDist kgen n A) := by
  unfold leakPlusRBindAdvantage malBindAdvantage
  rw [leakPlusRBindExp_eq_mal]

/-! ### Theorem 3.7: `LEAK+r-BIND` implies fixed-two-key `LEAK-BIND`, with an indexed analogue -/

/-- Reduction from `n`-user indexed `LEAK-BIND` to `n`-user `LEAK+r-BIND`: drops the
key-generation randomness `r_k`. -/
def leakPlusROfLeak {PK SK R CT : Type} (n : ℕ) (A : LeakAdversary PK SK CT n) :
    LeakPlusRAdversary PK SK R CT n where
  run f := A.run (fun k => ((f k).1, (f k).2.1))

/-- Adapter from fixed-two-key `Leak₂Adversary` to `2`-user indexed `LeakAdversary`. -/
def leakOfLeak₂ {PK SK CT : Type} (A : Leak₂Adversary PK SK CT) :
    LeakAdversary PK SK CT 2 where
  run f := do
    match ← A.run (f 0).1 (f 0).2 (f 1).1 (f 1).2 with
    | none => pure none
    | some (ct₀, ct₁) => pure (some (0, ct₀, 1, ct₁))

/-- Indexed analogue of Fiedler–Günther Theorem 3.7 for the local `n`-user game: whenever
`keygen = kgen <$> rDist`, every indexed `n`-user `LEAK-BIND` adversary `A` has the same advantage
as its coin-dropping adapter `leakPlusROfLeak n A` in `n`-user `LEAK+r-BIND` (a one-way transfer).
The paper states Theorem 3.7 only for the fixed-two-key game; see
`leak₂BindAdvantage_eq_leakPlusR`. -/
theorem leakBindAdvantage_eq_leakPlusR {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (A : LeakAdversary PK SK CT n) :
    leakBindAdvantage (kgen <$> rDist) dec n A =
      leakPlusRBindAdvantage rDist kgen dec n (leakPlusROfLeak n A) := by
  have hkg : (kgen <$> rDist) =
      (fun x : PK × SK × R => (x.1, x.2.1)) <$> drawKeyTriple rDist kgen := by
    unfold drawKeyTriple
    simp [map_eq_bind_pure_comp]
  unfold leakBindAdvantage leakPlusRBindAdvantage leakBindExp leakPlusRBindExp leakPlusROfLeak
  rw [hkg, drawVec_map]
  simp only [bind_map_left]

/-- Exact equality between fixed-two-key `leak₂BindAdvantage` and `2`-user indexed
`leakBindAdvantage` via `leakOfLeak₂`. -/
theorem leak₂BindAdvantage_eq_leak {PK SK CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (keygen : ProbComp (PK × SK)) (dec : SK → CT → Option SS)
    (A : Leak₂Adversary PK SK CT) :
    leak₂BindAdvantage keygen dec A =
      leakBindAdvantage keygen dec 2 (leakOfLeak₂ A) := by
  have hexp : leak₂BindExp keygen dec A = leakBindExp keygen dec 2 (leakOfLeak₂ A) := by
    unfold leak₂BindExp leakBindExp leakOfLeak₂
    simp only [drawVec, bind_assoc, pure_bind]
    refine bind_congr fun p₀ => bind_congr fun p₁ => ?_
    simp only [finCons_zero, finCons_one]
    refine bind_congr fun res => ?_
    cases res with
    | none => rfl
    | some c => rfl
  unfold leak₂BindAdvantage leakBindAdvantage
  rw [hexp]

/-- **Fiedler–Günther Theorem 3.7 (advantage equality at `n = 2`):** whenever
`keygen = kgen <$> rDist`, a fixed-two-key `LEAK` adversary `A` of Fig. 5 and its adapter
`leakPlusROfLeak 2 (leakOfLeak₂ A)`, which ignores the coins and uses slots `0` and `1`, have the
same advantage. A `2`-user `LEAK+r-BIND` bound therefore gives a `LEAK` bound (not conversely; the
paper's running-time comparison is not stated). For any `n ≥ 2`, compose with
`leakPlusRBindAdvantage_two_eq_n`, which runs the `2`-user adversary on the first two of `n` key
pairs, as in the paper's proof. -/
theorem leak₂BindAdvantage_eq_leakPlusR {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (A : Leak₂Adversary PK SK CT) :
    leak₂BindAdvantage (kgen <$> rDist) dec A =
      leakPlusRBindAdvantage rDist kgen dec 2 (leakPlusROfLeak 2 (leakOfLeak₂ A)) := by
  rw [leak₂BindAdvantage_eq_leak, leakBindAdvantage_eq_leakPlusR]

/-! ### Theorem 3.8: Equivalence of `2`-user and `n`-user `LEAK+r-BIND` (`2 ≤ n`) -/

/-- Forward direction of Theorem 3.8 (`2 ≤ n`): embed a `2`-user adversary into the `n`-user
game by passing it the first two keys. -/
def embedTwo {PK SK R CT : Type} {n : ℕ} (hn : 2 ≤ n)
    (B : LeakPlusRAdversary PK SK R CT 2) : LeakPlusRAdversary PK SK R CT n where
  run f := do
    match ← B.run (fun k => f (Fin.castLE hn k)) with
    | none => pure none
    | some (i, cti, j, ctj) => pure (some (Fin.castLE hn i, cti, Fin.castLE hn j, ctj))

/-- **Fiedler–Günther Theorem 3.8 (direction `2 → n`):** for `2 ≤ n`, any `2`-user
`LEAK+r-BIND` adversary embeds into the `n`-user game with identical advantage. -/
theorem leakPlusRBindAdvantage_two_eq_n {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    {n : ℕ} (hn : 2 ≤ n) (B : LeakPlusRAdversary PK SK R CT 2) :
    leakPlusRBindAdvantage rDist kgen dec 2 B =
      leakPlusRBindAdvantage rDist kgen dec n (embedTwo hn B) := by
  unfold leakPlusRBindAdvantage
  congr 1
  symm
  let d := drawKeyTriple rDist kgen
  let k : (Fin 2 → PK × SK × R) → ProbComp Prop := fun f₂ => do
    let res ← B.run f₂
    pure (match res with
      | none => False
      | some (i, cti, j, ctj) =>
          bindWins dec (f₂ i).1 (f₂ i).2.1 cti (f₂ j).1 (f₂ j).2.1 ctj = true)
  have hL :
      Pr{let b ← leakPlusRBindExp rDist kgen dec n (embedTwo hn B)}[b = true] =
      prEvent (drawVec d n >>= fun f => k (fun i => f (Fin.castLE hn i))) := by
    change prEvent ((· = true) <$> leakPlusRBindExp rDist kgen dec n (embedTwo hn B)) = _
    congr 1
    unfold leakPlusRBindExp embedTwo
    simp only [map_bind, bind_assoc, k, d]
    refine bind_congr fun f => bind_congr fun res => ?_
    cases res with
    | none => simp
    | some p => simp
  have hR :
      Pr{let b ← leakPlusRBindExp rDist kgen dec 2 B}[b = true] =
      prEvent (drawVec d 2 >>= k) := by
    change prEvent ((· = true) <$> leakPlusRBindExp rDist kgen dec 2 B) = _
    congr 1
    unfold leakPlusRBindExp
    simp only [map_bind, k, d]
    refine bind_congr fun f₂ => bind_congr fun res => ?_
    cases res with
    | none => simp
    | some p => simp
  rw [hL, hR]
  exact prEvent_drawVec_castLE d hn k

/-- Reverse direction of Theorem 3.8 (`n → 2`, `2 ≤ n`): guesses an ordered pair of indices
`(g₁, g₂) ∈ Fin n × Fin n` uniformly at random with replacement. When `g₁ ≠ g₂`, embeds both
challenge keys; when `g₁ = g₂`, embeds challenge key `0` once and ignores key `1`. -/
def twoOfN_leakPlusR {PK SK R CT : Type} (rDist : ProbComp R) (kgen : R → PK × SK)
    (n : ℕ) (hn : 2 ≤ n) (A : LeakPlusRAdversary PK SK R CT n) :
    LeakPlusRAdversary PK SK R CT 2 where
  run f₂ := by
    haveI : NeZero n := ⟨by omega⟩
    exact do
      let g₁ ← $ᵗ Fin n
      let g₂ ← $ᵗ Fin n
      let rest ← drawVec (drawKeyTriple rDist kgen) n
      let f : Fin n → PK × SK × R := fun k =>
        if k = g₁ then f₂ 0 else if k = g₂ then f₂ 1 else rest k
      match ← A.run f with
      | none => pure none
      | some (i, cti, j, ctj) =>
          if i = g₁ ∧ j = g₂ then
            pure (some ((0 : Fin 2), cti, (if g₁ = g₂ then (0 : Fin 2) else 1), ctj))
          else
            pure none

/-- Exact `1 / n ^ 2` probability identity for `twoOfN_leakPlusR`. -/
theorem prEvent_twoOfN_leakPlusR {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (hn : 2 ≤ n) (A : LeakPlusRAdversary PK SK R CT n) :
    (n : ℝ≥0∞) ^ 2 *
      Pr{let b ← leakPlusRBindExp rDist kgen dec 2
          (twoOfN_leakPlusR rDist kgen n hn A)}[b = true] =
    Pr{let b ← leakPlusRBindExp rDist kgen dec n A}[b = true] := by
  have : NeZero n := ⟨by omega⟩
  let d := drawKeyTriple rDist kgen
  let win (f : Fin n → PK × SK × R) : Option (Fin n × CT × Fin n × CT) → Prop
    | none => False
    | some (i, cti, j, ctj) =>
        bindWins dec (f i).1 (f i).2.1 cti (f j).1 (f j).2.1 ctj = true
  let winAt (g₁ g₂ : Fin n) (f : Fin n → PK × SK × R) :
      Option (Fin n × CT × Fin n × CT) → Prop
    | none => False
    | some (i, cti, j, ctj) =>
        i = g₁ ∧ j = g₂ ∧ bindWins dec (f i).1 (f i).2.1 cti (f j).1 (f j).2.1 ctj = true
  have hLhs :
      Pr{let b ← leakPlusRBindExp rDist kgen dec 2
          (twoOfN_leakPlusR rDist kgen n hn A)}[b = true] =
      prEvent (do
        let g₁ ← $ᵗ Fin n
        let g₂ ← $ᵗ Fin n
        let f ← drawVec d n
        let res ← A.run f
        pure (winAt g₁ g₂ f res)) := by
    have hstep1 :
        Pr{let b ← leakPlusRBindExp rDist kgen dec 2
            (twoOfN_leakPlusR rDist kgen n hn A)}[b = true] =
        prEvent (do
          let f₂ ← drawVec d 2
          let g₁ ← $ᵗ Fin n
          let g₂ ← $ᵗ Fin n
          let rest ← drawVec d n
          let f : Fin n → PK × SK × R := fun k =>
            if k = g₁ then f₂ 0 else if k = g₂ then f₂ 1 else rest k
          let res ← A.run f
          pure (winAt g₁ g₂ f res)) := by
      change prEvent ((· = true) <$>
        leakPlusRBindExp rDist kgen dec 2 (twoOfN_leakPlusR rDist kgen n hn A)) = _
      congr 1
      unfold leakPlusRBindExp twoOfN_leakPlusR
      simp only [map_bind, bind_assoc, d]
      refine bind_congr fun f₂ => bind_congr fun g₁ => bind_congr fun g₂ =>
        bind_congr fun rest => bind_congr fun res => ?_
      cases res with
      | none => simp [winAt]
      | some p =>
          rcases p with ⟨i, cti, j, ctj⟩
          by_cases hmatch : i = g₁ ∧ j = g₂
          · rcases hmatch with ⟨rfl, rfl⟩
            by_cases hEq : i = j
            · subst hEq
              simp [winAt]
            · simp [winAt, hEq, Ne.symm hEq]
          · simp only [hmatch, ↓reduceIte, pure_bind, map_pure, winAt]
            congr 1
            exact propext ⟨fun h => (Bool.false_ne_true h).elim,
              fun ⟨h1, h2, _⟩ => (hmatch ⟨h1, h2⟩).elim⟩
    rw [hstep1]
    rw [prEvent_bind_bind_swap (drawVec d 2) ($ᵗ Fin n)]
    refine prEvent_bind_congr_of_support ($ᵗ Fin n) _ _ fun g₁ _ => ?_
    rw [prEvent_bind_bind_swap (drawVec d 2) ($ᵗ Fin n)]
    refine prEvent_bind_congr_of_support ($ᵗ Fin n) _ _ fun g₂ _ => ?_
    exact prEvent_drawVec_embed_pair d n g₁ g₂
      (fun f => do let res ← A.run f; pure (winAt g₁ g₂ f res))
  have hUnif : ∀ g : Fin n, Pr{let z ← ($ᵗ Fin n : ProbComp (Fin n))}[z = g] = (n : ℝ≥0∞)⁻¹ := by
    intro g
    rw [SampleableType.prEvent_uniformSample]
    simp [Finset.filter_eq', div_eq_mul_inv]
  have hSum :
      prEvent (do
        let g₁ ← $ᵗ Fin n
        let g₂ ← $ᵗ Fin n
        let f ← drawVec d n
        let res ← A.run f
        pure (winAt g₁ g₂ f res)) =
      ((n : ℝ≥0∞) ^ 2)⁻¹ *
        ∑ g₁ : Fin n, ∑ g₂ : Fin n,
          prEvent (do let f ← drawVec d n; let res ← A.run f; pure (winAt g₁ g₂ f res)) := by
    rw [prEvent_bind_eq_tsum_prEvent ($ᵗ Fin n), tsum_fintype]
    have hinner : ∀ g₁ : Fin n,
        prEvent (do
          let g₂ ← $ᵗ Fin n
          let f ← drawVec d n
          let res ← A.run f
          pure (winAt g₁ g₂ f res)) =
        (n : ℝ≥0∞)⁻¹ * ∑ g₂ : Fin n,
          prEvent (do let f ← drawVec d n; let res ← A.run f; pure (winAt g₁ g₂ f res)) := by
      intro g₁
      rw [prEvent_bind_eq_tsum_prEvent ($ᵗ Fin n), tsum_fintype]
      simp_rw [hUnif]
      rw [Finset.mul_sum]
    simp_rw [hUnif, hinner]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, sq,
      ENNReal.mul_inv (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
  have hPart :
      ∑ g₁ : Fin n, ∑ g₂ : Fin n,
        prEvent (do let f ← drawVec d n; let res ← A.run f; pure (winAt g₁ g₂ f res)) =
      Pr{let b ← leakPlusRBindExp rDist kgen dec n A}[b = true] := by
    have hRhs :
        Pr{let b ← leakPlusRBindExp rDist kgen dec n A}[b = true] =
        prEvent (do let f ← drawVec d n; let res ← A.run f; pure (win f res)) := by
      change prEvent ((· = true) <$> leakPlusRBindExp rDist kgen dec n A) = _
      congr 1
      unfold leakPlusRBindExp
      simp only [map_bind, d]
      refine bind_congr fun f => bind_congr fun res => ?_
      cases res with
      | none => simp [win]
      | some p => simp [win]
    rw [hRhs]
    let comp : ProbComp ((Fin n → PK × SK × R) × Option (Fin n × CT × Fin n × CT)) := do
      let f ← drawVec d n
      let res ← A.run f
      pure (f, res)
    have hterm : ∀ g₁ g₂ : Fin n,
        prEvent (do let f ← drawVec d n; let res ← A.run f; pure (winAt g₁ g₂ f res)) =
        Pr{let z ← comp}[winAt g₁ g₂ z.1 z.2] := by
      intro g₁ g₂
      change prEvent _ = prEvent ((fun z => winAt g₁ g₂ z.1 z.2) <$> comp)
      congr 1
      simp only [comp, map_bind, map_pure]
    have hwhole :
        prEvent (do let f ← drawVec d n; let res ← A.run f; pure (win f res)) =
        Pr{let z ← comp}[win z.1 z.2] := by
      change prEvent _ = prEvent ((fun z => win z.1 z.2) <$> comp)
      congr 1
      simp only [comp, map_bind, map_pure]
    simp_rw [hterm, hwhole]
    let : MeasurableSpace ((Fin n → PK × SK × R) × Option (Fin n × CT × Fin n × CT)) := ⊤
    simp_rw [prEvent_eq_evalDist_of_discrete]
    rw [← Fintype.sum_prod_type']
    have hdisj : Pairwise (fun p₁ p₂ : Fin n × Fin n =>
        Disjoint
          {z : (Fin n → PK × SK × R) × Option (Fin n × CT × Fin n × CT) |
            winAt p₁.1 p₁.2 z.1 z.2}
          {z : (Fin n → PK × SK × R) × Option (Fin n × CT × Fin n × CT) |
            winAt p₂.1 p₂.2 z.1 z.2}) := by
      intro p₁ p₂ hne
      rw [Set.disjoint_left]
      intro z h1 h2
      rcases z with ⟨f, res⟩
      cases res with
      | none => exact h1
      | some q =>
          rcases q with ⟨i, cti, j, ctj⟩
          rcases h1 with ⟨rfl, rfl, -⟩
          rcases h2 with ⟨h1', h2', -⟩
          exact hne (Prod.ext h1' h2')
    rw [← MeasureTheory.measure_biUnion_finset
      (fun p₁ _ p₂ _ hne => hdisj hne)
      (fun _ _ => MeasurableSet.of_discrete)]
    congr 1
    ext ⟨f, res⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_ofPred_eq]
    cases res with
    | none => simp [win, winAt]
    | some q =>
        rcases q with ⟨i, cti, j, ctj⟩
        constructor
        · rintro ⟨⟨g₁, g₂⟩, ⟨_, _, hw⟩⟩
          exact hw
        · intro hw
          exact ⟨(i, j), rfl, rfl, hw⟩
  rw [hLhs, hSum, hPart, ← mul_assoc]
  have hne0 : (n : ℝ≥0∞) ^ 2 ≠ 0 := by
    have : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact pow_ne_zero 2 this
  have hneTop : (n : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  rw [ENNReal.mul_inv_cancel hne0 hneTop, one_mul]

/-- **Fiedler–Günther Theorem 3.8 (direction `n → 2`, `2 ≤ n`):** reducing `n`-user
`LEAK+r-BIND` to `2`-user `LEAK+r-BIND` incurs at most an `n ^ 2` multiplicative loss. -/
theorem leakPlusRBindAdvantage_le_sq_two {PK SK R CT SS : Type}
    [DecidableEq PK] [DecidableEq CT] [DecidableEq SS]
    (rDist : ProbComp R) (kgen : R → PK × SK) (dec : SK → CT → Option SS)
    (n : ℕ) (hn : 2 ≤ n) (A : LeakPlusRAdversary PK SK R CT n) :
    leakPlusRBindAdvantage rDist kgen dec n A ≤
      (n : ℝ) ^ 2 *
        leakPlusRBindAdvantage rDist kgen dec 2 (twoOfN_leakPlusR rDist kgen n hn A) := by
  unfold leakPlusRBindAdvantage
  rw [← prEvent_twoOfN_leakPlusR rDist kgen dec n hn A, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

end

end KEMBinding

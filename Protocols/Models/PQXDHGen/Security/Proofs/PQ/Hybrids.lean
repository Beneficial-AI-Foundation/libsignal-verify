/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.Security.Proofs.DH.Indist

/-!
# The hybrid worlds of the post-quantum hops

The post-quantum reductions guess the opening whose Kyber key Alice accepts. Their worlds are
compared with hybrid worlds over one state, `PQState`: the log of the logged experiment, the
openings with their counters (`published`), the Diffie-Hellman part of Alice's target attempt
(`dhA`), a table of ideal keys, the inputs given to the key derivation of a target path
(`queried`), every successful decapsulation of a session of Bob off the target path with that
session's Kyber key (`keyed`), and the two Kyber secrets of Alice's target attempt (`tgt`): the
secret of her draw and the effective secret from which her keys are derived. The ghost field
`slotPair` records the Kyber key pair drawn by the opening with a chosen counter.

`pqCore` is one family of hooks for every hybrid, with tags `KM t × (GIn t × Bool)`: the key
material, and the Diffie-Hellman part with a flag for the target path. Its parameters:
- `keysMode`: the keys of the target path come from the table of ideal keys, else from the
  derivation on the effective secret;
- `ed`: the effective secret of a target attempt, from `tgt` and the secret of the draw;
- `gs`: the counter of the chosen opening. The handles are `true` exactly for the chosen opening
  and every last-resort session, and the chosen opening records its key pair in `slotPair`;
- `gi`: Alice takes the target path exactly on `gateAt` (the opening `gs` first published her
  Kyber key), else exactly on `targetOk` (her Kyber key was published);
- `rawTrue`: a session with handle `true` decapsulates off the target path with its own key pair,
  without Alice's secret;
- `pin`: the key pair of the chosen opening, fixed in advance, else drawn at the opening.

A session of Bob is on the target path when Alice's target attempt succeeded and the session holds
her Kyber key and ciphertext. Its keys come from the same source as Alice's, at its own
Diffie-Hellman part.

`pqHooks` is the slot-free world of a mode (`PQMode`), `pqHooksI` the same world with the ghost
handles and `slotPair` of a chosen opening, and `pqHooksAt` the per-slot world of a variant
(`Variant`) with a fixed key pair at the chosen opening. The events of the hybrids: `TFired`,
the target attempt succeeded; `GFired kind i`, it succeeded on a key first published by the opening
`i`; `SBad kind i`, Alice accepted and `GFired kind i` does not hold; `HIT`, a session off the
target path decapsulated, under Alice's Kyber key, her effective secret.
-/

open OracleSpec OracleComp ENNReal

namespace Protocols.Models.PQXDHGen.UAKE

namespace PQ.Hybrids

noncomputable section

section State

variable (t : Types)

/-- The two Kyber secrets of Alice's target attempt: the secret of her draw and the effective
secret with which her keys are derived. -/
structure TgtSec where
  /-- The secret of Alice's draw. -/
  raw : t.Bytes
  /-- The effective secret. -/
  eff : t.Bytes

/-- The state of the hybrid worlds. -/
structure PQState where
  /-- The log of the logged experiment. -/
  log : UAKELog t
  /-- The number of calls of the `openT` hook so far. -/
  opens : ℕ
  /-- The Kyber public key of each live opening, with the counter of the opening. -/
  published : List (ℕ × t.PK)
  /-- The Diffie-Hellman part of Alice's successful target attempt. -/
  dhA : Option (GIn t)
  /-- The table of ideal keys. -/
  table : List (GIn t × Keys t)
  /-- The inputs of the key derivation on the target path. -/
  queried : List (GIn t)
  /-- The successful decapsulations off the target path, with the session's Kyber key. -/
  keyed : List (t.PK × t.Bytes)
  /-- The two secrets of Alice's target attempt, once the effective secret is drawn. -/
  tgt : Option (TgtSec t)
  /-- The key pair drawn by the chosen opening. -/
  slotPair : Option (PQ t)

/-- The initial state. -/
def PQState.init : PQState t := ⟨⟨none, []⟩, 0, [], none, [], [], [], none, none⟩

/-- The tags of the hybrids: the key material, and the Diffie-Hellman part with the flag of the
target path. -/
abbrev Tag := KM t × (GIn t × Bool)

end State

variable {t : Types}

/-- Key material from a Diffie-Hellman part and a Kyber secret. -/
def mkKM (d : GIn t) (v : t.Bytes) : KM t := (d.1, d.2.1, d.2.2.1, d.2.2.2, v)

@[simp] theorem dhPart_mkKM (d : GIn t) (v : t.Bytes) : dhPart (mkKM d v) = d := rfl

theorem mkKM_dhPart (km : KM t) : mkKM (dhPart km) km.2.2.2.2 = km := rfl

/-- The counter of the first opening that published `pk`. -/
def firstPub [DecidableEq t.PK] (l : List (ℕ × t.PK)) (pk : t.PK) : Option ℕ :=
  (l.find? fun x => decide (x.2 = pk)).map Prod.fst

/-- The modes of the hybrids: the real logged world, the world with an independent effective
secret, and the world with ideal keys. -/
inductive PQMode
  | real
  | ssIdeal
  | keysIdeal
  deriving DecidableEq

/-- The two variants of the per-slot worlds. -/
inductive Variant
  | cca
  | prf
  deriving DecidableEq

section Core

variable {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind)

/-- Alice's Kyber key was published: by a live opening, or as the last-resort key. -/
def targetOk (tk : BobLT t) (st : PQState t) (B : Bundle t) : Bool :=
  decide (B.kyber ∈ st.published.map Prod.snd) || kyberPublished .lastResort tk [] B.kyber

/-- Alice's Kyber key was first published by the opening `i`; for a last-resort key, it is the
last-resort key. -/
def gateAt (tk : BobLT t) (i : ℕ) (st : PQState t) (B : Bundle t) : Bool :=
  match kind with
  | .lastResort => kyberPublished .lastResort tk [] B.kyber
  | .oneTime => decide (firstPub st.published B.kyber = some i)

/-- The record of a session of Bob on the target path: Alice's target attempt succeeded, and the
session holds her Kyber key and ciphertext. -/
def tagOf (st : PQState t) (p : BParams t) : Option (AliceRec t) :=
  match st.dhA, st.log.alice with
  | some _, some rec => if p.kyber.1 = rec.pk ∧ p.ct = rec.ct then some rec else none
  | _, _ => none

/-- The keys of the target path at the Diffie-Hellman part `d` with the effective secret `v`:
from the table of ideal keys, drawn on a new input, or from the derivation. -/
def kdf (keysMode : Bool) (d : GIn t) (v : t.Bytes)
    (kd : ProbComp (Keys t) := keysDist t) :
    StateT (PQState t) ProbComp (Option (Keys t)) :=
  if keysMode then do
    let st ← get
    match st.table.lookup d with
    | some y => pure (some y)
    | none => do
        let y ← liftM kd
        modify fun st => { st with table := st.table ++ [(d, y)] }
        pure (some y)
  else pure (o.derive d.1 d.2.1 d.2.2.1 d.2.2.2 v).toOption

/-- The session drawn by the opening with counter `c`, and the key pair of the chosen opening: for
one-time keys the chosen opening uses the fixed pair `pin` if any, else a drawn pair, and returns
that pair even when its signature fails; every other opening draws as in the model. -/
def openAt (gs : Option ℕ) (pin : Option (PQ t)) (c : ℕ) (tk : BobLT t) :
    ProbComp (Option (BobSession t) × Option (PQ t)) :=
  match kind with
  | .oneTime =>
      if gs = some c then do
        let opk ← if hasOPK then some <$> o.ecKeys else pure none
        let pq ← match pin with
          | some p => pure p
          | none => o.pqKeys
        match ← o.sign tk.ik.2 (o.encodePQ pq.1) with
        | .ok σ => pure (some ⟨opk, pq, σ⟩, some pq)
        | .error _ => pure (none, some pq)
      else (·, none) <$> openDraw o hasOPK kind tk
  | .lastResort => (·, none) <$> openDraw o hasOPK kind tk

/-- The state after an opening: the counter increments, a live session is published with the
counter, and the key pair of the chosen opening is recorded. -/
def afterOpenP (st : PQState t) (r : Option (BobSession t) × Option (PQ t)) : PQState t :=
  { st with
    opens := st.opens + 1
    published := st.published ++ (r.1.map fun s => (st.opens, s.pq.1)).toList
    slotPair := match r.2 with
      | some p => some p
      | none => st.slotPair }

/-- Alice's target path: her draw, her Diffie-Hellman part, the effective secret (recorded in
`tgt` with the secret of the draw), the keys of the target path, and her step with those keys. -/
def tPath (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (g : Option (TgtSec t)) (uk' : AliceLT t Msg) (B : Bundle t)
    (kd : ProbComp (Keys t) := keysDist t) :
    StateT (PQState t) ProbComp (Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) := do
  let (key, enc) ← liftM (o.aliceDraw B.kyber)
  match key, enc with
  | .ok a, .ok (ss, ct) =>
      match aliceDH o uk' B a with
      | .ok dA => do
          let e ← liftM (ed g ss)
          modify fun st => { st with tgt := some ⟨ss, e⟩, queried := st.queried ++ [dA] }
          match ← kdf o keysMode dA e kd with
          | some ks =>
              match aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B key enc with
              | .ok av => do
                  modify fun st => { st with
                    log := { st.log with alice := some ⟨B.kyber, ct, e, aliceAD av, mkKM dA e⟩ }
                    dhA := some dA }
                  pure (some (av, enc, (mkKM dA e, (dA, true))))
              | .error _ => pure none
          | none => pure none
      | .error _ => pure none
  | _, _ => pure none

/-- Alice's fallback path: her step as in the logged experiment. -/
def fbPath (uk' : AliceLT t Msg) (B : Bundle t) :
    StateT (PQState t) ProbComp (Option (AView t × Ans t (t.Bytes × t.CT) × Tag t)) := do
  let (key, enc) ← liftM (o.aliceDraw B.kyber)
  match aliceAccept o prm uk' B key enc with
  | some (av, rec) => do
      modify fun st => { st with log := { st.log with alice := some rec } }
      pure (some (av, enc, (rec.km, (dhPart rec.km, false))))
  | none => pure none

/-- A step of Bob on the target path: his Diffie-Hellman part and the keys of the target path at
it, with Alice's recorded secret. -/
def tagPath (keysMode : Bool) (p : BParams t) (rec : AliceRec t) :
    StateT (PQState t) ProbComp (Option (BView t × Tag t)) :=
  match bobDH o p with
  | .ok dB => do
      modify fun st => { st with queried := st.queried ++ [dB] }
      match ← kdf o keysMode dB rec.ss with
      | some ks => pure (some (⟨p, ks⟩, (mkKM dB rec.ss, (dB, true))))
      | none => pure none
  | .error _ => pure none

/-- A step of Bob off the target path with the decapsulation result `ss?`: the result is recorded
in `keyed` when it succeeds, and the key material in the log's `pre` while Alice has no record. -/
def offPath (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) :
    StateT (PQState t) ProbComp (Option (BView t × Tag t)) := do
  match ss? with
  | .ok v => modify fun st => { st with keyed := st.keyed ++ [(p.kyber.1, v)] }
  | .error _ => pure ()
  match bobCore { o with decaps := fun _ _ => ss? } p with
  | .ok (keys, km) => do
      if noRec then
        modify fun st => { st with log := { st.log with pre := st.log.pre ++ [km] } }
      pure (some (⟨p, keys⟩, (km, (dhPart km, false))))
  | .error _ => pure none

/-- The hooks of the hybrid worlds. -/
def pqCore (keysMode : Bool) (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes)
    (gs : Option ℕ) (gi rawTrue : Bool) (pin : Option (PQ t)) (uk : AliceLT t Msg)
    (tk : BobLT t) (kd : ProbComp (Keys t) := keysDist t) :
    Hooks t Msg C Bool (Tag t) (StateT (PQState t) ProbComp) where
  setup := pure (uk, tk)
  openT tk' := do
    let st ← get
    let c := st.opens
    let r ← liftM (openAt o hasOPK kind gs pin c tk')
    modify fun st => afterOpenP st r
    pure (r.1.map fun s => (s, decide (gs = some c) || (gs.isSome && decide (kind = .lastResort))))
  bobKeys tk' s h w :=
    match bobPrefix o prm tk' s w with
    | .ok (some p) => do
        let st ← get
        match tagOf st p with
        | some rec => tagPath o keysMode p rec
        | none =>
            offPath o p (if rawTrue && h then o.decaps p.kyber.2 p.ct
              else (loggedOps o true st.log s.pq.1).decaps p.kyber.2 p.ct) st.log.alice.isNone
    | _ => pure none
  bobDec _ k ad c := pure (ae.decrypt k.chain ad c)
  bobEnc _ k ad m := liftM (ae.encrypt k.pqr ad m)
  alice uk' B := do
    let st ← get
    if aliceEligible o prm uk' B &&
        (if gi then gateAt kind tk (gs.getD 0) st B else targetOk tk st B) then
      tPath o prm keysMode ed st.tgt uk' B kd
    else fbPath o prm uk' B
  aliceEnc _ k ad m := liftM (ae.encrypt k.chain ad m)
  aliceDec _ k ad c := pure (ae.decrypt k.pqr ad c)

/-- The effective secret of a mode: the drawn secret in the real world and the world with ideal
keys; in the world with an independent effective secret, the secret of `tgt` once drawn, else an
encoding `enc k` of a uniform `k`. -/
def edOf {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) :
    PQMode → Option (TgtSec t) → t.Bytes → ProbComp t.Bytes
  | .real => fun _ ss => pure ss
  | .ssIdeal => fun g _ => match g with
      | some g => pure g.eff
      | none => ssDist enc
  | .keysIdeal => fun _ ss => pure ss

/-- The slot-free hybrid world of a mode. -/
abbrev pqHooks {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (mode : PQMode)
    (uk : AliceLT t Msg) (tk : BobLT t) :=
  pqCore o ae prm hasOPK kind (decide (mode = .keysIdeal)) (edOf enc mode) none false false none
    uk tk

/-- The slot-free hybrid world of a mode with the ghost handles of the opening `i`. -/
abbrev pqHooksI {κ : Type} [SampleableType κ] (enc : κ → t.Bytes) (mode : PQMode) (i : ℕ)
    (uk : AliceLT t Msg) (tk : BobLT t) :=
  pqCore o ae prm hasOPK kind (decide (mode = .keysIdeal)) (edOf enc mode) (some i) false false
    none uk tk

/-- The per-slot hybrid world of a variant, with the key pair `p` at the opening `i` and the
effective secret `ed`: the target path exactly on `gateAt`. -/
abbrev pqHooksAt (v : Variant) (keysMode : Bool)
    (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ) (p : PQ t)
    (uk : AliceLT t Msg) (tk : BobLT t) :=
  pqCore o ae prm hasOPK kind keysMode ed (some i) true (decide (v = .cca)) (some p) uk tk

end Core

section TPath

variable {Msg : Type} [DecidableEq t.Pub]

@[simp] theorem toOpt_ok {ε α : Type} (a : α) : (Except.ok a : Except ε α).toOption = some a := rfl

@[simp] theorem toOpt_err {ε α : Type} (e : ε) : (Except.error e : Except ε α).toOption = none :=
  rfl

@[simp] theorem exc_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α).bind f = f a := rfl

@[simp] theorem exc_bind_err {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e : Except ε α).bind f = .error e := rfl

@[simp] theorem exc_map_ok {ε α β : Type} (a : α) (f : α → β) :
    (Except.ok a : Except ε α).map f = .ok (f a) := rfl

@[simp] theorem exc_map_err {ε α β : Type} (e : ε) (f : α → β) :
    (Except.error e : Except ε α).map f = .error e := rfl

open DH.Coupling

/-- The public checks of Alice's step that do not depend on her draws. -/
def aChecks (o : Ops t) (uk : AliceLT t Msg) (B : Bundle t) : Bool :=
  decide (B.identity = uk.pin) && o.verify B.identity (o.encodeEC B.signed) B.signedSig &&
    o.verify B.identity (o.encodePQ B.kyber) B.kyberSig

/-- Alice's core on `(ss, ct)` is her Diffie-Hellman part followed by the derivation. -/
theorem aliceCore_toOption (o : Ops t) (uk : AliceLT t Msg) (B : Bundle t) (a : EC t)
    (self : Bool) (ss : t.Bytes) (ct : t.CT) :
    (aliceCore o (pOf uk B a self) (.ok (ss, ct))).1.toOption =
      (aliceDH o uk B a).toOption.bind fun dA =>
        (o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss).toOption.map fun keys =>
          (keys, ct, mkKM dA ss) := by
  rw [aliceCore_ok]
  simp only [pOf, aliceDH]
  rcases o.agree uk.ik.2 B.signed with _ | d₁ <;> simp [Except.toOption]
  rcases o.agree a.2 B.identity with _ | d₂ <;> simp [Except.toOption]
  rcases o.agree a.2 B.signed with _ | d₃ <;> simp [Except.toOption]
  rcases (B.one.mapM fun Y => o.agree a.2 Y) with _ | d₄ <;> simp [Except.toOption]
  rcases o.derive d₁ d₂ d₃ d₄ ss <;> rfl

/-- Alice's step on a base key `a` and an encapsulation `(ss, ct)`, as an option. -/
theorem aliceTry_tp (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t) (a : EC t)
    (ss : t.Bytes) (ct : t.CT) :
    (aliceTry o prm uk B (.ok a) (.ok (ss, ct))).toOption =
      if aChecks o uk B = true then
        (o.account uk.ik.1 prm.a B.identity prm.b).toOption.bind fun self =>
          (aliceDH o uk B a).toOption.bind fun dA =>
            (o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss).toOption.map fun keys =>
              (⟨pOf uk B a self, keys, ct⟩ : AView t)
      else none := by
  rw [aliceTry_toOption]
  unfold aChecks
  split
  · congr 1; funext self
    rw [aliceCore_toOption]
    rcases aliceDH o uk B a with _ | dA <;> simp [Except.toOption]
    rcases o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss <;> rfl
  · rfl

variable [DecidableEq t.PK] [DecidableEq t.CT]

/-- Alice's accepted record on a base key `a` and an encapsulation `(ss, ct)`. -/
theorem aliceAccept_tp (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (a : EC t) (ss : t.Bytes) (ct : t.CT) :
    aliceAccept o prm uk B (.ok a) (.ok (ss, ct)) =
      if aChecks o uk B = true then
        (o.account uk.ik.1 prm.a B.identity prm.b).toOption.bind fun self =>
          (aliceDH o uk B a).toOption.bind fun dA =>
            (o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss).toOption.map fun keys =>
              ((⟨pOf uk B a self, keys, ct⟩ : AView t),
                (⟨B.kyber, ct, ss, aliceAD ⟨pOf uk B a self, keys, ct⟩, mkKM dA ss⟩ :
                  AliceRec t))
      else none := by
  have hnone : (aliceTry o prm uk B (.ok a) (.ok (ss, ct))).toOption = none →
      aliceAccept o prm uk B (.ok a) (.ok (ss, ct)) = none := by
    intro h1
    unfold aliceAccept
    rcases h : aliceTry o prm uk B (.ok a) (.ok (ss, ct)) with _ | av
    · rfl
    · rw [h] at h1; cases h1
  by_cases hc : aChecks o uk B = true
  · have hc' := hc
    simp only [aChecks, Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨⟨hpin, hv₁⟩, hv₂⟩ := hc'
    rw [if_pos hc]
    rcases hacc : o.account uk.ik.1 prm.a B.identity prm.b with e | self
    · rw [hnone (by rw [aliceTry_tp, if_pos hc, hacc]; rfl)]; rfl
    · rw [aliceAccept_eq_core o prm uk B a ss ct self hpin hv₁ hv₂ hacc, aliceCore_toOption]
      rcases aliceDH o uk B a with _ | dA
      · rfl
      · rcases hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss with _ | keys <;>
          simp [hdv, Except.toOption]
  · rw [if_neg hc, hnone (by rw [aliceTry_tp, if_neg hc])]

theorem aliceTry_err_key (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (e : t.Err) (enc : Ans t (t.Bytes × t.CT)) :
    (aliceTry o prm uk B (.error e) enc).isOk = false := by
  unfold aliceTry trustOf
  by_cases hpin : B.identity = uk.pin
  swap
  · simp [aliceStep, liftExcept, hpin, Except.isOk, Except.toBool]; rfl
  have hd : decide (B.identity = uk.pin) = true := decide_eq_true hpin
  clear hpin
  by_cases h₁ : o.verify B.identity (o.encodeEC B.signed) B.signedSig = true
  swap
  · simp [aliceStep, liftExcept, hd, h₁, Except.isOk, Except.toBool]; rfl
  by_cases h₂ : o.verify B.identity (o.encodePQ B.kyber) B.kyberSig = true
  swap
  · simp [aliceStep, liftExcept, hd, h₁, h₂, Except.isOk, Except.toBool]; rfl
  simp [aliceStep, liftExcept, hd, h₁, h₂, Except.isOk, Except.toBool]; rfl

theorem aliceAccept_err_key (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t)
    (e : t.Err) (enc : Ans t (t.Bytes × t.CT)) : aliceAccept o prm uk B (.error e) enc = none := by
  have h0 := aliceTry_err_key o prm uk B e enc
  unfold aliceAccept
  rcases h : aliceTry o prm uk B (.error e) enc with e' | av
  · rfl
  · rw [h] at h0; cases h0

/-- The target path with the derivation on `ss`: Alice's Diffie-Hellman part, the derivation,
and her step with the constant derivation give her accepted record. -/
theorem tp_accept (o : Ops t) (prm : UParams t) (uk : AliceLT t Msg) (B : Bundle t) (a : EC t)
    (ss : t.Bytes) (ct : t.CT) :
    (match aliceDH o uk B a with
      | .ok dA =>
          match (o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss).toOption with
          | some ks =>
              (aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B (.ok a)
                (.ok (ss, ct))).toOption.map fun av =>
                  (av, (⟨B.kyber, ct, ss, aliceAD av, mkKM dA ss⟩ : AliceRec t))
          | none => none
      | .error _ => none) = aliceAccept o prm uk B (.ok a) (.ok (ss, ct)) := by
  rw [aliceAccept_tp]
  rcases hd : aliceDH o uk B a with _ | dA
  · simp only [toOpt_err, Option.bind_none]; split <;> simp
  · rcases hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss with _ | keys
    · simp only [hdv, toOpt_err, toOpt_ok, Option.bind_some, Option.map_none]
      split <;> simp
    · simp only [hdv, toOpt_ok, Option.bind_some, Option.map_some]
      rw [aliceTry_tp]
      have hc : aChecks { o with derive := fun _ _ _ _ _ => .ok keys } uk B = aChecks o uk B := rfl
      have hd' : aliceDH { o with derive := fun _ _ _ _ _ => .ok keys } uk B a =
          aliceDH o uk B a := rfl
      rw [hc, hd', hd]
      split
      · rcases o.account uk.ik.1 prm.a B.identity prm.b with _ | self
        · rfl
        · simp only [toOpt_ok, Option.bind_some, Option.map_some]
      · rfl

end TPath

section BobCore

theorem bobPrefix_decaps (o : Ops t) (D : t.SK → t.CT → Ans t t.Bytes) (prm : UParams t)
    (tk : BobLT t) (s : BobSession t) (w : Wire t) :
    bobPrefix { o with decaps := D } prm tk s w = bobPrefix o prm tk s w := rfl

theorem bobCore_at (o : Ops t) (D : t.SK → t.CT → Ans t t.Bytes) (p : BParams t) :
    bobCore { o with decaps := D } p =
      bobCore { o with decaps := fun _ _ => D p.kyber.2 p.ct } p := rfl

/-- Bob's core with a constant successful decapsulation `v`: his Diffie-Hellman part, then the
derivation on `v`. -/
theorem bobCore_const_ok (o : Ops t) (p : BParams t) (v : t.Bytes) :
    bobCore { o with decaps := fun _ _ => .ok v } p =
      (bobDH o p).bind fun dB =>
        (o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 v).map fun keys => (keys, mkKM dB v) := by
  simp only [bobCore, bobDH]
  rcases hc : o.canonical p.base
  · simp [hc]; rfl
  · rcases h₁ : o.agree p.signed.2 p.remote with _ | d₁ <;> simp [h₁] <;> try rfl
    rcases h₂ : o.agree p.identity.2 p.base with _ | d₂ <;> simp [h₂] <;> try rfl
    rcases h₃ : o.agree p.signed.2 p.base with _ | d₃ <;> simp [h₃] <;> try rfl
    rcases h₄ : (p.one.mapM fun k => o.agree k.2 p.base) with _ | d₄ <;> simp [h₄] <;> try rfl

/-- Bob's core with a constant failed decapsulation fails. -/
theorem bobCore_const_err (o : Ops t) (p : BParams t) (e : t.Err) :
    bobCore { o with decaps := fun _ _ => .error e } p =
      (bobDH o p).bind fun _ => .error e := by
  simp only [bobCore, bobDH]
  rcases hc : o.canonical p.base
  · simp [hc]; rfl
  · rcases h₁ : o.agree p.signed.2 p.remote with _ | d₁ <;> simp [h₁] <;> try rfl
    rcases h₂ : o.agree p.identity.2 p.base with _ | d₂ <;> simp [h₂] <;> try rfl
    rcases h₃ : o.agree p.signed.2 p.base with _ | d₃ <;> simp [h₃] <;> try rfl
    rcases h₄ : (p.one.mapM fun k => o.agree k.2 p.base) with _ | d₄ <;> simp [h₄] <;> try rfl

variable [DecidableEq t.PK] [DecidableEq t.CT]

theorem loggedOps_eq (o : Ops t) (log : UAKELog t) (pk : t.PK) :
    loggedOps o true log pk = { o with decaps := (loggedOps o true log pk).decaps } := by
  unfold loggedOps; rcases log.alice <;> rfl

/-- Bob's logged step through his prefix and his core with the logged decapsulation. -/
theorem loggedBob_prefix (o : Ops t) (prm : UParams t) (log : UAKELog t) (tk : BobLT t)
    (s : BobSession t) (w : Wire t) :
    loggedBob o prm true log tk s w =
      match bobPrefix o prm tk s w with
      | .ok (some p) =>
          (bobCore { o with decaps := fun _ _ =>
              (loggedOps o true log s.pq.1).decaps p.kyber.2 p.ct } p).toOption.map
            fun r => ((⟨p, r.1⟩ : BView t), r.2)
      | _ => none := by
  dsimp only [loggedBob]
  rw [bobTry_eq_prefix, loggedOps_eq o log s.pq.1, bobPrefix_decaps]
  rcases bobPrefix o prm tk s w with _ | _ | p
  · rfl
  · rfl
  · simp only [Except.bind]
    rw [← bobCore_at]
    rcases h : bobCore { o with decaps := (loggedOps o true log s.pq.1).decaps } p with
      _ | ⟨keys, km⟩
    · simp [h, Except.map]
    · simp [h, Except.map, Except.toOption]

end BobCore

section Eligible

variable {Msg : Type} [DecidableEq t.Pub]

/-- **Alice's target path on an eligible bundle.** With a valid identity key pair and a Kyber key
of the right shape, every draw is a valid base key and a good secret, her Diffie-Hellman part
succeeds and is good, her step with any constant derivation returns a view, and the derivation
returns on every good secret. -/
theorem tpath_facts (o : Ops t) (prm : UParams t) (valid : EC t → Prop) (shape : PQ t → Prop)
    (good : t.Bytes → Prop) (cipher : t.CT → Prop) (h : ModelReqs o valid shape good cipher)
    (uk : AliceLT t Msg) (huk : valid uk.ik) (B : Bundle t) (hel : aliceEligible o prm uk B = true)
    (k : PQ t) (hk : k ∈ support o.pqKeys) (hB : B.kyber = k.1)
    (z : Ans t (EC t) × Ans t (t.Bytes × t.CT)) (hz : z ∈ support (o.aliceDraw B.kyber)) :
    ∃ a ss ct, z = (.ok a, .ok (ss, ct)) ∧ valid a ∧ good ss ∧
      ∃ dA, aliceDH o uk B a = .ok dA ∧ goodIn good dA ∧
        (∀ ks, (aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk B (.ok a)
          (.ok (ss, ct))).isOk = true) ∧
        (∀ v, good v → ∃ ks, o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 v = .ok ks) := by
  rw [hB] at hz
  obtain ⟨a, ss, ct, rfl, ha, hss, -⟩ := h.aliceDrawValid k (h.pqShape k hk) z hz
  have hagree : ∀ Y, (o.agree a.2 Y).isOk = (o.agree uk.ik.2 Y).isOk := fun Y =>
    Bool.eq_iff_iff.2 (h.agreeErrorPublic a uk.ik Y ha huk)
  have hel' := hel
  simp only [aliceEligible, Bool.and_eq_true, decide_eq_true_eq] at hel'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h₁⟩, h₂⟩, h₄⟩ := hel'
  obtain ⟨d₁, hd₁⟩ : ∃ d, o.agree uk.ik.2 B.signed = .ok d := by
    rcases hx : o.agree uk.ik.2 B.signed with e | d
    · rw [hx] at h₁; cases h₁
    · exact ⟨d, rfl⟩
  have hok : ∀ Y, (o.agree uk.ik.2 Y).isOk = true → ∃ d, o.agree a.2 Y = .ok d ∧ good d := by
    intro Y hY
    rw [← hagree] at hY
    rcases hx : o.agree a.2 Y with e | d
    · rw [hx] at hY; cases hY
    · exact ⟨d, rfl, h.agreeGood a Y d ha hx⟩
  obtain ⟨d₂, hd₂, hg₂⟩ := hok B.identity h₂
  obtain ⟨d₃, hd₃, hg₃⟩ := hok B.signed (by rw [hd₁]; rfl)
  have h4 : ∃ d₄ : Option t.Bytes, B.one.mapM (o.agree a.2) = .ok d₄ ∧ ∀ d ∈ d₄, good d := by
    rcases hone : B.one with _ | Y
    · exact ⟨none, rfl, fun _ h => by cases h⟩
    · rw [hone] at h₄
      simp only [Option.all_some] at h₄
      obtain ⟨d, hd, hg⟩ := hok Y h₄
      exact ⟨some d, by simp [Option.mapM_some, hd], fun d' h' => by
        cases h'; exact hg⟩
  obtain ⟨d₄, hd₄, hg₄⟩ := h4
  have hg₁ : good d₁ := h.agreeGood uk.ik B.signed d₁ huk hd₁
  refine ⟨a, ss, ct, rfl, ha, hss, (d₁, d₂, d₃, d₄), ?_, ⟨hg₁, hg₂, hg₃, hg₄⟩, ?_, ?_⟩
  · simp only [aliceDH, hd₁, hd₂, hd₃]
    rw [show (B.one.mapM fun Y => o.agree a.2 Y) = B.one.mapM (o.agree a.2) from rfl, hd₄]
    rfl
  · intro ks
    rw [Eligible.aliceTry_isOk_eq_eligible_core o _ prm uk B a ss ct hagree
      (fun _ _ _ _ _ _ _ _ => ⟨ks, rfl⟩)]
    exact hel
  · intro v hv
    obtain ⟨ks, hks, -⟩ := h.deriveReturns d₁ d₂ d₃ d₄ v hg₁ hg₂ hg₃ hg₄ hv
    exact ⟨ks, hks⟩

end Eligible

section Maps

variable {Msg C : Type} [DecidableEq Msg] {prm : UParams t} {σ₁ σ₂ η₁ τ₁ η₂ τ₂ : Type}
  (H₁ : Hooks t Msg C η₁ τ₁ (StateT σ₁ ProbComp)) (H₂ : Hooks t Msg C η₂ τ₂ (StateT σ₂ ProbComp))
  (fη : η₁ → η₂) (fτ : τ₁ → τ₂) (ρ : σ₁ → σ₂)

open EnvMap

/-- Alice's party steps commute with the maps when her hooks do. -/
theorem alice_step_map (s : σ₁)
    (hA : ∀ uk B, (fun z => (z.1.map (Prod.map id (Prod.map id fτ)), ρ z.2)) <$>
      (H₁.alice uk B).run s = (H₂.alice uk B).run (ρ s))
    (hE : ∀ g k ad m s, (fun z => (z.1, ρ z.2)) <$> (H₁.aliceEnc g k ad m).run s =
      (H₂.aliceEnc (fτ g) k ad m).run (ρ s))
    (hD : ∀ g k ad c, (fun z => (z.1, ρ z.2)) <$> (H₁.aliceDec g k ad c).run s =
      (H₂.aliceDec (fτ g) k ad c).run (ρ s))
    (st : AliceState t Msg τ₁) (w : UMsg t C) :
    (fun z => (mapR (mapA fτ) z.1, ρ z.2)) <$> ((initiator prm H₁).step st w).run s =
      ((initiator prm H₂).step (mapA fτ st) w).run (ρ s) := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [initiator, mapA, mapR]; done)
  · simp only [initiator, mapA, StateT.run_bind]
    rw [← hA uk' B, bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | ⟨av, enc, g⟩, s'⟩
    · simp [mapR]
    · simp only [Option.map_some, Prod.map_apply, id_eq, StateT.run_bind]
      rw [← hE g av.keys (aliceAD av) uk'.msg s', bind_map_left, map_bind]
      refine bind_congr (m := ProbComp) fun z => ?_
      simp [mapR, mapA]
  · simp only [initiator, mapA, StateT.run_bind]
    rw [← hD g av.keys (aliceAD av) c, bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | m, s'⟩
    · simp [mapR]
    · by_cases hm : m = uk'.msg <;> simp [hm, mapR, mapA]

/-- Bob's party steps commute with the maps when his hooks do. -/
theorem bob_step_map (s : σ₁)
    (hK : ∀ tk sess h wi, (fun z => (z.1.map (Prod.map id fτ), ρ z.2)) <$>
      (H₁.bobKeys tk sess h wi).run s = (H₂.bobKeys tk sess (fη h) wi).run (ρ s))
    (hD : ∀ g k ad c s, (fun z => (z.1, ρ z.2)) <$> (H₁.bobDec g k ad c).run s =
      (H₂.bobDec (fτ g) k ad c).run (ρ s))
    (hE : ∀ g k ad m s, (fun z => (z.1, ρ z.2)) <$> (H₁.bobEnc g k ad m).run s =
      (H₂.bobEnc (fτ g) k ad m).run (ρ s))
    (st : BobState t η₁ τ₁) (w : UMsg t C) :
    (fun z => (mapR (mapB fη fτ) z.1, ρ z.2)) <$> ((recipient prm H₁).step st w).run s =
      ((recipient prm H₂).step (mapB fη fτ st) w).run (ρ s) := by
  rcases st with _ | ⟨tk, sess, h⟩ | ⟨tk, sess, h, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try (simp [recipient, mapB, mapR]; done)
  simp only [recipient, mapB, StateT.run_bind]
  rw [← hK tk sess h wi, bind_map_left, map_bind]
  refine bind_congr (m := ProbComp) fun z => ?_
  rcases z with ⟨_ | ⟨bv, g⟩, s'⟩
  · simp [mapR]
  · simp only [Option.map_some, Prod.map_apply, id_eq, StateT.run_bind]
    rw [← hD g bv.keys (bobAD bv) c s', bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | m, s''⟩
    · simp [mapR]
    · simp only [StateT.run_bind]
      rw [← hE g bv.keys (bobAD bv) m s'', bind_map_left, map_bind]
      refine bind_congr (m := ProbComp) fun z => ?_
      simp [mapR, mapB]

/-- Bob's initialization commutes with the maps when his opening hook does. -/
theorem init_map (tk : BobLT t) (s : σ₁)
    (hO : (fun z => (z.1.map (Prod.map id fη), ρ z.2)) <$> (H₁.openT tk).run s =
      (H₂.openT tk).run (ρ s)) :
    (fun z => (mapI (mapB fη fτ) z.1, ρ z.2)) <$> ((recipient prm H₁).init tk).run s =
      ((recipient prm H₂).init tk).run (ρ s) := by
  simp only [recipient]
  rcases tk.spkSig with e | σ
  · simp [mapI, mapB]
  · simp only [StateT.run_bind]
    rw [← hO, bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | ⟨sess, h⟩, s'⟩ <;> simp [mapI, mapB]

end Maps

section Forget

open EnvMap OpSteps

variable {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (i : ℕ) (uk : AliceLT t Msg)
  (tk : BobLT t)

/-- Forget the ghost of the chosen opening. -/
def forgetS (s : PQState t) : PQState t := { s with slotPair := none }

omit [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key] in
theorem liftM_run_st {σ α : Type} (x : ProbComp α) (s : σ) :
    (liftM x : StateT σ ProbComp α).run s = (fun a => (a, s)) <$> x := by
  simp [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]

theorem kdf_forget (d : GIn t) (v : t.Bytes) (s : PQState t) :
    (fun z => (z.1, forgetS z.2)) <$> (kdf o keysMode d v).run s =
      (kdf o keysMode d v).run (forgetS s) := by
  unfold kdf
  split
  · have h : (forgetS s).table = s.table := rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, h]
    rcases s.table.lookup d with _ | y
    · simp [liftM_run_st, StateT.run_modify, forgetS]
    · simp
  · simp

theorem forget_aliceHook (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) :
    (fun z => (z.1.map (Prod.map id (Prod.map id id)), forgetS z.2)) <$>
        ((pqCore o ae prm hasOPK kind keysMode ed (some i) false false none uk tk).alice uk'
          B).run s =
      ((pqCore o ae prm hasOPK kind keysMode ed none false false none uk tk).alice uk' B).run
        (forgetS s) := by
  have hT : targetOk tk (forgetS s) B = targetOk tk s B := rfl
  have ht : (forgetS s).tgt = s.tgt := rfl
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   StateT.run_bind, StateT.run_get, pure_bind, hT, ht, Bool.false_eq_true,
    ↓reduceIte]
  by_cases hc : (aliceEligible o prm uk' B && targetOk tk s B) = true
  · simp only [hc, ↓reduceIte, StateT.run_bind, liftM_run_st, bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩ <;> try (simp; done)
    rcases hd : aliceDH o uk' B a with _ | dA
    · simp [hd]
    · simp only [hd, StateT.run_bind, liftM_run_st, bind_map_left, map_bind, StateT.run_modify,
        pure_bind]
      refine bind_congr (m := ProbComp) fun e => ?_
      have hk := kdf_forget o keysMode dA e
        { s with tgt := some ⟨ss, e⟩, queried := s.queried ++ [dA] }
      simp only [forgetS] at hk ⊢
      rw [← hk, bind_map_left]
      refine bind_congr (m := ProbComp) fun z => ?_
      rcases z with ⟨_ | ks, s'⟩
      · simp
      · simp only
        rcases ha : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
          (.ok (ss, ct)) with _ | av
        · simp [ha]
        · simp [ha, StateT.run_modify]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_run_st,
      bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp
    · simp [StateT.run_bind, StateT.run_modify, forgetS]

theorem forget_bobHook (tk' : BobLT t) (sess : BobSession t) (h : Bool) (wi : Wire t)
    (s : PQState t) :
    (fun z => (z.1.map (Prod.map id id), forgetS z.2)) <$>
        ((pqCore o ae prm hasOPK kind keysMode ed (some i) false false none uk tk).bobKeys tk'
          sess h wi).run s =
      ((pqCore o ae prm hasOPK kind keysMode ed none false false none uk tk).bobKeys tk' sess
        ((fun _ => false) h) wi).run (forgetS s) := by
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases bobPrefix o prm tk' sess wi with _ | _ | p
  · simp
  · simp
  · have hg : tagOf (forgetS s) p = tagOf s p := rfl
    have hl : (forgetS s).log = s.log := rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, hl]
    rcases htg : tagOf s p with _ | rec
    · simp only
      rcases hss : (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct with _ | v
      · simp only [StateT.run_pure, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .error ‹_› } p with _ | ⟨keys, km⟩
        · simp [hb]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, forgetS]
          · simp [hb, ha]
      · simp only [StateT.run_modify, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
        · simp [hb, forgetS]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, forgetS]
          · simp [hb, ha, forgetS]
    · simp only
      rcases hbd : bobDH o p with _ | dB
      · simp
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        have hk := kdf_forget o keysMode dB rec.ss { s with queried := s.queried ++ [dB] }
        simp only [forgetS] at hk ⊢
        rw [← hk, bind_map_left, map_bind]
        refine bind_congr (m := ProbComp) fun z => ?_
        rcases z with ⟨_ | ks, s'⟩ <;> simp

theorem forget_openHook (tk' : BobLT t) (s : PQState t) :
    (fun z => (z.1.map (Prod.map id (fun _ => false)), forgetS z.2)) <$>
        ((pqCore o ae prm hasOPK kind keysMode ed (some i) false false none uk tk).openT
          tk').run s =
      ((pqCore o ae prm hasOPK kind keysMode ed none false false none uk tk).openT tk').run
        (forgetS s) := by
  have ho : (forgetS s).opens = s.opens := rfl
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   StateT.run_bind, StateT.run_get, pure_bind, ho, liftM_run_st,
    bind_map_left, StateT.run_modify, map_bind, StateT.run_pure, map_pure]
  cases kind
  · by_cases hc : i = s.opens
    · subst hc
      simp only [openAt, ↓reduceIte, reduceCtorEq, openDraw, bind_assoc, map_bind]
      cases hasOPK
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_map_left, map_bind, bind_assoc,
          pure_bind]
        refine bind_congr (m := ProbComp) fun pq => bind_congr (m := ProbComp) fun σ => ?_
        rcases σ with _ | σ <;> simp [afterOpenP, forgetS]
      · simp only [↓reduceIte, bind_map_left, map_bind, bind_assoc, pure_bind]
        refine bind_congr (m := ProbComp) fun opk => bind_congr (m := ProbComp) fun pq =>
          bind_congr (m := ProbComp) fun σ => ?_
        rcases σ with _ | σ <;> simp [afterOpenP, forgetS]
    · have hc' : some i ≠ some s.opens := fun h => hc (Option.some_inj.1 h)
      simp only [openAt, hc', ↓reduceIte, reduceCtorEq, bind_map_left]
      refine bind_congr (m := ProbComp) fun r => ?_
      rcases r with ⟨_ | sess, r⟩ <;> simp [afterOpenP, forgetS, hc']
  · simp only [openAt, bind_map_left]
    refine bind_congr (m := ProbComp) fun r => ?_
    rcases r with ⟨_ | sess, r⟩ <;> simp [afterOpenP, forgetS]

/-- The map of states that forgets the ghost of the chosen opening. -/
def forgetX (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed (some i) false
      false none uk tk)) × PQState t) :
    AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed none false false none uk
      tk)) × PQState t :=
  (envMap (mapA id) (mapB (fun _ => false) id) x.1, forgetS x.2)

/-- **Forgetting the ghost**, step by step: the world with the ghost of the opening `i`, mapped
by `forgetX`, is the slot-free world. -/
theorem forget_step (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed (some i) false
      false none uk tk)) × PQState t) :
    Prod.map id (forgetX o ae prm hasOPK kind keysMode ed i uk tk) <$>
        ((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed (some i) false false
          none uk tk) tk) q).run x =
      ((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed none false false none uk
          tk) tk) q).run (forgetX o ae prm hasOPK kind keysMode ed i uk tk x) :=
  DH.Coupling.flat_map_step (mapA id) (mapB (fun _ => false) id) forgetS tk x.1 x.2
    (fun w _ => alice_step_map _ _ id forgetS x.2
      (fun uk' B => forget_aliceHook o ae prm hasOPK kind keysMode ed i uk tk uk' B x.2)
      (fun _ _ _ _ _ => by simp [pqCore, liftM_run_st, forgetS])
      (fun _ _ _ _ => by simp [pqCore, forgetS]) _ w)
    (fun _ ts w _ _ => bob_step_map _ _ (fun _ => false) id forgetS x.2
      (fun tk' sess h wi => forget_bobHook o ae prm hasOPK kind keysMode ed i uk tk tk' sess h
        wi x.2)
      (fun _ _ _ _ _ => by simp [pqCore, forgetS])
      (fun _ _ _ _ _ => by simp [pqCore, liftM_run_st, forgetS]) _ w)
    (init_map _ _ (fun _ => false) id forgetS tk x.2
      (forget_openHook o ae prm hasOPK kind keysMode ed i uk tk tk x.2))
    (OpSteps.bobOut_mapB _ _) q

end Forget

section Logged

open OpSteps

variable {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (msg : Msg) (hasOPK : Bool) (kind : PrekeyKind) (uk : AliceLT t Msg)
  (tk : BobLT t)

open EnvMap

/-- The real hybrid world: the logged scheme with the bookkeeping of the hybrids. -/
abbrev realH := pqCore o ae prm hasOPK kind false (fun _ ss => pure ss) none false false none uk tk

theorem logged_aliceHook (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) :
    (fun z => (z.1.map (Prod.map id (Prod.map id Prod.fst)), z.2.log)) <$>
        ((realH o ae prm hasOPK kind uk tk).alice uk' B).run s =
      ((loggedHooks o ae prm msg hasOPK kind true).alice uk' B).run s.log := by
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   loggedHooks, StateT.run_bind, StateT.run_get, pure_bind,
    Bool.false_eq_true, ↓reduceIte, liftM_run_st, bind_map_left]
  by_cases hc : (aliceEligible o prm uk' B && targetOk tk s B) = true
  · simp only [hc, ↓reduceIte, StateT.run_bind, liftM_run_st, bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases z with ⟨_ | a, _ | ⟨ss, ct⟩⟩
    · simp [aliceAccept]
    · simp [aliceAccept_err_key]
    · simp [aliceAccept]
    · rw [← tp_accept]
      rcases hd : aliceDH o uk' B a with _ | dA
      · simp [hd]
      · simp only [hd, StateT.run_bind, liftM_run_st, bind_map_left, map_bind, StateT.run_modify,
          pure_bind, kdf, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        rcases hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 ss with _ | ks
        · simp [hdv]
        · simp only [hdv, toOpt_ok]
          rcases ha : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
            (.ok (ss, ct)) with _ | av
          · simp [ha]
          · simp [ha, StateT.run_modify]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftM_run_st,
      bind_map_left, map_bind]
    refine bind_congr (m := ProbComp) fun z => ?_
    rcases aliceAccept o prm uk' B z.1 z.2 with _ | ⟨av, rec⟩
    · simp
    · simp [StateT.run_modify]

theorem tagOf_some {st : PQState t} {p : BParams t} {rec : AliceRec t}
    (h : tagOf st p = some rec) :
    st.dhA.isSome ∧ st.log.alice = some rec ∧ p.kyber.1 = rec.pk ∧ p.ct = rec.ct := by
  unfold tagOf at h
  rcases hd : st.dhA with _ | dA <;> rcases ha : st.log.alice with _ | r <;> simp [hd, ha] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  simp [h1, h2]

theorem loggedOps_tag {st : PQState t} {p : BParams t} {rec : AliceRec t} (sess : BobSession t)
    (h : tagOf st p = some rec) (hk : p.kyber = sess.pq) :
    (loggedOps o true st.log sess.pq.1).decaps p.kyber.2 p.ct = .ok rec.ss := by
  obtain ⟨-, ha, hpk, hct⟩ := tagOf_some h
  simp only [loggedOps, ha, substDecaps, ← hk, hpk, hct, and_self, ↓reduceIte]

theorem logged_bobHook (tk' : BobLT t) (sess : BobSession t) (h : Bool) (wi : Wire t)
    (s : PQState t) :
    (fun z => (z.1.map (Prod.map id Prod.fst), z.2.log)) <$>
        ((realH o ae prm hasOPK kind uk tk).bobKeys tk' sess h wi).run s =
      ((loggedHooks o ae prm msg hasOPK kind true).bobKeys tk' sess ((fun _ => ()) h) wi).run
        s.log := by
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   loggedHooks, StateT.run_bind, StateT.run_get, pure_bind,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [loggedBob_prefix]
  rcases hp : bobPrefix o prm tk' sess wi with _ | _ | p
  · simp [hp]
  · simp [hp]
  · have hk := Erasure.bobPrefix_kyber o prm tk' sess wi p hp
    simp only [hp, StateT.run_bind, StateT.run_get, pure_bind]
    rcases htg : tagOf s p with _ | rec
    · simp only [htg]
      rcases hss : (loggedOps o true s.log sess.pq.1).decaps p.kyber.2 p.ct with e | v
      · simp only [hss, StateT.run_pure, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩
        · simp [hb]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, StateT.run_set]
          · simp [hb, ha]
      · simp only [hss, StateT.run_modify, pure_bind]
        rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩
        · simp [hb]
        · by_cases ha : s.log.alice.isNone = true
          · simp [hb, ha, StateT.run_modify, StateT.run_set]
          · simp [hb, ha]
    · simp only [htg]
      rw [loggedOps_tag o sess htg hk, bobCore_const_ok]
      have ha : s.log.alice.isNone = false := by rw [(tagOf_some htg).2.1]; rfl
      rcases hbd : bobDH o p with _ | dB
      · simp [hbd]
      · simp only [hbd, StateT.run_bind, StateT.run_modify, pure_bind, kdf, Bool.false_eq_true,
          ↓reduceIte, StateT.run_pure]
        rcases hdv : o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 rec.ss with _ | ks
        · simp [hdv]
        · have ha' : s.log.alice ≠ none := by
            rw [(tagOf_some htg).2.1]; exact Option.some_ne_none _
          simp [hdv, ha']

theorem logged_openHook (tk' : BobLT t) (s : PQState t) :
    (fun z => (z.1.map (Prod.map id (fun _ => ())), z.2.log)) <$>
        ((realH o ae prm hasOPK kind uk tk).openT tk').run s =
      ((loggedHooks o ae prm msg hasOPK kind true).openT tk').run s.log := by
  simp only [pqCore, tPath, fbPath, tagPath, offPath,
   loggedHooks, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_st,
    bind_map_left, StateT.run_modify, map_bind, StateT.run_pure, map_pure]
  have h0 : openAt o hasOPK kind none none s.opens tk' = (·, none) <$> openDraw o hasOPK kind tk'
      := by
    unfold openAt; cases kind <;> simp
  rw [h0, bind_map_left]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with _ | sess <;> simp [afterOpenP]

/-- The map of states of the real hybrid world to the logged scheme. -/
def toLog (x : AKE.UAKE.Env (uakeSim prm (realH o ae prm hasOPK kind uk tk)) × PQState t) :
    AKE.UAKE.Env (uakeLogged o ae prm msg hasOPK kind true) × UAKELog t :=
  (envMap (mapA Prod.fst) (mapB (fun _ => ()) Prod.fst) x.1, x.2.log)

/-- **The real hybrid world maps to the logged scheme**, step by step. -/
theorem logged_step (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (realH o ae prm hasOPK kind uk tk)) × PQState t) :
    Prod.map id (toLog o ae prm msg hasOPK kind uk tk) <$>
        ((flatImpl (prm := prm) (realH o ae prm hasOPK kind uk tk) tk) q).run x =
      ((flatImpl (prm := prm) (loggedHooks o ae prm msg hasOPK kind true) tk) q).run
        (toLog o ae prm msg hasOPK kind uk tk x) :=
  DH.Coupling.flat_map_step (mapA Prod.fst) (mapB (fun _ => ()) Prod.fst) PQState.log tk x.1 x.2
    (fun w _ => alice_step_map _ _ Prod.fst PQState.log x.2
      (fun uk' B => logged_aliceHook o ae prm msg hasOPK kind uk tk uk' B x.2)
      (fun _ _ _ _ _ => by simp [pqCore, loggedHooks, liftM_run_st])
      (fun _ _ _ _ => by simp [pqCore, loggedHooks]) _ w)
    (fun _ ts w _ _ => bob_step_map _ _ (fun _ => ()) Prod.fst PQState.log x.2
      (fun tk' sess h wi => logged_bobHook o ae prm msg hasOPK kind uk tk tk' sess h wi x.2)
      (fun _ _ _ _ _ => by simp [pqCore, loggedHooks])
      (fun _ _ _ _ _ => by simp [pqCore, loggedHooks, liftM_run_st]) _ w)
    (init_map _ _ (fun _ => ()) Prod.fst PQState.log tk x.2
      (logged_openHook o ae prm msg hasOPK kind uk tk tk x.2))
    (OpSteps.bobOut_mapB _ _) q

end Logged

section Inv

variable {Msg C : Type}
  [DecidableEq t.Pub] [DecidableEq t.PK] [DecidableEq t.CT] [DecidableEq t.Bytes]
  [DecidableEq Msg] [DecidableEq C] [SampleableType t.Key]
  (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
  (prm : UParams t) (hasOPK : Bool) (kind : PrekeyKind) (keysMode : Bool)
  (ed : Option (TgtSec t) → t.Bytes → ProbComp t.Bytes) (gs : Option ℕ) (gi rawTrue : Bool)
  (pin : Option (PQ t)) (uk : AliceLT t Msg) (tk : BobLT t) (gr : Bool)
  {kd : ProbComp (Keys t)}

open EnvMap OpSteps

/-- The long-term input, session and handle of a live state of Bob. -/
def bobSess {η τ : Type} : BobState t η τ → Option (BobLT t × BobSession t × η)
  | .dead => none
  | .awaiting tk s h => some (tk, s, h)
  | .done tk s h _ _ => some (tk, s, h)

/-- A session with handle `true` holds the key pair of the chosen opening: the fixed pair for
one-time keys, the last-resort pair otherwise. -/
def HandleOk (sess : BobSession t) : Prop :=
  gs.isSome ∧ (kind = .lastResort → ∃ σ, tk.lr = some (sess.pq, σ)) ∧
    (kind = .oneTime → ∀ p, pin = some p → sess.pq = p)

/-- A live session of Bob holds `tk`, a drawn Kyber pair and a drawn one-time key, and a handle
`true` only on the key pair of the chosen opening. -/
def BobOk {τ : Type} (st : BobState t Bool τ) : Prop :=
  ∀ x, bobSess st = some x → x.1 = tk ∧ x.2.1.pq ∈ support o.pqKeys ∧
    (∀ k, x.2.1.opk = some k → k ∈ support o.ecKeys) ∧
      (x.2.2 = true → HandleOk kind gs pin tk x.2.1)

/-- The Kyber key of a successful target attempt in a per-slot world: first published by the
chosen opening, or the last-resort key. -/
def GateRec (i : ℕ) (pubs : List (ℕ × t.PK)) (pk : t.PK) : Prop :=
  match kind with
  | .oneTime => firstPub pubs pk = some i
  | .lastResort => kyberPublished .lastResort tk [] pk = true

/-- The invariant of the hybrid worlds. -/
structure HInv (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi
    rawTrue pin uk tk kd)) × PQState t) : Prop where
  /-- Alice in `start` holds `uk`, and nothing of her attempts is recorded. -/
  start : ∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) = .start uk' →
    uk' = uk ∧ x.2.log.alice = none ∧ x.2.dhA = none ∧ x.2.tgt = none
  /-- Alice out of `start` has a record. -/
  sent : (∀ uk', (x.1.challenge.state : AliceState t Msg (Tag t)) ≠ .start uk') →
    x.2.log.alice.isSome
  /-- A successful target attempt has a record with the effective secret. -/
  target : ∀ dA, x.2.dhA = some dA → ∃ rec g, x.2.log.alice = some rec ∧ x.2.tgt = some g ∧
    rec.ss = g.eff ∧ rec.km = mkKM dA g.eff ∧ (∃ k ∈ support o.pqKeys, rec.pk = k.1) ∧
    (gr = true → GateRec kind tk (gs.getD 0) x.2.published rec.pk) ∧
    (kind = .oneTime → rec.pk ∈ x.2.published.map Prod.snd)
  /-- Every live session is fine. -/
  bob : ∀ ts ∈ x.1.tSessions, BobOk o kind gs pin tk (ts.state : BobState t Bool (Tag t))
  /-- Every published key is drawn, with a counter below the number of openings, and the chosen
  opening publishes the fixed pair. -/
  pub : ∀ c pk, (c, pk) ∈ x.2.published → c < x.2.opens ∧ (∃ k ∈ support o.pqKeys, pk = k.1) ∧
    (kind = .oneTime → ∀ i p, gs = some i → pin = some p → c = i → pk = p.1) ∧
    (kind = .lastResort → kyberPublished .lastResort tk [] pk = true)
  /-- The counters of the published keys increase. -/
  sorted : x.2.published.Pairwise fun a b => a.1 < b.1
  /-- The recorded effective secret is an outcome of `ed` on the recorded secret of the draw. -/
  eff : ∀ g, x.2.tgt = some g → g.eff ∈ support (ed none g.raw)

/-- `kdf` changes only the table, and returns keys in the table mode. -/
theorem kdf_mem (d : GIn t) (v : t.Bytes) (s : PQState t) (z)
    (hz : z ∈ support ((kdf o keysMode d v kd).run s)) :
    z.2 = { s with table := z.2.table } ∧ (keysMode = true → z.1.isSome) ∧
      (keysMode = false → z.1 = (o.derive d.1 d.2.1 d.2.2.1 d.2.2.2 v).toOption) := by
  unfold kdf at hz
  cases keysMode
  · simp at hz; subst hz; simp
  · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hz
    rcases hl : s.table.lookup d with _ | y <;> simp only [hl] at hz
    · simp [StateT.run_bind, liftM_run_st, StateT.run_modify] at hz
      obtain ⟨y, -, rfl⟩ := hz
      simp
    · simp at hz; subst hz; simp

/-- Bob's step on the target path keeps everything but `queried` and the table. -/
theorem tagPath_mem (p : BParams t) (rec : AliceRec t) (s : PQState t) (z)
    (hz : z ∈ support ((tagPath o keysMode p rec).run s)) :
    z.2.log = s.log ∧ z.2.dhA = s.dhA ∧ z.2.tgt = s.tgt ∧ z.2.published = s.published ∧
      z.2.opens = s.opens ∧ z.2.keyed = s.keyed ∧ z.2.slotPair = s.slotPair ∧
      ∀ bv g, z.1 = some (bv, g) → ∃ dB, bobDH o p = .ok dB ∧ bv.params = p ∧
        g = (mkKM dB rec.ss, (dB, true)) := by
  unfold tagPath at hz
  rcases hb : bobDH o p with _ | dB <;> simp only [hb] at hz
  · simp at hz; subst hz; simp
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind, support_bind, Set.mem_iUnion,
      exists_prop] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hk := (kdf_mem o keysMode dB rec.ss _ y hy).1
    rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz <;> simp at hz <;> subst hz <;>
      rw [hk] <;> simp

/-- Bob's step off the target path keeps everything but `keyed` and the log's `pre`. -/
theorem offPath_mem (p : BParams t) (ss? : Ans t t.Bytes) (noRec : Bool) (s : PQState t) (z)
    (hz : z ∈ support ((offPath o p ss? noRec).run s)) :
    z.2.log.alice = s.log.alice ∧ z.2.dhA = s.dhA ∧ z.2.tgt = s.tgt ∧
      z.2.published = s.published ∧ z.2.opens = s.opens ∧ z.2.slotPair = s.slotPair ∧
      z.2.queried = s.queried ∧ z.2.table = s.table ∧
      ∀ bv g, z.1 = some (bv, g) → ∃ keys v, ss? = .ok v ∧
        bobCore { o with decaps := fun _ _ => ss? } p = .ok (keys, g.1) ∧ bv = ⟨p, keys⟩ ∧
        g.2 = (dhPart g.1, false) ∧ (p.kyber.1, v) ∈ z.2.keyed ∧ g.1.2.2.2.2 = v := by
  unfold offPath at hz
  have hcore : ∀ v keys km, bobCore { o with decaps := fun _ _ => .ok v } p = .ok (keys, km) →
      km.2.2.2.2 = v := by
    intro v keys km h
    rw [bobCore_const_ok] at h
    rcases hb : bobDH o p with _ | dB <;> rw [hb] at h
    · cases h
    · simp only [exc_bind_ok] at h
      rcases hd : o.derive dB.1 dB.2.1 dB.2.2.1 dB.2.2.2 v with _ | k <;> rw [hd] at h
      · cases h
      · cases h; rfl
  have herr : ∀ e r, bobCore { o with decaps := fun _ _ => .error e } p ≠ .ok r := by
    intro e r h
    rw [bobCore_const_err] at h
    rcases hb : bobDH o p with _ | dB <;> rw [hb] at h <;> cases h
  rcases ss? with e | v
  · simp only [StateT.run_bind, StateT.run_pure, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .error e } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; simp
    · exact absurd hb (herr e _)
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hz
    rcases hb : bobCore { o with decaps := fun _ _ => .ok v } p with _ | ⟨keys, km⟩ <;>
      simp only [hb] at hz
    · simp at hz; subst hz; simp
    · cases noRec
      · simp at hz; subst hz
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro bv g h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨keys, v, rfl, by simp [hb], rfl, rfl, by simp, hcore v keys km hb⟩
      · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro bv g h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨keys, v, rfl, by simp [hb], rfl, rfl, by simp, hcore v keys km hb⟩


/-- The outcomes of Alice's target path. -/
theorem tPath_mem (g : Option (TgtSec t)) (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t)
    (z) (hz : z ∈ support ((tPath o prm keysMode ed g uk' B kd).run s)) :
    z.2.published = s.published ∧ z.2.opens = s.opens ∧ z.2.slotPair = s.slotPair ∧
      z.2.keyed = s.keyed ∧ (z.1 = none → z.2.log = s.log ∧ z.2.dhA = s.dhA) ∧
      ∀ av enc gg, z.1 = some (av, enc, gg) → ∃ a ss ct dA e ks,
        enc = .ok (ss, ct) ∧ (.ok a, .ok (ss, ct)) ∈ support (o.aliceDraw B.kyber) ∧
        aliceDH o uk' B a = .ok dA ∧ e ∈ support (ed g ss) ∧ gg = (mkKM dA e, (dA, true)) ∧
        z.2.log = { s.log with alice := some ⟨B.kyber, ct, e, aliceAD av, mkKM dA e⟩ } ∧
        z.2.dhA = some dA ∧ z.2.tgt = some ⟨ss, e⟩ ∧
        aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a) (.ok (ss, ct)) =
          .ok av ∧ (keysMode = false → o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 e = .ok ks) := by
  unfold tPath at hz
  simp only [StateT.run_bind, liftM_run_st, bind_map_left, support_bind, Set.mem_iUnion,
    exists_prop] at hz
  obtain ⟨⟨key, enc⟩, hdraw, hz⟩ := hz
  rcases key with ek | a <;> rcases enc with ee | ⟨ss, ct⟩
  all_goals try (simp at hz; subst hz; simp; done)
  rcases hd : aliceDH o uk' B a with _ | dA <;> simp only [hd] at hz
  · simp at hz; subst hz; simp
  simp only [StateT.run_bind, liftM_run_st, bind_map_left, StateT.run_modify, pure_bind,
    support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨e, he, y, hy, hz⟩ := hz
  obtain ⟨hy2, -, hy3⟩ := kdf_mem o keysMode dA e _ y hy
  rcases hy1 : y.1 with _ | ks <;> simp only [hy1] at hz
  · simp at hz; subst hz
    rw [hy2]
    refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => by simp at h⟩
  rcases ha : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
    (.ok (ss, ct)) with _ | av <;> simp only [ha] at hz
  · simp at hz; subst hz
    rw [hy2]
    refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => by simp at h⟩
  · simp [StateT.run_bind, StateT.run_modify] at hz; subst hz
    rw [hy2]
    refine ⟨rfl, rfl, rfl, rfl, fun h => by simp at h, ?_⟩
    intro av' enc' gg h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨a, ss, ct, dA, e, ks, rfl, hdraw, hd, he, rfl, rfl, rfl, rfl, ha, fun hk => ?_⟩
    have := hy3 hk
    rw [hy1] at this
    rcases hdv : o.derive dA.1 dA.2.1 dA.2.2.1 dA.2.2.2 e with _ | k <;> rw [hdv] at this <;>
      simp at this
    rw [this]

/-- The outcomes of Alice's fallback path. -/
theorem fbPath_mem (uk' : AliceLT t Msg) (B : Bundle t) (s : PQState t) (z)
    (hz : z ∈ support ((fbPath o prm uk' B).run s)) :
    (z.1 = none ∧ z.2 = s) ∨ ∃ key enc av rec, (key, enc) ∈ support (o.aliceDraw B.kyber) ∧
      aliceAccept o prm uk' B key enc = some (av, rec) ∧
      z = (some (av, enc, (rec.km, (dhPart rec.km, false))),
        { s with log := { s.log with alice := some rec } }) := by
  unfold fbPath at hz
  simp only [StateT.run_bind, liftM_run_st, bind_map_left, support_bind, Set.mem_iUnion,
    exists_prop] at hz
  obtain ⟨⟨key, enc⟩, hdraw, hz⟩ := hz
  rcases hacc : aliceAccept o prm uk' B key enc with _ | ⟨av, rec⟩ <;> simp only [hacc] at hz
  · left; simp at hz; subst hz; simp
  · right
    simp [StateT.run_bind, StateT.run_modify] at hz
    exact ⟨key, enc, av, rec, hdraw, hacc, hz⟩


section Pres

variable (valid : EC t → Prop) (shape : PQ t → Prop) (good : t.Bytes → Prop) (cipher : t.CT → Prop)

/-- On an eligible bundle with a drawn Kyber key, every outcome of the target path succeeds, when
the effective secrets of good secrets are good. -/
theorem tPath_some (h : ModelReqs o valid shape good cipher) (g : Option (TgtSec t))
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed g ss), good e) (uk' : AliceLT t Msg) (huk : valid
        uk'.ik) (B : Bundle t)
    (hel : aliceEligible o prm uk' B = true) (k : PQ t) (hk : k ∈ support o.pqKeys)
    (hB : B.kyber = k.1) (s : PQState t) (z)
    (hz : z ∈ support ((tPath o prm keysMode ed g uk' B kd).run s)) : z.1.isSome := by
  unfold tPath at hz
  simp only [StateT.run_bind, liftM_run_st, bind_map_left, support_bind, Set.mem_iUnion,
    exists_prop] at hz
  obtain ⟨zd, hdraw, hz⟩ := hz
  obtain ⟨a, ss, ct, rfl, -, hss, dA, hd, -, hok, hder⟩ :=
    tpath_facts o prm valid shape good cipher h uk' huk B hel k hk hB zd hdraw
  simp only [hd, StateT.run_bind, liftM_run_st, bind_map_left, StateT.run_modify, pure_bind,
    support_bind, Set.mem_iUnion, exists_prop] at hz
  obtain ⟨e, he, y, hy, hz⟩ := hz
  have hge := hed ss hss e he
  obtain ⟨-, hy1, hy2⟩ := kdf_mem o keysMode dA e _ y hy
  obtain ⟨ks, hks⟩ : ∃ ks, y.1 = some ks := by
    cases keysMode
    · obtain ⟨ks, hks⟩ := hder e hge
      exact ⟨ks, by rw [hy2 rfl, hks]; rfl⟩
    · exact Option.isSome_iff_exists.1 (hy1 rfl)
  simp only [hks] at hz
  have ha := hok ks
  rcases hav : aliceTry { o with derive := fun _ _ _ _ _ => .ok ks } prm uk' B (.ok a)
    (.ok (ss, ct)) with _ | av
  · rw [hav] at ha; cases ha
  · simp only [hav] at hz
    simp [StateT.run_bind, StateT.run_modify] at hz
    subst hz; rfl

omit [DecidableEq t.Pub] [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg]
  [DecidableEq C] [SampleableType t.Key] in
/-- The sessions of an opening: drawn Kyber and one-time keys, the fixed pair at the chosen
opening, and the last-resort pair for a last-resort key. -/
theorem openAt_mem (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hpin : ∀ p, pin = some p → p ∈ support o.pqKeys) (c : ℕ) (r)
    (hr : r ∈ support (openAt o hasOPK kind gs pin c tk)) :
    ∀ sess, r.1 = some sess → sess.pq ∈ support o.pqKeys ∧
      (∀ k, sess.opk = some k → k ∈ support o.ecKeys) ∧
      (kind = .lastResort → ∃ σ, tk.lr = some (sess.pq, σ)) ∧
      (kind = .oneTime → ∀ i p, gs = some i → pin = some p → c = i → sess.pq = p) := by
  intro sess hs
  have hdraw : ∀ x ∈ support (openDraw o hasOPK kind tk), x = some sess →
      sess.pq ∈ support o.pqKeys ∧ (∀ k, sess.opk = some k → k ∈ support o.ecKeys) ∧
        (kind = .lastResort → ∃ σ, tk.lr = some (sess.pq, σ)) := by
    intro x hx hxs
    subst hxs
    refine ⟨?_, DH.Coupling.openDraw_opk o hasOPK kind tk sess hx, ?_⟩
    · cases hasOPK <;> cases kind <;> rcases htk : tk.lr with _ | ⟨pq, _ | σ⟩ <;>
        simp [openDraw, htk] at hx
      all_goals first
        | (obtain ⟨a, b, hab, i, -, hi⟩ := hx
           rcases i with _ | σ' <;> simp at hi
           subst hi; exact hab)
        | (obtain ⟨a, b, -, a₁, b₁, hab, i, -, hi⟩ := hx
           rcases i with _ | σ' <;> simp at hi
           subst hi; exact hab)
        | (subst hx; exact hlr _ _ htk)
        | (obtain ⟨a, b, -, hσ⟩ := hx; subst hσ; exact hlr _ _ htk)
    · intro hk; subst hk
      cases hasOPK <;> rcases htk : tk.lr with _ | ⟨pq, _ | σ⟩ <;> simp [openDraw, htk] at hx
      · subst hx; exact ⟨_, rfl⟩
      · obtain ⟨a, b, -, hσ⟩ := hx; subst hσ; exact ⟨_, rfl⟩
  unfold openAt at hr
  cases kind
  · by_cases hc : gs = some c
    · rw [if_pos hc] at hr
      rcases hpn : pin with _ | p <;> cases hasOPK <;> simp [hpn] at hr
      · obtain ⟨a, b, hab, i, -, hi⟩ := hr
        rcases i with _ | σ <;> simp at hi <;> subst hi <;> simp at hs
        subst hs
        exact ⟨hab, (fun k hk => by simp at hk), (fun h => by cases h),
          fun _ _ _ _ hp _ => by cases hp⟩
      · obtain ⟨a, b, hk', a₁, b₁, hab, i, -, hi⟩ := hr
        rcases i with _ | σ <;> simp at hi <;> subst hi <;> simp at hs
        subst hs
        exact ⟨hab, fun k hk => (by simp at hk; subst hk; exact hk'), (fun h => by cases h),
          fun _ _ _ _ hp _ => by cases hp⟩
      · obtain ⟨i, -, hi⟩ := hr
        rcases i with _ | σ <;> simp at hi <;> subst hi <;> simp at hs
        subst hs
        exact ⟨hpin p hpn, (fun k hk => by simp at hk), (fun h => by cases h),
          fun _ _ p' _ hp _ => (by cases hp; rfl)⟩
      · obtain ⟨a, b, hk', i, -, hi⟩ := hr
        rcases i with _ | σ <;> simp at hi <;> subst hi <;> simp at hs
        subst hs
        exact ⟨hpin p hpn, fun k hk => (by simp at hk; subst hk; exact hk'), (fun h => by cases h),
          fun _ _ p' _ hp _ => (by cases hp; rfl)⟩
    · rw [if_neg hc] at hr
      simp only [support_map, Set.mem_image] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      obtain ⟨h1, h2, h3⟩ := hdraw x hx hs
      exact ⟨h1, h2, h3, fun _ i p hi _ hci => absurd (hi.trans (by rw [hci])) hc⟩
  · simp only [support_map, Set.mem_image] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := hdraw x hx hs
    exact ⟨h1, h2, h3, fun h => by cases h⟩

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
theorem firstPub_append_some {pk : t.PK} {i : ℕ} (l m : List (ℕ × t.PK))
    (h : firstPub l pk = some i) : firstPub (l ++ m) pk = some i := by
  unfold firstPub at h ⊢
  rw [List.find?_append]
  rcases hf : l.find? (fun x => decide (x.2 = pk)) with _ | x <;> rw [hf] at h
  · cases h
  · rw [hf]; exact h

omit [DecidableEq t.CT] [DecidableEq t.Bytes] [DecidableEq Msg] [DecidableEq C]
  [SampleableType t.Key] in
theorem firstPub_mem {l : List (ℕ × t.PK)} {pk : t.PK} {i : ℕ} (h : firstPub l pk = some i) :
    (i, pk) ∈ l := by
  unfold firstPub at h
  rcases hf : l.find? (fun x => decide (x.2 = pk)) with _ | x <;> rw [hf] at h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    rw [← h, ← hp]
    exact hm

variable {o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr} in
/-- A bundle that passes the guard of Alice's target path carries a drawn Kyber key. -/
theorem guard_shaped (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs
      gi rawTrue pin uk tk kd)) × PQState t) (hx : HInv o ae prm hasOPK kind keysMode ed gs
          gi rawTrue
      pin uk tk gr x)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys) (B : Bundle t)
    (hg : (if gi then gateAt kind tk (gs.getD 0) x.2 B else targetOk tk x.2 B) = true) :
    ∃ k ∈ support o.pqKeys, B.kyber = k.1 := by
  have hlr' : kyberPublished .lastResort tk [] B.kyber = true → ∃ k ∈ support o.pqKeys,
      B.kyber = k.1 := by
    intro h
    simp only [kyberPublished, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨pq, σ⟩, hl, hpk⟩ := h
    exact ⟨pq, hlr pq σ hl, hpk.symm⟩
  have hpub : B.kyber ∈ x.2.published.map Prod.snd → ∃ k ∈ support o.pqKeys, B.kyber = k.1 := by
    intro h
    simp only [List.mem_map] at h
    obtain ⟨⟨c, pk⟩, hm, hpk⟩ := h
    rw [← hpk]
    exact (hx.pub c pk hm).2.1
  cases gi
  · simp only [Bool.false_eq_true, ↓reduceIte, targetOk, Bool.or_eq_true,
      decide_eq_true_eq] at hg
    rcases hg with hg | hg
    · exact hpub hg
    · exact hlr' hg
  · simp only [↓reduceIte, gateAt] at hg
    cases kind
    · simp only [decide_eq_true_eq] at hg
      exact hpub (List.mem_map.2 ⟨_, firstPub_mem hg, rfl⟩)
    · exact hlr' hg


/-- The outcomes of Bob's step hook keep Alice's record, the target fields and the openings. -/
theorem bobKeys_frame (tk' : BobLT t) (sess : BobSession t) (hh : Bool) (wi : Wire t)
    (s : PQState t) (z)
    (hz : z ∈ support (((pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk
      tk kd).bobKeys tk' sess hh wi).run s)) :
    z.2.log.alice = s.log.alice ∧ z.2.dhA = s.dhA ∧ z.2.tgt = s.tgt ∧
      z.2.published = s.published ∧ z.2.opens = s.opens ∧ z.2.slotPair = s.slotPair := by
  simp only [pqCore] at hz
  rcases hp : bobPrefix o prm tk' sess wi with _ | _ | p <;> simp only [hp] at hz
  · simp at hz; subst hz; simp
  · simp at hz; subst hz; simp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases htg : tagOf s p with _ | rec <;> simp only [htg] at hz
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := offPath_mem o p _ _ s z hz
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := tagPath_mem o keysMode p rec s z hz
    exact ⟨by rw [h1], h2, h3, h4, h5, h6⟩

/-- The outcomes of Bob's party step: a rejection, or the waiting session done with its handle;
the records and openings are kept. -/
theorem bob_step_mem (st : BobState t Bool (Tag t)) (w : UMsg t C) (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin
      uk tk kd)).step st w).run s)) :
    (z.1 = .reject ∨ ∃ tk' sess hh bv g w', st = .awaiting tk' sess hh ∧
      z.1 = .acceptAndSend (.done tk' sess hh bv g) w' true) ∧
    z.2.log.alice = s.log.alice ∧ z.2.dhA = s.dhA ∧ z.2.tgt = s.tgt ∧
      z.2.published = s.published ∧ z.2.opens = s.opens ∧ z.2.slotPair = s.slotPair := by
  rcases st with _ | ⟨tk', sess, hh⟩ | ⟨tk', sess, hh, bv, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     simp at hz; subst hz; exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [recipient, StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bobKeys_frame o ae prm hasOPK kind keysMode ed gs gi rawTrue
    pin uk tk tk' sess hh wi s y hy
  rcases hy1 : y.1 with _ | ⟨bv, g⟩ <;> simp only [hy1] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨Or.inl rfl, f1, f2, f3, f4, f5, f6⟩
  simp only [pqCore, StateT.run_bind, StateT.run_pure, pure_bind] at hz
  rcases hd : ae.decrypt bv.keys.chain (bobAD bv) c with _ | m <;> simp only [hd] at hz
  · change z ∈ support (pure (_, y.2) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨Or.inl rfl, f1, f2, f3, f4, f5, f6⟩
  rw [StateT.run_bind, liftM_run_st, bind_map_left] at hz
  obtain ⟨c', -, hz⟩ := support_bind_exists hz
  change z ∈ support (pure (_, y.2) : ProbComp _) at hz
  obtain rfl := (mem_support_pure_iff _ _).1 hz
  exact ⟨Or.inr ⟨tk', sess, hh, bv, g, _, rfl, rfl⟩, f1, f2, f3, f4, f5, f6⟩

/-- The outcomes of Bob's initialization: a dead session with the state unchanged or after an
opening, or a waiting session from an opening. -/
theorem init_mem (s : PQState t) (z)
    (hz : z ∈ support (((recipient prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin
      uk tk kd)).init tk).run s)) :
    (z.1 = .waitForMsg .dead ∧ z.2 = s) ∨ ∃ r ∈ support (openAt o hasOPK kind gs pin s.opens tk),
      z.2 = afterOpenP s r ∧ (r.1 = none → z.1 = .waitForMsg .dead) ∧
      ∀ sess, r.1 = some sess → ∃ σ, z.1 = .speakFirst (.awaiting tk sess
        (decide (gs = some s.opens) || (gs.isSome && decide (kind = .lastResort))))
        (.bundle (bundleOf prm tk σ sess)) := by
  simp only [recipient] at hz
  rcases hσ : tk.spkSig with e | σ <;> simp only [hσ] at hz
  · left
    change z ∈ support (pure (_, s) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨rfl, rfl⟩
  right
  rw [StateT.run_bind] at hz
  obtain ⟨y, hy, hz⟩ := support_bind_exists hz
  simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind, liftM_run_st, bind_map_left,
    StateT.run_modify] at hy
  obtain ⟨r, hr, hy⟩ := support_bind_exists hy
  change y ∈ support (pure (_, _) : ProbComp _) at hy
  obtain rfl := (mem_support_pure_iff _ _).1 hy
  refine ⟨r, hr, ?_⟩
  rcases hr1 : r.1 with _ | sess <;> simp only [hr1, Option.map_none, Option.map_some] at hz
  · change z ∈ support (pure (_, _) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    exact ⟨rfl, (fun _ => rfl), fun _ h => by cases h⟩
  · change z ∈ support (pure (_, _) : ProbComp _) at hz
    obtain rfl := (mem_support_pure_iff _ _).1 hz
    refine ⟨rfl, (fun h => by cases h), fun sess' h => ?_⟩
    cases h
    exact ⟨σ, rfl⟩

/-- The outcomes of Alice's party step: an unchanged rejection, the outcome of her hook on a
bundle in `start`, or her completion on a confirmation. -/
theorem alice_step_mem (st : AliceState t Msg (Tag t)) (w : UMsg t C) (s : PQState t) (z)
    (hz : z ∈ support (((initiator prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin
      uk tk kd)).step st w).run s)) :
    (z.1 = .reject ∧ z.2 = s) ∨
    (∃ uk' B y, st = .start uk' ∧ w = .bundle B ∧ y ∈ support (((pqCore o ae prm hasOPK kind
      keysMode ed gs gi rawTrue pin uk tk kd).alice uk' B).run s) ∧
      ((y.1 = none ∧ z = (.reject, y.2)) ∨ ∃ av enc g w', y.1 = some (av, enc, g) ∧
        z = (.acceptAndSend (.sent uk' av enc g) w' false, y.2))) ∨
    (∃ uk' av enc g, st = .sent uk' av enc g ∧ z = (.complete (.done uk' av enc g), s)) := by
  rcases st with uk' | ⟨uk', av, enc, g⟩ | ⟨uk', av, enc, g⟩ <;> rcases w with B | ⟨wi, c⟩ | c
  all_goals try
    (change z ∈ support (pure (_, s) : ProbComp _) at hz
     obtain rfl := (mem_support_pure_iff _ _).1 hz
     exact Or.inl ⟨rfl, rfl⟩)
  · right; left
    simp only [initiator] at hz
    rw [StateT.run_bind] at hz
    obtain ⟨y, hy, hz⟩ := support_bind_exists hz
    refine ⟨uk', B, y, rfl, rfl, hy, ?_⟩
    rcases hy1 : y.1 with _ | ⟨av, enc, g⟩ <;> simp only [hy1] at hz
    · left
      change z ∈ support (pure (_, y.2) : ProbComp _) at hz
      obtain rfl := (mem_support_pure_iff _ _).1 hz
      exact ⟨rfl, rfl⟩
    · right
      simp only [pqCore] at hz
      rw [StateT.run_bind, liftM_run_st, bind_map_left] at hz
      obtain ⟨c', -, hz⟩ := support_bind_exists hz
      change z ∈ support (pure (_, y.2) : ProbComp _) at hz
      obtain rfl := (mem_support_pure_iff _ _).1 hz
      exact ⟨av, enc, g, _, rfl, rfl⟩
  · simp only [initiator, pqCore] at hz
    rcases hd : ae.decrypt av.keys.pqr (aliceAD av) c with _ | m <;>
      simp only [hd, pure_bind] at hz
    · left
      change z ∈ support (pure (_, s) : ProbComp _) at hz
      obtain rfl := (mem_support_pure_iff _ _).1 hz
      exact ⟨rfl, rfl⟩
    · by_cases hm : m = uk'.msg
      · right; right
        rw [if_pos hm] at hz
        change z ∈ support (pure (_, s) : ProbComp _) at hz
        obtain rfl := (mem_support_pure_iff _ _).1 hz
        exact ⟨uk', av, enc, g, rfl, rfl⟩
      · left
        rw [if_neg hm] at hz
        change z ∈ support (pure (_, s) : ProbComp _) at hz
        obtain rfl := (mem_support_pure_iff _ _).1 hz
        exact ⟨rfl, rfl⟩

variable {o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr}

/-- The invariant moves to a state with the same challenge session, fine sessions of Bob and the
same records and openings. -/
theorem HInv.frame {e e' : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs
      gi rawTrue pin uk tk kd))} {s s' : PQState t}
    (hx : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr (e, s))
    (hc : e'.challenge.state = e.challenge.state)
    (hb : ∀ ts ∈ e'.tSessions, BobOk o kind gs pin tk (ts.state : BobState t Bool (Tag t)))
    (h1 : s'.log.alice = s.log.alice) (h2 : s'.dhA = s.dhA) (h3 : s'.tgt = s.tgt)
    (h4 : s'.published = s.published) (h5 : s'.opens = s.opens) :
    HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr (e', s') where
  start uk' hu := by
    rw [hc] at hu
    obtain ⟨a, b, c, d⟩ := hx.start uk' hu
    exact ⟨a, by rw [h1]; exact b, by rw [h2]; exact c, by rw [h3]; exact d⟩
  sent hu := by
    rw [h1]
    exact hx.sent fun uk' h => hu uk' (by rw [hc]; exact h)
  target dA hd := by
    rw [h2] at hd
    obtain ⟨rec, g, a, b, c, c₁, c₂, c₃, c₄⟩ := hx.target dA hd
    exact ⟨rec, g, by rw [h1]; exact a, by rw [h3]; exact b, c, c₁, c₂, by rw [h4]; exact c₃,
      by rw [h4]; exact c₄⟩
  bob := hb
  pub c pk hm := by
    rw [h4] at hm
    rw [h5]
    exact hx.pub c pk hm
  sorted := by rw [h4]; exact hx.sorted
  eff g hg := by rw [h3] at hg; exact hx.eff g hg

theorem mem_set_or {α : Type} {l : List α} {i : ℕ} {a b : α} (h : b ∈ l.set i a) :
    b ∈ l ∨ b = a := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The invariant of the hybrid worlds is kept by every step.** -/
theorem hinv_step (h : ModelReqs o valid shape good cipher) (huk : valid uk.ik)
    (hlr : ∀ pq σ, tk.lr = some (pq, σ) → pq ∈ support o.pqKeys)
    (hlr1 : kind = .oneTime → tk.lr = none) (hgr : gr = true → gi = true)
    (hpin : ∀ p, pin = some p → p ∈ support o.pqKeys)
    (hed : ∀ ss, good ss → ∀ e ∈ support (ed none ss), good e)
    (q : ℕ ⊕ AKE.UAKE.Op (UMsg t C))
    (x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk
      tk kd)) × PQState t)
    (hx : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr x) (z)
    (hz : z ∈ support (((flatImpl (prm := prm) (pqCore o ae prm hasOPK kind keysMode ed gs gi
      rawTrue pin uk tk kd) tk) q).run x)) :
    HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr z.2 := by
  refine Invariants.flat_rel _ tk (HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr)
    (fun _ y => HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr y) (fun _ h => h)
    ?_ ?_ ?_ ?_ q x hx z hz
  · -- Alice
    intro e s w hx _ z hz
    rcases alice_step_mem o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk _ w s z hz with
      ⟨h1, h2⟩ | ⟨uk', B, y, hst, hw, hy, hres⟩ | ⟨uk', av, enc, g, hst, hzz⟩
    · rw [h1, h2]; exact hx
    · obtain ⟨huk', hl, hdA, htg⟩ := hx.start uk' hst
      subst huk'
      simp only [pqCore, StateT.run_bind, StateT.run_get, pure_bind] at hy
      by_cases hg : (aliceEligible o prm uk' B &&
          (if gi then gateAt kind tk (gs.getD 0) s B else targetOk tk s B)) = true
      · rw [if_pos hg] at hy
        rw [Bool.and_eq_true] at hg
        obtain ⟨k, hk, hB⟩ := guard_shaped (e, s) hx hlr B hg.2
        have hsome := tPath_some o prm keysMode ed valid shape good cipher h s.tgt
          (by rw [htg]; exact hed) uk' huk B hg.1 k hk hB s y hy
        rcases hres with ⟨hnone, -⟩ | ⟨av, enc, g, w', hy1, hz⟩
        · rw [hnone] at hsome; cases hsome
        · obtain ⟨p1, p2, -, -, -, p6⟩ := tPath_mem o prm keysMode ed s.tgt uk' B s y hy
          obtain ⟨a, ss, ct, dA, e', ks, -, -, -, he', -, hlog, hdA', htg', -⟩ := p6 av enc g hy1
          rw [hz]
          refine ⟨fun uk'' hu => ?_, fun _ => ?_, fun dA'' hd'' => ?_, hx.bob, ?_, ?_, ?_⟩
          · cases hu
          · rw [hlog]; rfl
          · rw [hdA'] at hd''
            cases hd''
            refine ⟨_, _, by rw [hlog], htg', rfl, rfl, ⟨k, hk, hB⟩, fun hgr' => ?_,
              fun hko => ?_⟩
            swap
            · rw [p1]
              have hg2 := hg.2
              cases gi
              · simp only [Bool.false_eq_true, ↓reduceIte, targetOk, Bool.or_eq_true,
                  decide_eq_true_eq] at hg2
                rcases hg2 with hg2 | hg2
                · exact hg2
                · simp [kyberPublished, hlr1 hko] at hg2
              · simp only [↓reduceIte, gateAt, hko, decide_eq_true_eq] at hg2
                exact List.mem_map.2 ⟨_, firstPub_mem hg2, rfl⟩
            have hg2 := hg.2
            rw [hgr hgr'] at hg2
            simp only [↓reduceIte] at hg2
            rw [p1]
            unfold GateRec
            unfold gateAt at hg2
            cases kind
            · simp only [decide_eq_true_eq] at hg2
              exact hg2
            · exact hg2
          · intro c pk hm
            rw [p1] at hm; rw [p2]
            exact hx.pub c pk hm
          · rw [p1]; exact hx.sorted
          · intro g' hg'
            rw [htg'] at hg'
            cases hg'
            rw [htg] at he'
            exact he'
      · rw [if_neg hg] at hy
        rcases fbPath_mem o prm uk' B s y hy with ⟨hn, hy2⟩ | ⟨key, enc, av, rec, -, -, hyy⟩
        · rcases hres with ⟨-, hz⟩ | ⟨av, enc, g, w', hy1, -⟩
          · rw [hz, hy2]; exact hx
          · rw [hn] at hy1; cases hy1
        · rcases hres with ⟨hnone, -⟩ | ⟨av', enc', g', w', hy1, hz⟩
          · rw [hyy] at hnone; cases hnone
          · rw [hz, hyy]
            refine ⟨fun uk'' hu => ?_, fun _ => rfl, fun dA'' hd'' => ?_, hx.bob, hx.pub, hx.sorted,
              hx.eff⟩
            · cases hu
            · simp only at hd''; rw [hdA] at hd''; cases hd''
    · rw [hzz]
      refine ⟨fun uk'' hu => ?_, fun _ => hx.sent fun uk'' h' => ?_, hx.target, hx.bob, hx.pub,
        hx.sorted, hx.eff⟩
      · cases hu
      · rw [hst] at h'; cases h'
  · -- Bob
    intro e s sid ts w hx hts hk z hz
    obtain ⟨hr, f1, f2, f3, f4, f5, -⟩ := bob_step_mem o ae prm hasOPK kind keysMode ed gs gi
      rawTrue pin uk tk _ w s z hz
    rcases hr with hr | ⟨tk', sess, hh, bv, g, w', hst, hr⟩
    · rw [hr]
      exact HInv.frame hx rfl hx.bob f1 f2 f3 f4 f5
    · rw [hr]
      refine HInv.frame hx rfl ?_ f1 f2 f3 f4 f5
      intro ts' hts'
      rcases mem_set_or hts' with h' | h'
      · exact hx.bob ts' h'
      · subst h'
        have hb := hx.bob ts (List.mem_of_getElem? hts)
        rw [hst] at hb
        exact hb
  · -- opening
    intro e s hx z hz
    have hmem : ∀ ts ∈ (openNext prm (pqCore o ae prm hasOPK kind keysMode ed gs gi rawTrue pin
        uk tk kd) e z.1).2.tSessions, ts ∈ e.tSessions ∨ ts.state = z.1.state := by
      intro ts hts
      simp only [openNext, List.mem_append, List.mem_singleton] at hts
      rcases hts with h | h
      · exact Or.inl h
      · exact Or.inr (by subst h; rfl)
    rcases init_mem o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk s z hz with
      ⟨h1, h2⟩ | ⟨r, hr, h2, hnone, hsome⟩
    · rw [h2]
      refine HInv.frame hx rfl ?_ rfl rfl rfl rfl rfl
      intro ts hts
      rcases hmem ts hts with h | h
      · exact hx.bob ts h
      · rw [h, h1]; intro x hx'; simp [AKE.UAKE.Party.InitResult.state, bobSess] at hx'
    · have hro := openAt_mem o hasOPK kind gs pin tk hlr hpin s.opens r hr
      rw [h2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun g hg => hx.eff g hg⟩
      · exact fun uk' hu => hx.start uk' hu
      · exact fun hu => hx.sent hu
      · intro dA hd
        obtain ⟨rec, g, a, b, c, c₁, c₂, c₃⟩ := hx.target dA hd
        obtain ⟨c₄, c₅⟩ := c₃
        refine ⟨rec, g, a, b, c, c₁, c₂, fun hgi => ?_, fun hko => ?_⟩
        swap
        · simp only [afterOpenP, List.map_append, List.mem_append]
          exact Or.inl (c₅ hko)
        have h3 := c₄ hgi
        unfold GateRec at h3 ⊢
        cases kind
        · exact firstPub_append_some _ _ h3
        · exact h3
      · intro ts hts
        rcases hmem ts hts with h | h
        · exact hx.bob ts h
        · rw [h]
          rcases hr1 : r.1 with _ | sess
          · rw [hnone hr1]; intro x hx'
            simp [AKE.UAKE.Party.InitResult.state, bobSess] at hx'
          · obtain ⟨σ, hz1⟩ := hsome sess hr1
            rw [hz1]
            intro x hx'
            simp only [AKE.UAKE.Party.InitResult.state, bobSess, Option.some.injEq] at hx'
            subst hx'
            obtain ⟨hq, hk, hl, ho⟩ := hro sess hr1
            refine ⟨rfl, hq, hk, fun hh => ⟨?_, hl, fun hkd p hp => ?_⟩⟩
            · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hh
              rcases hh with hh | hh
              · rw [hh]; rfl
              · exact hh.1
            · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hh
              rcases hh with hh | hh
              · exact ho hkd s.opens p hh hp rfl
              · rw [hkd] at hh; exact absurd hh.2 (by decide)
      · intro c pk hm
        simp only [afterOpenP, List.mem_append, Option.mem_toList, Option.mem_def,
          Option.map_eq_some_iff] at hm
        rcases hm with hm | ⟨sess, hs, he⟩
        · obtain ⟨a, b, c'⟩ := hx.pub c pk hm
          exact ⟨Nat.lt_succ_of_lt a, b, c'⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hq, -, hl, ho⟩ := hro sess hs
          refine ⟨Nat.lt_succ_self _, ⟨sess.pq, hq, rfl⟩, fun hkd i p hi hp hci => ?_,
            fun hkl => ?_⟩
          · rw [ho hkd i p hi hp hci]
          · obtain ⟨σ, hσ⟩ := hl hkl
            simp [kyberPublished, hσ]
      · simp only [afterOpenP]
        refine List.pairwise_append.2 ⟨hx.sorted, ?_, ?_⟩
        · rcases r.1 with _ | sess <;> simp
        · intro a ha b hb
          rcases hr1 : r.1 with _ | sess <;> rw [hr1] at hb <;> simp at hb
          rw [hb]
          exact (hx.pub a.1 a.2 ha).1
  · -- reveal
    intro e s sid hx
    simp only [revealNext]
    rcases hts : e.tSessions[sid]? with _ | ts
    · simp only [hts]; exact hx
    rcases hk : ts.key with _ | k
    · simp only [hts, hk]; exact hx
    simp only [hts, hk]
    refine HInv.frame hx rfl ?_ rfl rfl rfl rfl rfl
    intro ts' hts'
    rcases mem_set_or hts' with h' | h'
    · exact hx.bob ts' h'
    · subst h'
      exact hx.bob ts (List.mem_of_getElem? hts)

/-- The invariant holds at the start of the challenge stage. -/
theorem hinv_init : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr (kd := kd)
    (Flatten.initE uk, PQState.init t) where
  start uk' hu := by
    simp only [Flatten.initE] at hu
    cases hu
    exact ⟨rfl, rfl, rfl, rfl⟩
  sent hu := absurd rfl (hu uk)
  target dA hd := by cases hd
  bob ts hts := by simp [Flatten.initE] at hts
  pub c pk hm := by simp [PQState.init] at hm
  sorted := List.Pairwise.nil
  eff g hg := by cases hg

/-- The invariant is kept by the boundary of the stages. -/
theorem HInv.done {x : AKE.UAKE.Env (uakeSim prm (pqCore o ae prm hasOPK kind keysMode ed gs gi
      rawTrue pin uk tk kd)) × PQState t}
    (hx : HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr x) :
    HInv o ae prm hasOPK kind keysMode ed gs gi rawTrue pin uk tk gr (Flatten.doneE x.1, x.2) :=
  ⟨hx.start, hx.sent, hx.target, hx.bob, hx.pub, hx.sorted, hx.eff⟩

end Pres

end Inv

section Events

variable [DecidableEq t.PK] [DecidableEq t.Bytes]

/-- The target attempt succeeded. -/
def TFired (st : PQState t) : Prop := st.dhA.isSome

/-- The counter of the opening that first published Alice's Kyber key (`0` for a last-resort
key). -/
def slotOf (kind : PrekeyKind) (st : PQState t) : Option ℕ :=
  match kind with
  | .lastResort => some 0
  | .oneTime => st.log.alice.bind fun rec => firstPub st.published rec.pk

/-- The target attempt succeeded on a key first published by the opening `i`. -/
def GFired (kind : PrekeyKind) (i : ℕ) (st : PQState t) : Prop :=
  TFired st ∧ slotOf kind st = some i

/-- Alice accepted, and not on a key first published by the opening `i` through the target
path. -/
def SBad (kind : PrekeyKind) (i : ℕ) (st : PQState t) : Prop :=
  st.log.alice.isSome ∧ ¬GFired kind i st

/-- A session off the target path decapsulated her effective secret under Alice's Kyber key. -/
def HIT (st : PQState t) : Prop :=
  ∃ rec ∈ st.log.alice, ∃ g ∈ st.tgt, (rec.pk, g.eff) ∈ st.keyed

end Events

end

end PQ.Hybrids

end Protocols.Models.PQXDHGen.UAKE

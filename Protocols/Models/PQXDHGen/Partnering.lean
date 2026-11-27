/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
Adapted from Protocols/Models/PQXDH/UAKE/Partnering.lean.
-/
import Protocols.Models.PQXDHGen.UAKE
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Partnering

/-!
# Original-key partnering of the PQXDH model with fallible primitives

Alice's state and Bob's state are partners when both have accepted with the same associated data
and the same key material, as in `Protocols/Models/PQXDH/UAKE/Partnering.lean`. In the states of
`Protocols/Models/PQXDHGen/UAKE.lean` each party keeps the associated data and the key material
that it passed to the derivation. Alice's state has a session identifier once she accepts Bob's
confirmation, at `AState.done`, and Bob's state has one once he accepts her message, at
`BState.done`. Earlier states have none. The key identifiers, the signatures and the bytes of an
unsigned one-time prekey are not part of the identifier.
-/

open OracleSpec OracleComp AKE AKE.UAKE

namespace Protocols.Models.PQXDHGen

variable {t : Types} {Msg C IdC IdK : Type}

/-- The session identifier of Alice's state: her associated data and key material, once she has
accepted Bob's confirmation. Earlier states have none. -/
def initiatorSid : AState t Msg → Option ((t.Pub × t.Pub × t.PK) × KM t)
  | .done _ ad km => some (ad, km)
  | _ => none

/-- The session identifier of Bob's state: his associated data and key material, once he has
accepted Alice's message. Earlier states have none. -/
def recipientSid : BState t → Option ((t.Pub × t.Pub × t.PK) × KM t)
  | .done _ ad km => some (ad, km)
  | _ => none

/-- Original-key partnering for `uakeInitiator`: Alice's state and Bob's state are partners when
both have accepted with the same associated data and the same key material. -/
def originalKeyPartnering [DecidableEq t.Pub] [DecidableEq Msg]
    [DecidableEq IdC] [DecidableEq IdK]
    (o : Ops t) (ae : AEAD.Scheme ProbComp Msg t.Key (t.Pub × t.Pub × t.PK) C)
    (idEC : t.Pub → IdC) (idKEM : t.PK → IdK) (msg : Msg)
    (hasOPK : Bool) (kind : KyberPrekeyKind) :
    Partnering (uakeInitiator o ae idEC idKEM msg hasOPK kind) where
  partner sa sb := ∃ sid, initiatorSid sa = some sid ∧ recipientSid sb = some sid

end Protocols.Models.PQXDHGen

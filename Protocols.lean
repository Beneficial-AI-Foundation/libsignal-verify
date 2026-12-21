/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Jin Xing Lim
-/

import Protocols.Models.PQXDH
import Protocols.Models.PQXDHGen.Correctness
import Protocols.Models.PQXDHGen.Security
import Protocols.Models.PQXDHGen.Security.Fixtures
import Protocols.Models.PQXDHGen.Security.QueryBounds
import Protocols.PQXDH.Correctness
import Protocols.PQXDH.Correctness.AccountCheck
import Protocols.PQXDH.Correctness.Full
import Protocols.PQXDH.Correctness.KyberWrappers
import Protocols.PQXDH.Kdf
import Protocols.PQXDH.Security
import Protocols.PQXDH.Correctness.SessionSetup
import Protocols.PQXDH.X25519
import Protocols.Realization.RustOracleComp
import Protocols.Specs.AxiomSets
import Protocols.Specs.Models.PQXDH
import Protocols.Specs.Models.PQXDHGen
import Protocols.Specs.Models.PQXDHGen.Correctness
import Protocols.Specs.PQXDH
import Protocols.Specs.PQXDH.Correctness
import Protocols.ToMathlib
import Protocols.ToVCVio
import Protocols.ToVCVio.CryptoFoundations.AKE.UAKE.Budget
import Protocols.ToVCVio.CryptoFoundations.HardnessAssumptions.InvertingFixtures

/-! # Protocol security

Umbrella for the protocol-security library: the models library, the realisation of each protocol
on the extracted code, the semantics shared by realisations, the spec summaries that freeze the
headline statements, and material staged for VCVio and Mathlib. `Protocols/README.md` describes
the layout and its dependency rule. -/

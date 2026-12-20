/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Jin Xing Lim
-/

import ProtocolsTest.Models.PQXDH.PartneringFixtures
import ProtocolsTest.Models.PQXDHGen.FirstMessageFixtures
import ProtocolsTest.Models.PQXDHGen.Fixtures
import ProtocolsTest.PQXDH.CallerFaultFixtures
import ProtocolsTest.PQXDH.FaultFixtures
import ProtocolsTest.PQXDH.FirstMessageFixtures
import ProtocolsTest.PQXDH.PremiseFixtures
import ProtocolsTest.PQXDH.RecordFixtures
import ProtocolsTest.PQXDH.SecurityAxioms
import ProtocolsTest.ToVCVio.CryptoFoundations.AEADAxioms
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ExperimentFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.OpeningBudgetFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.TranscriptFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.TransportFixtures

/-! # Tests for the protocol-security library

Fixtures and examples that exercise `Protocols` without being part of it, mirroring VCVio's
`VCVioTest` library. -/

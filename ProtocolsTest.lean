/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Jin Xing Lim
-/

import ProtocolsTest.AxiomSets
import ProtocolsTest.Libsignal.StepFixtures
import ProtocolsTest.Models.PQXDH.Axioms
import ProtocolsTest.Models.PQXDH.PartneringFixtures
import ProtocolsTest.Models.PQXDH.SharedHopsFixtures
import ProtocolsTest.Models.PQXDHGen.CorrectnessAxioms
import ProtocolsTest.Models.PQXDHGen.FirstMessageFixtures
import ProtocolsTest.Models.PQXDHGen.Fixtures
import ProtocolsTest.Models.PQXDHGen.KemRenameFixtures
import ProtocolsTest.PQXDH.AEADAxioms
import ProtocolsTest.PQXDH.AEADFixtures
import ProtocolsTest.PQXDH.BAKEAxioms
import ProtocolsTest.PQXDH.BAKEFixtures
import ProtocolsTest.PQXDH.C2Axioms
import ProtocolsTest.PQXDH.C2Fixtures
import ProtocolsTest.PQXDH.CallerFaultFixtures
import ProtocolsTest.PQXDH.CodeSecurityFixtures
import ProtocolsTest.PQXDH.CorrectnessAxioms
import ProtocolsTest.PQXDH.FGAxioms
import ProtocolsTest.PQXDH.FGFixtures
import ProtocolsTest.PQXDH.FaithfulnessBAKE
import ProtocolsTest.PQXDH.FaithfulnessCorrectness
import ProtocolsTest.PQXDH.FaithfulnessFG
import ProtocolsTest.PQXDH.FaithfulnessUAKE
import ProtocolsTest.PQXDH.FaultFixtures
import ProtocolsTest.PQXDH.FirstMessageFixtures
import ProtocolsTest.PQXDH.FullAxioms
import ProtocolsTest.PQXDH.PremiseFixtures
import ProtocolsTest.PQXDH.RNDAxioms
import ProtocolsTest.PQXDH.RNDFixtures
import ProtocolsTest.PQXDH.RecordFixtures
import ProtocolsTest.PQXDH.SecurityAxioms
import ProtocolsTest.PQXDH.X25519Vectors
import ProtocolsTest.ToVCVio.CryptoFoundations.AEADAxioms
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ExperimentFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.HonestRelayFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.OpeningBudgetFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.ScoreFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.TranscriptFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.TransportFixtures
import ProtocolsTest.ToVCVio.CryptoFoundations.AKE.UAKE.UAKEAxioms

/-! # Tests for the protocol-security library

Fixtures, examples and axiom checks that exercise `Protocols` without being part of it, mirroring
VCVio's `VCVioTest` library. -/

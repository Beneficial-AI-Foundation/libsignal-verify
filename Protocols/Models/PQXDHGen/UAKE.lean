/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under the terms of the LICENSE file in the project root.
Authors: Alessandro D'Angelo
-/
import Protocols.Models.PQXDHGen.UAKE.Defs
import Protocols.Models.PQXDHGen.UAKE.Partnering
import Protocols.Models.PQXDHGen.UAKE.Premises
import Protocols.Models.PQXDHGen.UAKE.Games
import Protocols.Models.PQXDHGen.UAKE.Reductions
import Protocols.Models.PQXDHGen.UAKE.QueryBounds
import Protocols.Models.PQXDHGen.UAKE.Hops
import Protocols.Models.PQXDHGen.UAKE.Security
import Protocols.Models.PQXDHGen.UAKE.Fixtures

/-!
# The UAKE security statements of the PQXDH model with fallible primitives

This umbrella imports the UAKE experiment of the model (`Defs`), its partnering (`Partnering`), the
requirements, distributions and games (`Premises`), the logged experiment and the bad events
(`Games`), the named reductions (`Reductions`), the query bounds of the reductions
(`QueryBounds`), the steps of the bounds (`Hops`), the two bounds (`Security`) and the fixtures
(`Fixtures`). The proofs of the query bounds, of the steps and of the two bounds are not yet
written.
-/

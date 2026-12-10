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

This umbrella imports the modules of the UAKE security formalisation for `PQXDHGen`:

- `Defs`: the UAKE experiment of the model;
- `Partnering`: original-key partnering;
- `Premises`: the requirements, distributions, and security games;
- `Games`: the logged experiment and the bad events;
- `Reductions`: the named reductions;
- `QueryBounds`: the query bounds of the reductions;
- `Hops`: the intermediate steps of the security bounds;
- `Security`: the Diffie-Hellman and post-quantum security bounds;
- `Fixtures`: the proved sanity and non-vacuity fixtures.

The proofs in `QueryBounds`, `Hops`, and `Security` are deferred.
-/

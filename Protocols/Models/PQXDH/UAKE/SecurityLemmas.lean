/-
Copyright (c) 2026 Galois Inc. All rights reserved.
Released under the Apache License 2.0 as described in the file LICENSES/Apache-2.0.txt.
Authors: Ben Hamlin
Ported with changes from https://github.com/GaloisInc/libsignal-docs-and-models, see
Protocols/ATTRIBUTION.md.
-/
import Protocols.Models.PQXDH.UAKE.SecurityLemmas.Games
import Protocols.Models.PQXDH.UAKE.SecurityLemmas.SharedHops

/-!
# Security Lemmas for the PQXDH model

Game hops 1 to 4 of a UAKE security proof for `uakeInitiator`. They split the partnered UAKE
experiment over original-key partnering into a forgery branch (Alice's challenge session
completes and no session of Bob is her original-key partner) and an indistinguishability
branch (the adversary distinguishes the accepted session key from random). They split the
forgery branch into a signature forgery, a KEM public-key guess and a residual forgery event,
and bound the first two:

* Hop 1 (`advantage_le_forgeProb_add_indistAdvantage`, `SharedHops.lean`):
  replace the outright win awarded for a forgery with a fair coin flip; the
  partnered advantage is bounded by the forgery probability plus the modified
  experiment's advantage.
* Hop 2 (`forgeProb_le_sigForge_add_pqpkGuessed_add_forgeHonestGood`,
  `SharedHops.lean`): a forgery is a signature forgery, a KEM public-key
  collision or prediction, or a forgery on an honest bundle, whose keys are
  the signed keys as published, with separated KEM keys.
* Hop 3 (`sigForgeProb_le_sig`, `SharedHops.lean`): the joint unforgeability
  reduction for dishonest bundles (`SigReduction.sigAdversary`), bounding the
  signature forgery probability directly by that reduction's advantage (with
  query-bounded companion `sigForgeProb_le_sig_within` via `sigAdversary_within`).
  The signature forgery event compares signed keys, not signature bytes.
* Hop 4 (`pqpkGuessedProb_le`, `SharedHops.lean`): KEM public-key
  collisions and predictions reduce to guessing the public key output by
  `P.pqkem.keygen`.

The games and event predicates live in `SecurityLemmas/Games.lean`. Hops 1
and 2 are proven; they are purely probabilistic. Hop 4 is proven by a union bound over the
fresh key draws, with the lemmas of `SecurityLemmas/KeyGuessing.lean`. Hop 3 is proven by an
explicit reduction, built and compared with the real challenge phase in
`SecurityLemmas/SigReduction.lean`.

Hop 1 bounds the partnered advantage by `forgeProb` plus `indistAdvantage`. Under their premises,
hops 2 to 4 bound `forgeProb` by the signature reduction's advantage plus `q ^ 2 * εpk` and the
residual forgery probability `forgeHonestGoodProb`. No lemma of this model bounds
`forgeHonestGoodProb` or the indistinguishability advantage `indistAdvantage`, so the four hops
bound the partnered advantage only up to these two terms. The security bounds of PQXDH are those of
the model with fallible primitives, `Protocols.Models.PQXDHGen.pqxdh_secure_dh` and
`Protocols.Models.PQXDHGen.pqxdh_secure_kem`.
-/

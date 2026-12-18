import Lake
open Lake DSL

-- The book reads the Lean development of the enclosing repository. Its pins
-- (Lean, VCVio, Mathlib, Aeneas, EllipticCurve, curve25519-dalek) come from
-- the root package's manifest.
require Libsignal from ".."
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"d9b96c1f54f3347213fd7aa34ae757eb8df77ab5"

package LibsignalVerifyBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target] lean_lib LibsignalVerifyBlueprint

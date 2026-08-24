import Lake
open Lake DSL

package «HypersequentCalculus» where
  -- Additional package configuration options can be added here.
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b` instead of `fun a => b`
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «HypersequentCalculus» where
  -- Additional library configuration options can be added here.

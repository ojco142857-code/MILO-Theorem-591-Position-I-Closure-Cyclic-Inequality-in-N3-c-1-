import Lake
open Lake DSL

package «Teorema591CierrePosIMMMPC1» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema591CierrePosIMMMPC1» where
  roots := #[`Teorema591CierrePosIMMMPC1, `Teorema591CierrePosIMMMPC1Verificado]

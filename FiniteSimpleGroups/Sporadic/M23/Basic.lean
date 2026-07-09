/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Basic namespace for the M23 experiment

This project formalizes the fourth sporadic group target: Mathieu's group
`M23`, represented as a subgroup of `Equiv.Perm (Fin 23)`.

The public API is intended to live in the namespace `Sporadic`.
-/

namespace Sporadic

/-- The ambient permutation group for the degree-23 representation. -/
abbrev Perm23 : Type := Equiv.Perm (Fin 23)

end Sporadic

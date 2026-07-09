/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Basic namespace for the M24 experiment

This project formalizes the fifth sporadic group target: Mathieu's group
`M24`, represented as a subgroup of `Equiv.Perm (Fin 24)`.

The public API is intended to live in the namespace `Sporadic`.
-/

namespace Sporadic

/-- The ambient permutation group for the degree-24 representation. -/
abbrev Perm24 : Type := Equiv.Perm (Fin 24)

end Sporadic

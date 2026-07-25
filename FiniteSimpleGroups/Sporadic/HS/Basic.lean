/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Basic namespace for the HS experiment

This project formalizes the sixth sporadic group target: the Higman-Sims
group `HS`, represented as a subgroup of `Equiv.Perm (Fin 100)` acting on
the vertices of the Higman-Sims graph.

The public API is intended to live in the namespace `Sporadic`.
-/

namespace Sporadic

/-- The ambient permutation group for the degree-100 representation. -/
abbrev Perm100 : Type := Equiv.Perm (Fin 100)

end Sporadic

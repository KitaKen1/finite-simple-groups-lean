/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.L211.Basic
import FiniteSimpleGroups.Sporadic.J1.L211.Words
import FiniteSimpleGroups.Sporadic.J1.L211.Transitivity
import FiniteSimpleGroups.Sporadic.J1.L211.Unipotents
import FiniteSimpleGroups.Sporadic.J1.L211.Cardinality
import FiniteSimpleGroups.Sporadic.J1.L211.Simplicity
import FiniteSimpleGroups.Sporadic.J1.Basic
import FiniteSimpleGroups.Sporadic.J1.Permutations
import FiniteSimpleGroups.Sporadic.J1.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.J1.FamilyHom
import FiniteSimpleGroups.Sporadic.J1.Cardinality
import FiniteSimpleGroups.Sporadic.J1.PointStabilizer
import FiniteSimpleGroups.Sporadic.J1.Simplicity
import FiniteSimpleGroups.Sporadic.J1.Statement
import FiniteSimpleGroups.Sporadic.J1.Certificates.Words
import FiniteSimpleGroups.Sporadic.J1.Certificates.Graph
import FiniteSimpleGroups.Sporadic.J1.Certificates.StabilizerChain
import FiniteSimpleGroups.Sporadic.J1.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.J1.Certificates.FinalStabilizer
import FiniteSimpleGroups.Sporadic.J1.Certificates.Families

/-!
# The Janko group J1

This is the top-level import for the `J1` formalization: the first Janko
group, represented by three explicit permutations of the 266 vertices of
the Livingstone graph and built on a fresh `PSL(2,11)` layer.

* `Sporadic.card_J1 : Nat.card J1 = 175560`
* `Sporadic.simple_J1 : IsSimpleGroup J1`
* `Sporadic.card_L211 : Nat.card L211.L211Subgroup = 660`
* `Sporadic.simple_L211 : IsSimpleGroup L211.L211Subgroup`
-/

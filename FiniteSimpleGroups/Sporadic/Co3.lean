/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Co3.Permutations
import FiniteSimpleGroups.Sporadic.Co3.DescData
import FiniteSimpleGroups.Sporadic.Co3.GraphPres
import FiniteSimpleGroups.Sporadic.Co3.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.Co3.Words
import FiniteSimpleGroups.Sporadic.Co3.TailCert
import FiniteSimpleGroups.Sporadic.Co3.Residual
import FiniteSimpleGroups.Sporadic.Co3.Restrict
import FiniteSimpleGroups.Sporadic.Co3.ChainOrbits
import FiniteSimpleGroups.Sporadic.Co3.Cardinality
import FiniteSimpleGroups.Sporadic.Co3.Simplicity
import FiniteSimpleGroups.Sporadic.Co3.Statement

/-!
# The third Conway group Co3

`Co3` is realized as the automorphism group of the two-graph of the
McLaughlin graph, acting 2-transitively on 276 points: the verified
McL layer supplies the graph, the stabilizer machinery, and five of
the six order-3 generators (via `extendDomain`); the sixth generator
moves the new point and carries a single descendant-graph certificate.

Public statements: `Sporadic.card_Co3` (order `495766656000`) and
`Sporadic.simple_Co3`.
-/

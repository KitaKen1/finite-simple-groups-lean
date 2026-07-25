/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.Simplicity

/-!
# Target statements

The statements are the milestone targets for the experiment.

* `card_HS` is proved by the stabilizer-chain and Higman-Sims-graph
  certificates (with the parity certificate cutting the graph's full
  automorphism group `HS:2` down to the even part).
* `simple_HS` is proved by the point-stabilizer route adapted to the
  rank-3 action: the stabilizer of the vertex `*` is the embedded `M22`
  (acting on the 22 points and the 77 hexads simultaneously), a
  nontrivial normal subgroup is transitive by the edge/non-edge orbital
  certificates and the diameter-two certificates, and the regular case of
  order `100` is excluded by counting elements of order five: the count
  is `22`, `77`, or `99` by the stabilizer-orbit structure, yet divisible
  by `φ(5) = 4` — a contradiction.
-/

namespace Sporadic

theorem card_HS : Nat.card HS = 44352000 := by
  exact HSCardinality.card_HS

theorem simple_HS : IsSimpleGroup HS := by
  exact HSSimplicity.simple_HS

end Sporadic

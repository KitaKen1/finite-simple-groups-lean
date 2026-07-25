/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.Simplicity

/-!
# Target statements

The statements are the milestone targets for the experiment.

* `card_J2` is proved by the stabilizer-chain and Hall-Janko-graph
  certificates (with the parity certificate cutting the graph's full
  automorphism group `J2:2` down to the even part at the four-element
  final stabilizer).
* `simple_J2` is proved by the point-stabilizer route adapted to the
  rank-3 action: the stabilizer of the vertex `*` is the embedded `U3(3)`
  (acting on the 36 images of the distinguished secant family and the 63
  secants simultaneously), a nontrivial normal subgroup is transitive by
  the edge/non-edge orbital certificates and the diameter-two
  certificates, and the regular case of order `100` is excluded by the
  unique Sylow 5-subgroup: the order-five count would be `36`, `63`, or
  `99` by the stabilizer-orbit structure, yet at most `24` elements of
  order five fit in the unique Sylow 5-subgroup — a contradiction.
* `card_U33` and `simple_U33` certify the point-stabilizer layer
  `PSU(3,3)` itself (the order closes through the embedding into the
  stabilizer; simplicity is the Iwasawa-style argument of the U33 layer).
-/

namespace Sporadic

theorem card_J2 : Nat.card J2 = 604800 := by
  exact J2Cardinality.card_J2

theorem simple_J2 : IsSimpleGroup J2 := by
  exact J2Simplicity.simple_J2

theorem card_U33 : Nat.card U33.U33Subgroup = 6048 := by
  exact J2PointStabilizer.card_U33

theorem simple_U33 : IsSimpleGroup U33.U33Subgroup := by
  exact U33.simple_U33

end Sporadic

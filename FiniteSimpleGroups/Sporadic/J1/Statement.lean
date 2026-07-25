/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.Simplicity

/-!
# Target statements

The statements are the milestone targets for the experiment.

* `card_J1` is proved by the stabilizer-chain and three-relation
  certificates; generator preservation and forced propagation close the
  six-element final stabilizer without a parity certificate.
* `simple_J1` is proved by the point-stabilizer route adapted to the
  rank-5 action: the stabilizer of the vertex `*` is the embedded
  `L2(11)` (acting on the 11 matchings, the 12 points, and the two hexad
  families simultaneously), a nontrivial normal subgroup is transitive by
  the suborbit closure certificates and the fourteen refutation
  certificates, and the regular case of order `266` is excluded by
  counting the `18` elements of order 19 in the unique Sylow
  19-subgroup against the suborbit sizes.
* `card_L211` and `simple_L211` certify the point-stabilizer layer
  `PSL(2,11)` itself (the order closes through the embedding into the
  stabilizer; simplicity is the Iwasawa-style argument of the L211
  layer).
-/

namespace Sporadic

theorem card_J1 : Nat.card J1 = 175560 := by
  exact J1Cardinality.card_J1

theorem simple_J1 : IsSimpleGroup J1 := by
  exact J1Simplicity.simple_J1

theorem card_L211 : Nat.card L211.L211Subgroup = 660 := by
  exact J1PointStabilizer.card_L211

theorem simple_L211 : IsSimpleGroup L211.L211Subgroup := by
  exact L211.simple_L211

end Sporadic

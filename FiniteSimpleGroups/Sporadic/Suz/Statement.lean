/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.SuzMain

/-!
# Target statements

The statements are the summit of the Suzuki tower
`J2 → G2(4) → Suz`.

* `card_Suz` is proved through the bitmask graph on 1782 points
  (infinity, the 416-point `G2(4)` orbit, and the 1365 long-root
  family): the stabilizer of a point restricts faithfully onto the
  verified 416-graph, the image is pinned to exactly `G2(4)` by the
  `AutG416 ≤ 2 |G2(4)|` bound and the vertex-parity kill (every
  member is even on the 1782 points, the outer witness is odd), and
  the level-0 words give transitivity.
* `simple_Suz` is the point-stabilizer route: the stabilizer is the
  simple `G2(4)`, and the regular case of order `1782` dies on a
  Sylow-11 count against the suborbit sizes `{416, 1365, 1781}`.
-/

namespace Sporadic

theorem card_Suz : Nat.card SuzDescent.SuzT = 448345497600 := by
  exact SuzCardinality.card_Suz

theorem simple_Suz : IsSimpleGroup SuzDescent.SuzT := by
  exact SuzSimplicity.simple_Suz

end Sporadic

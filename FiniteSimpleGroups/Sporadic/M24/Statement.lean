/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.M24.Simplicity

/-!
# Target statements

The statements are the milestone targets for the experiment.

* `card_M24` is proved by the stabilizer-chain and `S(5,8,24)` block
  certificates.
* `simple_M24` is proved by the point-stabilizer route: the stabilizer of
  the last point is the embedded `M23` (simple by `simple_M23`), and the
  classical normal-subgroup argument excludes a regular normal subgroup of
  order `24` via Cauchy's theorem (orders `2` and `3` cannot coincide).
-/

namespace Sporadic

theorem card_M24 : Nat.card M24 = 244823040 := by
  exact M24Cardinality.card_M24

theorem simple_M24 : IsSimpleGroup M24 := by
  exact M24Simplicity.simple_M24

end Sporadic

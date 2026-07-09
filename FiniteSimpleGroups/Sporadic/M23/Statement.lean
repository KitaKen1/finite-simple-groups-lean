/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.M23.Simplicity

/-!
# Target statements

The statements are the milestone targets for the experiment.

* `card_M23` is proved by the stabilizer-chain and `S(4,7,23)` block
  certificates.
* `simple_M23` is proved by the point-stabilizer route: the stabilizer of
  the last point is the embedded `M22` (simple by `simple_M22`), and the
  regular normal subgroup of prime order `23` is excluded by a conjugation
  certificate: conjugating a generator of the regular subgroup by the
  order-5 generator `m23a` must fix it (`j^5 ≡ 1 (mod 23)` forces `j = 1`),
  making `m23a` a centralizing stabilizer element — hence trivial,
  a contradiction.
-/

namespace Sporadic

theorem card_M23 : Nat.card M23 = 10200960 := by
  exact M23Cardinality.card_M23

theorem simple_M23 : IsSimpleGroup M23 := by
  exact M23Simplicity.simple_M23

end Sporadic

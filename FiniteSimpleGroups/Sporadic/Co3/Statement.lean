/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Co3.Simplicity

/-!
# Target statements

The statements are the milestone targets for the Conway-group
experiment.

* `card_Co3` is proved by the stabilizer chain along
  `inf, 274, 0, 1, 6, 4` with orbit sizes `276, 275, 112, 30, 54, 9`
  and a final stabilizer of order exactly 4.  Two-graph preservation is
  carried by a single descendant-graph certificate per generator (the
  XOR reconstruction lemma turns triple preservation into a row-scale
  check); the tail realizes all four completions of the McLaughlin
  graph, the outer ones through a kernel-checked 1027-letter word.
* `simple_Co3` is the point-stabilizer route on the 2-transitive
  276-point action: the stabilizer of `inf` contains the lifted (and
  already verified) simple `McL`; a nontrivial normal subgroup is
  transitive by pair-transitivity, its McL-part is trivial or
  everything, index two is killed by the six order-3 generators, the
  regular case of order `276` by Cauchy at the primes 2 and 3 against
  conjugation-forced equal orders, and the order-552 case by the parity
  of a commuting involution on the 275 points below `inf`.
-/

namespace Sporadic

theorem card_Co3 : Nat.card Co3Chain.Co3 = 495766656000 := by
  exact Co3Cardinality.card_co3

theorem simple_Co3 : IsSimpleGroup Co3Chain.Co3 := by
  exact Co3Simplicity.simple_co3

end Sporadic

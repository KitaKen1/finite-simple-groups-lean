/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.Simplicity

/-!
# Target statements

The statements are the milestone targets for the `G2(4)` layer of the
Suzuki tower.

* `card_G24` is proved through the descent to the Hall-Janko point
  stabilizer: the stabilizer of 415 restricts faithfully into the
  automorphism group of the induced 100-point graph, which the pin
  certificates and the 8-way completion tree bound by `2 |J2|`; the
  Lagrange dichotomy `{|J2|, 2 |J2|}` is decided by the family
  separation certificate — the outer lift acts as an odd permutation
  on the 1365 long-root subgroups while every member acts evenly (the
  four order-3 generators for free, `g24d` through a 66-letter word).
* `simple_G24` is the point-stabilizer route on the 416-point action:
  edge and non-edge witnesses make a nontrivial normal subgroup
  transitive, its stabilizer part is trivial or all of the simple
  `J2`, the regular case dies on a Sylow-13 count against the suborbit
  sizes `{100, 315, 415}`, and the full case wins by cardinality.
-/

namespace Sporadic

theorem card_G24 : Nat.card G24Descent.G24T = 251596800 := by
  exact G24Cardinality.card_G24

theorem simple_G24 : IsSimpleGroup G24Descent.G24T := by
  exact G24Simplicity.simple_G24

end Sporadic

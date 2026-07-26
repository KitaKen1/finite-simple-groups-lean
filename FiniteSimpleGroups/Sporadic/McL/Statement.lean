/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.Simplicity

/-!
# Target statements

The statements are the milestone targets for the McLaughlin experiment.

* `card_McL` is proved by the stabilizer-chain and McLaughlin-graph
  certificates.  The final stabilizer is pinned by forced propagation
  together with the edge-parity certificate: the base-fixing outer
  completions of `McL:2 \\ McL` are even on the 275 vertices but odd on
  the 15400 edges, while every element of `McL` is edge-even because
  the five generators have order 3.
* `simple_McL` is proved by the point-stabilizer route adapted to the
  rank-3 action: the stabilizer of `*` is the embedded `U4(3)` (acting
  on the 112 lines and the 162 hemisystems simultaneously), a
  nontrivial normal subgroup is transitive by the edge/non-edge orbital
  certificates and the diameter-two certificates, and the regular case
  of order `275` is excluded by the unique Sylow 11-subgroup: the
  order-eleven count would be `112`, `162`, or `274`, yet at most `10`
  elements of order eleven fit in the unique Sylow 11-subgroup.
* `card_U43` and `simple_U43` certify the point-stabilizer layer
  `PSU(4,3)` itself (the order closes through the embedding into the
  stabilizer; simplicity is the Iwasawa-style argument over the rank-3
  `GQ(3,9)` geometry — the first Iwasawa layer of this project that is
  not 2-transitive).
-/

namespace Sporadic

theorem card_McL : Nat.card McL = 898128000 := by
  exact McLCardinality.card_McL

theorem simple_McL : IsSimpleGroup McL := by
  exact McLSimplicity.simple_McL

theorem card_U43 : Nat.card U43.U43Subgroup = 3265920 := by
  exact McLPointStabilizer.card_U43

theorem simple_U43 : IsSimpleGroup U43.U43Subgroup := by
  exact U43.simple_U43

end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.Cardinality
import FiniteSimpleGroups.Sporadic.J1.FamilyHom

/-!
# The stabilizer of `*` is the embedded L2(11)

This file identifies the stabilizer of the vertex `*` in `J1` with the
range of the degree-266 representation `χ : L211 →* Perm266` and concludes
that the point stabilizer is a simple group of order `660`.

The identification closes two open counts at once:
`|L211| = 132·|Stab01|` with `5 ≤ |Stab01|` (the L211 layer), while the
embedding into the stabilizer (of order `175560 / 266 = 660` by the
verified orbit certificate) gives `132·|Stab01| ≤ 660`, forcing
`|Stab01| = 5`, `|L211| = 660`, and the identification by cardinality.
-/

namespace Sporadic
namespace J1PointStabilizer

open L211 J1Certificates J1Certificates.StabilizerChain J1FamilyHom

/-- The stabilizer of the vertex `*` in the 266-vertex action. -/
def StabLast : Subgroup J1 :=
  MulAction.stabilizer J1 (265 : Fin 266)

/-! ## The stabilizer has order 660 -/

theorem card_stabLast : Nat.card StabLast = 660 :=
  J1Cardinality.card_stabStar

/-! ## Closing the identification -/

/-- The embedded `L211`, viewed as a subgroup of `J1`. -/
def EmbeddedL211InJ1 : Subgroup J1 :=
  EmbeddedL211.subgroupOf J1Subgroup

noncomputable def embeddedInJ1Equiv : EmbeddedL211InJ1 ≃* EmbeddedL211 :=
  Subgroup.subgroupOfEquivOfLe embeddedL211_le_J1Subgroup

theorem embeddedInJ1_le_stabLast : EmbeddedL211InJ1 ≤ StabLast := by
  intro g hg
  have hfix : g.1 (265 : Fin 266) = 265 :=
    fixes_star_of_mem_embeddedL211 (Subgroup.mem_subgroupOf.mp hg)
  rw [StabLast, MulAction.mem_stabilizer_iff]
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem card_embeddedInJ1 :
    Nat.card EmbeddedL211InJ1 = Nat.card L211Subgroup := by
  rw [Nat.card_congr embeddedInJ1Equiv.toEquiv]
  exact card_embeddedL211

/-! ## Closing the cardinality of L2(11) -/

theorem card_L211_le : Nat.card L211Subgroup ≤ 660 := by
  calc Nat.card L211Subgroup
      = Nat.card EmbeddedL211InJ1 := (card_embeddedInJ1).symm
    _ ≤ Nat.card StabLast := Subgroup.card_le_of_le embeddedInJ1_le_stabLast
    _ = 660 := card_stabLast

/-- The two-point stabilizer of `L211` has exactly 5 elements. -/
theorem card_L211_stab01 : Nat.card L211.Stab01 = 5 := by
  have hle := card_L211_le
  rw [L211.card_L211_eq_132_mul_stab01] at hle
  have hge := L211.stab01_lower
  omega

/-- The concrete `PSL(2,11)` has order `660`. -/
theorem card_L211 : Nat.card L211Subgroup = 660 := by
  rw [L211.card_L211_eq_132_mul_stab01, card_L211_stab01]

/-- The embedded `L211` is exactly the stabilizer of `*`. -/
theorem embeddedInJ1_eq_stabLast : EmbeddedL211InJ1 = StabLast := by
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le
  · exact embeddedInJ1_le_stabLast
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe]
    rw [card_stabLast, card_embeddedInJ1, card_L211]
  · exact Set.toFinite _

/-- The stabilizer of `*` is isomorphic to `L211`. -/
noncomputable def stabLastEquivL211 : StabLast ≃* L211Subgroup :=
  ((MulEquiv.subgroupCongr embeddedInJ1_eq_stabLast).symm.trans
    embeddedInJ1Equiv).trans embeddedL211Equiv.symm

/-- The stabilizer of `*` is a simple group. -/
theorem isSimpleGroup_stabLast : IsSimpleGroup StabLast := by
  haveI := L211.simple_L211
  exact stabLastEquivL211.isSimpleGroup

end J1PointStabilizer
end Sporadic

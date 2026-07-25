/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.Cardinality
import FiniteSimpleGroups.Sporadic.J2.FamilyHom

/-!
# The stabilizer of `*` is the embedded U3(3)

This file identifies the stabilizer of the vertex `*` in `J2` with the
range of the degree-100 representation `χ : U33 →* Perm100` and concludes
that the point stabilizer is a simple group of order `6048`.

The identification closes two open counts at once:
`|U33| = 756·|Stab01|` with `8 ≤ |Stab01|` (the U33 layer), while the
embedding into the stabilizer (of order `604800 / 100 = 6048` by the
verified orbit certificate) gives `756·|Stab01| ≤ 6048`, forcing
`|Stab01| = 8`, `|U33| = 6048`, and the identification by cardinality.
-/

namespace Sporadic
namespace J2PointStabilizer

open U33 J2Certificates J2Certificates.StabilizerChain J2FamilyHom

/-- The stabilizer of the vertex `*` in the 100-vertex action. -/
def StabLast : Subgroup J2 :=
  MulAction.stabilizer J2 (99 : Fin 100)

/-! ## The stabilizer has order 6048 -/

theorem card_stabLast : Nat.card StabLast = 6048 :=
  J2Cardinality.card_stab99

/-! ## Closing the identification -/

/-- The embedded `U33`, viewed as a subgroup of `J2`. -/
def EmbeddedU33InJ2 : Subgroup J2 :=
  EmbeddedU33.subgroupOf J2Subgroup

noncomputable def embeddedInJ2Equiv : EmbeddedU33InJ2 ≃* EmbeddedU33 :=
  Subgroup.subgroupOfEquivOfLe embeddedU33_le_J2Subgroup

theorem embeddedInJ2_le_stabLast : EmbeddedU33InJ2 ≤ StabLast := by
  intro g hg
  have hfix : g.1 (99 : Fin 100) = 99 :=
    fixes_star_of_mem_embeddedU33 (Subgroup.mem_subgroupOf.mp hg)
  rw [StabLast, MulAction.mem_stabilizer_iff]
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem card_embeddedInJ2 :
    Nat.card EmbeddedU33InJ2 = Nat.card U33Subgroup := by
  rw [Nat.card_congr embeddedInJ2Equiv.toEquiv]
  exact card_embeddedU33

/-! ## Closing the cardinality of U3(3) -/

theorem card_U33_le : Nat.card U33Subgroup ≤ 6048 := by
  calc Nat.card U33Subgroup
      = Nat.card EmbeddedU33InJ2 := (card_embeddedInJ2).symm
    _ ≤ Nat.card StabLast := Subgroup.card_le_of_le embeddedInJ2_le_stabLast
    _ = 6048 := card_stabLast

/-- The two-point stabilizer of `U33` has exactly 8 elements. -/
theorem card_U33_stab01 : Nat.card U33.Stab01 = 8 := by
  have hle := card_U33_le
  rw [U33.card_U33_eq_756_mul_stab01] at hle
  have hge := U33.stab01_lower
  omega

/-- The concrete `PSU(3,3)` has order `6048`. -/
theorem card_U33 : Nat.card U33Subgroup = 6048 := by
  rw [U33.card_U33_eq_756_mul_stab01, card_U33_stab01]

/-- The embedded `U33` is exactly the stabilizer of `*`. -/
theorem embeddedInJ2_eq_stabLast : EmbeddedU33InJ2 = StabLast := by
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le
  · exact embeddedInJ2_le_stabLast
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe]
    rw [card_stabLast, card_embeddedInJ2, card_U33]
  · exact Set.toFinite _

/-- The stabilizer of `*` is isomorphic to `U33`. -/
noncomputable def stabLastEquivU33 : StabLast ≃* U33Subgroup :=
  ((MulEquiv.subgroupCongr embeddedInJ2_eq_stabLast).symm.trans
    embeddedInJ2Equiv).trans embeddedU33Equiv.symm

/-- The stabilizer of `*` is a simple group. -/
theorem isSimpleGroup_stabLast : IsSimpleGroup StabLast := by
  haveI := U33.simple_U33
  exact stabLastEquivU33.isSimpleGroup

end J2PointStabilizer
end Sporadic

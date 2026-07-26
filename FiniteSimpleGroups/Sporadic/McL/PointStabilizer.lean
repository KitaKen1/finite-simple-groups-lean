/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.Cardinality
import FiniteSimpleGroups.Sporadic.McL.FamilyHom

/-!
# The stabilizer of `*` is the embedded U4(3)

This file identifies the stabilizer of the vertex `*` in `McL` with the
range of the degree-275 representation `χ : U43 →* Perm275` and
concludes that the point stabilizer is a simple group of order
`3265920`.

The identification closes two open counts at once: the U43 layer proves
`3265920 ≤ |U43|` by its word certificates, while the embedding into
the stabilizer (of order `898128000 / 275 = 3265920` by the verified
orbit certificate) gives the matching upper bound, forcing
`|U43| = 3265920` and the identification by cardinality.
-/

namespace Sporadic
namespace McLPointStabilizer

open U43 McLCertificates McLFamilyHom

/-- The stabilizer of the vertex `*` in the 275-vertex action. -/
def StabLast : Subgroup McL :=
  MulAction.stabilizer McL (274 : Fin 275)

/-! ## The stabilizer has order 3265920 -/

theorem card_stabLast : Nat.card StabLast = 3265920 :=
  McLCardinality.card_stab_star

/-! ## Closing the identification -/

/-- The embedded `U43`, viewed as a subgroup of `McL`. -/
def EmbeddedU43InMcL : Subgroup McL :=
  EmbeddedU43.subgroupOf McLSubgroup

noncomputable def embeddedInMcLEquiv : EmbeddedU43InMcL ≃* EmbeddedU43 :=
  Subgroup.subgroupOfEquivOfLe embeddedU43_le_McLSubgroup

theorem embeddedInMcL_le_stabLast : EmbeddedU43InMcL ≤ StabLast := by
  intro g hg
  have hfix : g.1 (274 : Fin 275) = 274 :=
    fixes_star_of_mem_embeddedU43 (Subgroup.mem_subgroupOf.mp hg)
  rw [StabLast, MulAction.mem_stabilizer_iff]
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem card_embeddedInMcL :
    Nat.card EmbeddedU43InMcL = Nat.card U43Subgroup := by
  rw [Nat.card_congr embeddedInMcLEquiv.toEquiv]
  exact card_embeddedU43

/-! ## Closing the cardinality of U4(3) -/

theorem card_U43_le : Nat.card U43Subgroup ≤ 3265920 := by
  calc Nat.card U43Subgroup
      = Nat.card EmbeddedU43InMcL := (card_embeddedInMcL).symm
    _ ≤ Nat.card StabLast :=
        Subgroup.card_le_of_le embeddedInMcL_le_stabLast
    _ = 3265920 := card_stabLast

/-- The concrete `PSU(4,3)` has order `3265920`. -/
theorem card_U43 : Nat.card U43Subgroup = 3265920 :=
  le_antisymm card_U43_le U43.card_U43_lower

/-- The embedded `U43` is exactly the stabilizer of `*`. -/
theorem embeddedInMcL_eq_stabLast : EmbeddedU43InMcL = StabLast := by
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le
  · exact embeddedInMcL_le_stabLast
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe]
    rw [card_stabLast, card_embeddedInMcL, card_U43]
  · exact Set.toFinite _

/-- The stabilizer of `*` is isomorphic to `U43`. -/
noncomputable def stabLastEquivU43 : StabLast ≃* U43Subgroup :=
  ((MulEquiv.subgroupCongr embeddedInMcL_eq_stabLast).symm.trans
    embeddedInMcLEquiv).trans embeddedU43Equiv.symm

/-- The stabilizer of `*` is a simple group. -/
theorem isSimpleGroup_stabLast : IsSimpleGroup StabLast := by
  haveI := U43.simple_U43
  exact stabLastEquivU43.isSimpleGroup

end McLPointStabilizer
end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.Cardinality
import FiniteSimpleGroups.Sporadic.HS.BlockPermHom

/-!
# The stabilizer of `*` is the embedded M22

This file identifies the stabilizer of the vertex `*` in `HS` with the
range of the degree-100 representation `χ : M22 →* Perm100` and concludes
that the point stabilizer is a simple group of order `443520`.

The identification closes by cardinality: the embedded copy has order
`|M22| = 443520` (by injectivity of `χ`), it fixes `*` and lies in `HS`
(its generators are `hsa`, `hsb`), and the stabilizer has order
`44352000 / 100 = 443520` by the verified orbit certificate.
-/

namespace Sporadic
namespace HSPointStabilizer

open HSCertificates HSCertificates.StabilizerChain HSBlockPermHom

/-- The stabilizer of the vertex `*` in the 100-vertex action. -/
def StabLast : Subgroup HS :=
  MulAction.stabilizer HS (99 : Fin 100)

/-! ## The stabilizer has order 443520 -/

theorem orbit_star_witness (x : Fin 100) :
    ∃ g : HS, g.1 (99 : Fin 100) = x :=
  ⟨Word.toHS (levelOneWord x), by simpa using levelOneWord_maps_star_all x⟩

theorem orbit_star_eq_univ : MulAction.orbit HS (99 : Fin 100) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := orbit_star_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_star_ncard : (MulAction.orbit HS (99 : Fin 100)).ncard = 100 := by
  rw [orbit_star_eq_univ, Set.ncard_univ]
  simp

theorem card_HS_eq_100_mul_stabLast :
    Nat.card HS = 100 * Nat.card StabLast := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group HS (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, orbit_star_ncard]
  rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer HS (99 : Fin 100))]
  rfl

theorem card_stabLast : Nat.card StabLast = 443520 := by
  have h := card_HS_eq_100_mul_stabLast
  rw [HSCardinality.card_HS] at h
  omega

/-! ## Closing the identification -/

/-- The embedded `M22`, viewed as a subgroup of `HS`. -/
def EmbeddedM22InHS : Subgroup HS :=
  EmbeddedM22.subgroupOf HSSubgroup

noncomputable def embeddedInHSEquiv : EmbeddedM22InHS ≃* EmbeddedM22 :=
  Subgroup.subgroupOfEquivOfLe embeddedM22_le_HSSubgroup

theorem embeddedInHS_le_stabLast : EmbeddedM22InHS ≤ StabLast := by
  intro g hg
  have hfix : g.1 (99 : Fin 100) = 99 :=
    fixes_star_of_mem_embeddedM22 (Subgroup.mem_subgroupOf.mp hg)
  rw [StabLast, MulAction.mem_stabilizer_iff]
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem card_embeddedInHS : Nat.card EmbeddedM22InHS = 443520 := by
  rw [Nat.card_congr embeddedInHSEquiv.toEquiv]
  exact card_embeddedM22

/-- The embedded `M22` is exactly the stabilizer of `*`. -/
theorem embeddedInHS_eq_stabLast : EmbeddedM22InHS = StabLast := by
  apply SetLike.coe_injective
  apply Set.eq_of_subset_of_ncard_le
  · exact embeddedInHS_le_stabLast
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe]
    rw [card_stabLast, card_embeddedInHS]
  · exact Set.toFinite _

/-- The stabilizer of `*` is isomorphic to `M22`. -/
noncomputable def stabLastEquivM22 : StabLast ≃* M22 :=
  (((MulEquiv.subgroupCongr embeddedInHS_eq_stabLast).symm.trans
    embeddedInHSEquiv).trans embeddedM22Equiv.symm)

/-- The stabilizer of `*` is a simple group. -/
theorem isSimpleGroup_stabLast : IsSimpleGroup StabLast := by
  haveI := simple_M22
  exact stabLastEquivM22.isSimpleGroup

end HSPointStabilizer
end Sporadic

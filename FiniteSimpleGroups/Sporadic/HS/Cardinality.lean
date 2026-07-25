/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.HS.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.HS.Certificates.FinalStabilizer

/-!
# Cardinality proof workspace

The route is a verified stabilizer-chain certificate proving
`Nat.card Sporadic.HS = 44352000` along the base `*(99), 0, 1, 2, 5, 3`
with orbit sizes `100, 22, 21, 20, 16, 3` and a trivial final stabilizer
(the parity certificate cuts the graph's full automorphism group `HS:2`
down to the even part).
-/

namespace Sporadic

namespace HSCardinality

open HSCertificates HSCertificates.ChainOrbits HSCertificates.Graph
open HSCertificates.FinalStabilizer

/-- Stabilizer of the first base point `*` in the 100-vertex action. -/
abbrev Stab99 : Type :=
  MulAction.stabilizer HS (99 : Fin 100)

/-- Stabilizer of the first two base points `*,0`. -/
abbrev Stab990 : Type :=
  MulAction.stabilizer Stab99 (0 : Fin 100)

/-- Stabilizer of the first three base points `*,0,1`. -/
abbrev Stab9901 : Type :=
  MulAction.stabilizer Stab990 (1 : Fin 100)

/-- Stabilizer of the first four base points `*,0,1,2`. -/
abbrev Stab99012 : Type :=
  MulAction.stabilizer Stab9901 (2 : Fin 100)

/-- Stabilizer of the first five base points `*,0,1,2,5`. -/
abbrev Stab990125 : Type :=
  MulAction.stabilizer Stab99012 (5 : Fin 100)

/-- Stabilizer of all six base points `*,0,1,2,5,3`. -/
abbrev StabBase : Type :=
  MulAction.stabilizer Stab990125 (3 : Fin 100)

/-- The order expected from the verified orbit chain. -/
theorem target_order_arithmetic : 100 * 22 * 21 * 20 * 16 * 3 = 44352000 := by
  norm_num

/-- The first orbit-stabilizer step: `|HS| = 100 * |Stab99|`. -/
theorem card_HS_eq_first_orbit_mul_stabilizer :
    Nat.card HS = 100 * Nat.card Stab99 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group HS (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.orbit_star_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab99)]

/-- The second orbit-stabilizer step: `|Stab99| = 22 * |Stab990|`. -/
theorem card_stab99_eq_second_orbit_mul_stabilizer :
    Nat.card Stab99 = 22 * Nat.card Stab990 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab99 (0 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab99_orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab990)]

/-- The third orbit-stabilizer step: `|Stab990| = 21 * |Stab9901|`. -/
theorem card_stab990_eq_third_orbit_mul_stabilizer :
    Nat.card Stab990 = 21 * Nat.card Stab9901 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab990 (1 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab990_orbit_one_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab9901)]

/-- The fourth orbit-stabilizer step: `|Stab9901| = 20 * |Stab99012|`. -/
theorem card_stab9901_eq_fourth_orbit_mul_stabilizer :
    Nat.card Stab9901 = 20 * Nat.card Stab99012 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab9901 (2 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab9901_orbit_two_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab99012)]

/-- The fifth orbit-stabilizer step: `|Stab99012| = 16 * |Stab990125|`. -/
theorem card_stab99012_eq_fifth_orbit_mul_stabilizer :
    Nat.card Stab99012 = 16 * Nat.card Stab990125 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab99012 (5 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab99012_orbit_five_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab990125)]

/-- The sixth orbit-stabilizer step: `|Stab990125| = 3 * |StabBase|`. -/
theorem card_stab990125_eq_sixth_orbit_mul_stabilizer :
    Nat.card Stab990125 = 3 * Nat.card StabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab990125 (3 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab990125_orbit_three_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabBase)]

/--
The verified stabilizer-chain data reduces the cardinality theorem to the
final stabilizer certificate.
-/
theorem card_HS_eq_target_mul_final_stabilizer :
    Nat.card HS = 44352000 * Nat.card StabBase := by
  rw [card_HS_eq_first_orbit_mul_stabilizer,
    card_stab99_eq_second_orbit_mul_stabilizer,
    card_stab990_eq_third_orbit_mul_stabilizer,
    card_stab9901_eq_fourth_orbit_mul_stabilizer,
    card_stab99012_eq_fifth_orbit_mul_stabilizer,
    card_stab990125_eq_sixth_orbit_mul_stabilizer]
  ring

/-- Elements of the final stabilizer fix the base point `*`. -/
theorem stabBase_fixes_star (g : StabBase) : g.1.1.1.1.1.1.1 99 = 99 := by
  have hmem : g.1.1.1.1.1.1 ∈ MulAction.stabilizer HS (99 : Fin 100) :=
    g.1.1.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (99 : Fin 100) = 99
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `0`. -/
theorem stabBase_fixes_zero (g : StabBase) : g.1.1.1.1.1.1.1 0 = 0 := by
  have hmem : g.1.1.1.1.1 ∈ MulAction.stabilizer Stab99 (0 : Fin 100) :=
    g.1.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (0 : Fin 100) = 0
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `1`. -/
theorem stabBase_fixes_one (g : StabBase) : g.1.1.1.1.1.1.1 1 = 1 := by
  have hmem : g.1.1.1.1 ∈ MulAction.stabilizer Stab990 (1 : Fin 100) :=
    g.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (1 : Fin 100) = 1
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `2`. -/
theorem stabBase_fixes_two (g : StabBase) : g.1.1.1.1.1.1.1 2 = 2 := by
  have hmem : g.1.1.1 ∈ MulAction.stabilizer Stab9901 (2 : Fin 100) :=
    g.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (2 : Fin 100) = 2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `5`. -/
theorem stabBase_fixes_five (g : StabBase) : g.1.1.1.1.1.1.1 5 = 5 := by
  have hmem : g.1.1 ∈ MulAction.stabilizer Stab99012 (5 : Fin 100) := g.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (5 : Fin 100) = 5
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `3`. -/
theorem stabBase_fixes_three (g : StabBase) : g.1.1.1.1.1.1.1 3 = 3 := by
  have hmem : g.1 ∈ MulAction.stabilizer Stab990125 (3 : Fin 100) := g.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1 (3 : Fin 100) = 3
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/--
The final six-point stabilizer is trivial, using the checked neighbour-map
certificates, forced propagation, and the parity certificate.
-/
theorem final_stabilizer_eq_one (g : StabBase) : g = 1 := by
  have hperm : g.1.1.1.1.1.1.1 = (1 : Perm100) := by
    exact fixed_base_preserves_nbrs_eq_one g.1.1.1.1.1.1.1
      (HS_preserves_nbrs g.1.1.1.1.1.1)
      (HS_toPerm_sign g.1.1.1.1.1.1)
      (stabBase_fixes_star g)
      (stabBase_fixes_zero g)
      (stabBase_fixes_one g)
      (stabBase_fixes_two g)
      (stabBase_fixes_five g)
      (stabBase_fixes_three g)
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hperm

/-- The final stabilizer has order one. -/
theorem final_stabilizer_card_one : Nat.card StabBase = 1 := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_one_iff.mpr ⟨1, fun g => final_stabilizer_eq_one g⟩

/-- The verified stabilizer-chain certificate proves `|HS| = 44352000`. -/
theorem card_HS : Nat.card HS = 44352000 := by
  calc
    Nat.card HS = 44352000 * Nat.card StabBase :=
      card_HS_eq_target_mul_final_stabilizer
    _ = 44352000 * 1 := by rw [final_stabilizer_card_one]
    _ = 44352000 := by norm_num

end HSCardinality

end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.M24.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.M24.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.M24.Certificates.FinalStabilizer

/-!
# Cardinality proof workspace

The route is a verified stabilizer-chain certificate proving
`Nat.card Sporadic.M24 = 244823040` along the base `23, 22, 0, 1, 2, 5, 3`
with orbit sizes `24, 23, 22, 21, 20, 16, 3` and a trivial final
stabilizer.
-/

namespace Sporadic

namespace M24Cardinality

open M24Certificates M24Certificates.ChainOrbits M24Certificates.SteinerSystem
open M24Certificates.FinalStabilizer

/-- Stabilizer of the first base point in the 24-point action. -/
abbrev Stab23 : Type :=
  MulAction.stabilizer M24 (23 : Fin 24)

/-- Stabilizer of the first two base points `23,22`. -/
abbrev Stab2322 : Type :=
  MulAction.stabilizer Stab23 (22 : Fin 24)

/-- Stabilizer of the first three base points `23,22,0`. -/
abbrev Stab23220 : Type :=
  MulAction.stabilizer Stab2322 (0 : Fin 24)

/-- Stabilizer of the first four base points `23,22,0,1`. -/
abbrev Stab232201 : Type :=
  MulAction.stabilizer Stab23220 (1 : Fin 24)

/-- Stabilizer of the first five base points `23,22,0,1,2`. -/
abbrev Stab2322012 : Type :=
  MulAction.stabilizer Stab232201 (2 : Fin 24)

/-- Stabilizer of the first six base points `23,22,0,1,2,5`. -/
abbrev Stab23220125 : Type :=
  MulAction.stabilizer Stab2322012 (5 : Fin 24)

/-- Stabilizer of all seven base points `23,22,0,1,2,5,3`. -/
abbrev StabBase : Type :=
  MulAction.stabilizer Stab23220125 (3 : Fin 24)

/-- The order expected from the verified orbit chain. -/
theorem target_order_arithmetic : 24 * 23 * 22 * 21 * 20 * 16 * 3 = 244823040 := by
  norm_num

/-- The first orbit-stabilizer step: `|M24| = 24 * |Stab23|`. -/
theorem card_M24_eq_first_orbit_mul_stabilizer :
    Nat.card M24 = 24 * Nat.card Stab23 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group M24 (23 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.orbit_last_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab23)]

/-- The second orbit-stabilizer step: `|Stab23| = 23 * |Stab2322|`. -/
theorem card_stab23_eq_second_orbit_mul_stabilizer :
    Nat.card Stab23 = 23 * Nat.card Stab2322 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab23 (22 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab23_orbit_22_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab2322)]

/-- The third orbit-stabilizer step: `|Stab2322| = 22 * |Stab23220|`. -/
theorem card_stab2322_eq_third_orbit_mul_stabilizer :
    Nat.card Stab2322 = 22 * Nat.card Stab23220 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab2322 (0 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab2322_orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab23220)]

/-- The fourth orbit-stabilizer step: `|Stab23220| = 21 * |Stab232201|`. -/
theorem card_stab23220_eq_fourth_orbit_mul_stabilizer :
    Nat.card Stab23220 = 21 * Nat.card Stab232201 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab23220 (1 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab23220_orbit_one_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab232201)]

/-- The fifth orbit-stabilizer step: `|Stab232201| = 20 * |Stab2322012|`. -/
theorem card_stab232201_eq_fifth_orbit_mul_stabilizer :
    Nat.card Stab232201 = 20 * Nat.card Stab2322012 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab232201 (2 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab232201_orbit_two_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab2322012)]

/-- The sixth orbit-stabilizer step: `|Stab2322012| = 16 * |Stab23220125|`. -/
theorem card_stab2322012_eq_sixth_orbit_mul_stabilizer :
    Nat.card Stab2322012 = 16 * Nat.card Stab23220125 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab2322012 (5 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab2322012_orbit_five_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab23220125)]

/-- The seventh orbit-stabilizer step: `|Stab23220125| = 3 * |StabBase|`. -/
theorem card_stab23220125_eq_seventh_orbit_mul_stabilizer :
    Nat.card Stab23220125 = 3 * Nat.card StabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab23220125 (3 : Fin 24)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab23220125_orbit_three_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabBase)]

/--
The verified stabilizer-chain data reduces the cardinality theorem to the
final stabilizer certificate.
-/
theorem card_M24_eq_target_mul_final_stabilizer :
    Nat.card M24 = 244823040 * Nat.card StabBase := by
  rw [card_M24_eq_first_orbit_mul_stabilizer,
    card_stab23_eq_second_orbit_mul_stabilizer,
    card_stab2322_eq_third_orbit_mul_stabilizer,
    card_stab23220_eq_fourth_orbit_mul_stabilizer,
    card_stab232201_eq_fifth_orbit_mul_stabilizer,
    card_stab2322012_eq_sixth_orbit_mul_stabilizer,
    card_stab23220125_eq_seventh_orbit_mul_stabilizer]
  ring

/-- Elements of the final stabilizer fix the base point `23`. -/
theorem stabBase_fixes_23 (g : StabBase) : g.1.1.1.1.1.1.1.1 23 = 23 := by
  have hmem : g.1.1.1.1.1.1.1 ∈ MulAction.stabilizer M24 (23 : Fin 24) :=
    g.1.1.1.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (23 : Fin 24) = 23
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `22`. -/
theorem stabBase_fixes_22 (g : StabBase) : g.1.1.1.1.1.1.1.1 22 = 22 := by
  have hmem : g.1.1.1.1.1.1 ∈ MulAction.stabilizer Stab23 (22 : Fin 24) :=
    g.1.1.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (22 : Fin 24) = 22
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `0`. -/
theorem stabBase_fixes_zero (g : StabBase) : g.1.1.1.1.1.1.1.1 0 = 0 := by
  have hmem : g.1.1.1.1.1 ∈ MulAction.stabilizer Stab2322 (0 : Fin 24) :=
    g.1.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (0 : Fin 24) = 0
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `1`. -/
theorem stabBase_fixes_one (g : StabBase) : g.1.1.1.1.1.1.1.1 1 = 1 := by
  have hmem : g.1.1.1.1 ∈ MulAction.stabilizer Stab23220 (1 : Fin 24) :=
    g.1.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (1 : Fin 24) = 1
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `2`. -/
theorem stabBase_fixes_two (g : StabBase) : g.1.1.1.1.1.1.1.1 2 = 2 := by
  have hmem : g.1.1.1 ∈ MulAction.stabilizer Stab232201 (2 : Fin 24) :=
    g.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (2 : Fin 24) = 2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `5`. -/
theorem stabBase_fixes_five (g : StabBase) : g.1.1.1.1.1.1.1.1 5 = 5 := by
  have hmem : g.1.1 ∈ MulAction.stabilizer Stab2322012 (5 : Fin 24) := g.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (5 : Fin 24) = 5
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `3`. -/
theorem stabBase_fixes_three (g : StabBase) : g.1.1.1.1.1.1.1.1 3 = 3 := by
  have hmem : g.1 ∈ MulAction.stabilizer Stab23220125 (3 : Fin 24) := g.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1.1.1.1.1 (3 : Fin 24) = 3
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/--
The final seven-point stabilizer is trivial, using the checked block
certificates and forced propagation.
-/
theorem final_stabilizer_eq_one (g : StabBase) : g = 1 := by
  have hperm : g.1.1.1.1.1.1.1.1 = (1 : Perm24) := by
    exact fixed_base_preserves_octads_eq_one g.1.1.1.1.1.1.1.1
      (M24_preserves_octads g.1.1.1.1.1.1.1).1
      (stabBase_fixes_23 g)
      (stabBase_fixes_22 g)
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
  apply Subtype.ext
  exact Subtype.ext hperm

/-- The final stabilizer has order one. -/
theorem final_stabilizer_card_one : Nat.card StabBase = 1 := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_one_iff.mpr ⟨1, fun g => final_stabilizer_eq_one g⟩

/-- The verified stabilizer-chain certificate proves `|M24| = 244823040`. -/
theorem card_M24 : Nat.card M24 = 244823040 := by
  calc
    Nat.card M24 = 244823040 * Nat.card StabBase :=
      card_M24_eq_target_mul_final_stabilizer
    _ = 244823040 * 1 := by rw [final_stabilizer_card_one]
    _ = 244823040 := by norm_num

end M24Cardinality

end Sporadic

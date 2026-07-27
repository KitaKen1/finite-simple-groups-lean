/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.OmegaData

/-!
# The automorphism group of the Hall-Janko graph is at most `2 |J2|`

The full automorphism group `AutHJ` of the induced 100-point graph is
bounded through the stabilizer chain of the base `(99, 0, 38)`:

* the orbit of `99` has at most 100 points;
* inside the stabilizer of `99`, the orbit of `0` lies in the 36
  neighbours of `99`;
* inside the stabilizer of `(99, 0)`, the orbit of `38` lies in the 42
  common non-neighbours;
* the base-fixing subgroup injects into the eight tail completions.

Hence `Nat.card AutHJ ≤ 100 * 36 * 42 * 8 = 1209600 = 2 * 604800`.
-/

namespace Sporadic
namespace G24HJ

open Equiv

/-- The automorphism group of the induced Hall-Janko graph. -/
def AutHJ : Subgroup (Equiv.Perm (Fin 100)) where
  carrier := {ρ | PreservesHJ ρ}
  one_mem' := preservesHJ_one
  mul_mem' := fun ha hb => preservesHJ_mul ha hb
  inv_mem' := fun ha => preservesHJ_inv ha

theorem mem_AutHJ {ρ : Equiv.Perm (Fin 100)} :
    ρ ∈ AutHJ ↔ PreservesHJ ρ :=
  Iff.rfl

/-- `AutHJ` as a type. -/
abbrev AutHJT : Type := AutHJ

noncomputable instance : Fintype AutHJT := by
  classical
  infer_instance

/-- Stabilizer of `99`. -/
abbrev HJStab1 : Type := MulAction.stabilizer AutHJT (99 : Fin 100)

/-- Stabilizer of the prefix `(99, 0)`. -/
abbrev HJStab2 : Type := MulAction.stabilizer HJStab1 (0 : Fin 100)

/-- Stabilizer of the base `(99, 0, 38)`. -/
abbrev HJStab3 : Type := MulAction.stabilizer HJStab2 (38 : Fin 100)

theorem s1_pres (g : HJStab1) : PreservesHJ g.1.1 :=
  g.1.2

theorem s1_fixes_99 (g : HJStab1) : g.1.1 99 = 99 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem s2_pres (g : HJStab2) : PreservesHJ g.1.1.1 :=
  g.1.1.2

theorem s2_fixes_99 (g : HJStab2) : g.1.1.1 99 = 99 :=
  s1_fixes_99 g.1

theorem s2_fixes_0 (g : HJStab2) : g.1.1.1 0 = 0 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

theorem s3_pres (g : HJStab3) : PreservesHJ g.1.1.1.1 :=
  g.1.1.1.2

theorem s3_fixes_99 (g : HJStab3) : g.1.1.1.1 99 = 99 :=
  s2_fixes_99 g.1

theorem s3_fixes_0 (g : HJStab3) : g.1.1.1.1 0 = 0 :=
  s2_fixes_0 g.1

theorem s3_fixes_38 (g : HJStab3) : g.1.1.1.1 38 = 38 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-! ## The orbit-stabilizer chain -/

theorem card_AutHJ_eq :
    Nat.card AutHJT =
      (MulAction.orbit AutHJT (99 : Fin 100)).ncard * Nat.card HJStab1 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group AutHJT
      (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := HJStab1)]

theorem card_stab1_eq :
    Nat.card HJStab1 =
      (MulAction.orbit HJStab1 (0 : Fin 100)).ncard * Nat.card HJStab2 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group HJStab1
      (0 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := HJStab2)]

theorem card_stab2_eq :
    Nat.card HJStab2 =
      (MulAction.orbit HJStab2 (38 : Fin 100)).ncard * Nat.card HJStab3 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group HJStab2
      (38 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := HJStab3)]

/-! ## Orbit bounds from the pin certificates -/

theorem orbit1_ncard_le :
    (MulAction.orbit AutHJT (99 : Fin 100)).ncard ≤ 100 := by
  have h := Set.ncard_le_ncard
    (Set.subset_univ (MulAction.orbit AutHJT (99 : Fin 100)))
    Set.finite_univ
  simpa [Set.ncard_univ] using h

theorem orbit2_subset :
    MulAction.orbit HJStab1 (0 : Fin 100) ⊆ ↑(hjNbrs 99) := by
  rintro x ⟨g, rfl⟩
  show g.1.1 0 ∈ (↑(hjNbrs 99) : Set (Fin 100))
  exact Finset.mem_coe.mpr
    (hj_mem_map g.1.1 (s1_pres g) (s1_fixes_99 g) (by decide))

theorem orbit2_ncard_le :
    (MulAction.orbit HJStab1 (0 : Fin 100)).ncard ≤ 36 := by
  have h := Set.ncard_le_ncard orbit2_subset (hjNbrs 99).finite_toSet
  rw [Set.ncard_coe_finset, hjNbrs_card] at h
  exact h

/-- The pin set for the third base point, as a finset. -/
def pin3Finset : Finset (Fin 100) := pin3List.toFinset

theorem pin3Finset_card : pin3Finset.card = 42 := by
  rw [pin3Finset, List.toFinset_card_of_nodup pin3_nodup]
  exact pin3_length

theorem orbit3_subset :
    MulAction.orbit HJStab2 (38 : Fin 100) ⊆ ↑pin3Finset := by
  rintro x ⟨g, rfl⟩
  show g.1.1.1 38 ∈ (↑pin3Finset : Set (Fin 100))
  have hmem := pin3_cert (g.1.1.1 38)
    (hj_not_mem_map g.1.1.1 (s2_pres g) (s2_fixes_99 g) (by decide))
    (hj_not_mem_map g.1.1.1 (s2_pres g) (s2_fixes_0 g) (by decide))
    (hj_ne_of_value g.1.1.1 (s2_fixes_99 g) (by decide))
    (hj_ne_of_value g.1.1.1 (s2_fixes_0 g) (by decide))
  simpa [pin3Finset, List.mem_toFinset, Finset.mem_coe] using hmem

theorem orbit3_ncard_le :
    (MulAction.orbit HJStab2 (38 : Fin 100)).ncard ≤ 42 := by
  have h := Set.ncard_le_ncard orbit3_subset pin3Finset.finite_toSet
  rw [Set.ncard_coe_finset, pin3Finset_card] at h
  exact h

/-! ## The base-fixing subgroup -/

theorem stab3_toPerm_mem (g : HJStab3) : g.1.1.1.1 ∈ tail8List :=
  tail_eight g.1.1.1.1 (s3_pres g) (s3_fixes_99 g) (s3_fixes_0 g)
    (s3_fixes_38 g)

theorem stab3_toPerm_injective :
    Function.Injective (fun g : HJStab3 => g.1.1.1.1) := by
  intro g h hgh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hgh

theorem card_stab3_le : Nat.card HJStab3 ≤ 8 := by
  classical
  haveI : Fintype HJStab3 := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have himg : Finset.univ.image (fun g : HJStab3 => g.1.1.1.1) ⊆
      tail8List.toFinset := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (stab3_toPerm_mem g)
  calc Fintype.card HJStab3
      = Finset.univ.card := Finset.card_univ.symm
    _ = (Finset.univ.image (fun g : HJStab3 => g.1.1.1.1)).card :=
        (Finset.card_image_of_injective _ stab3_toPerm_injective).symm
    _ ≤ tail8List.toFinset.card := Finset.card_le_card himg
    _ ≤ tail8List.length := tail8List.toFinset_card_le
    _ ≤ 8 := le_of_eq tail8_length

/-! ## The bound -/

theorem card_AutHJ_le : Nat.card AutHJT ≤ 1209600 := by
  have h0 := card_AutHJ_eq
  have h1 := card_stab1_eq
  have h2 := card_stab2_eq
  calc Nat.card AutHJT
      = (MulAction.orbit AutHJT (99 : Fin 100)).ncard *
        ((MulAction.orbit HJStab1 (0 : Fin 100)).ncard *
          ((MulAction.orbit HJStab2 (38 : Fin 100)).ncard *
            Nat.card HJStab3)) := by rw [h0, h1, h2]
    _ ≤ 100 * (36 * (42 * 8)) := by
        exact Nat.mul_le_mul orbit1_ncard_le
          (Nat.mul_le_mul orbit2_ncard_le
            (Nat.mul_le_mul orbit3_ncard_le card_stab3_le))
    _ = 1209600 := by norm_num

end G24HJ
end Sporadic

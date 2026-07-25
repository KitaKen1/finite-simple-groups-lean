/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.U33.Transitivity

/-!
# Cardinality bookkeeping for U33

Orbit-stabilizer along the base `0, 1` gives
`|U33| = 28 * 27 * |Stab01| = 756 * |Stab01|`,
and the 8-word certificate gives `8 ≤ |Stab01|`.

The matching upper bound (`|U33| ≤ 6048`, hence `|Stab01| = 8` and
`|U33| = 6048`) comes from embedding `U33` into the point stabilizer of
`J2` and lives in `SporadicJ2/PointStabilizer.lean`.
-/

namespace Sporadic
namespace U33

/-- Stabilizer of the first base point in the 28-point action. -/
abbrev Stab0 : Type :=
  MulAction.stabilizer U33Subgroup (0 : Fin 28)

/-- Stabilizer of the first two base points. -/
abbrev Stab01 : Type :=
  MulAction.stabilizer Stab0 (1 : Fin 28)

/-! ## Level 1: the orbit of `0` is everything -/

theorem first_orbit_witness (x : Fin 28) :
    ∃ g : U33Subgroup, g.1 (0 : Fin 28) = x :=
  ⟨Word.toU33 (orbitZeroWord x), by simpa using orbitZeroWord_maps_zero_all x⟩

theorem orbit_zero_eq_univ :
    MulAction.orbit U33Subgroup (0 : Fin 28) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_zero_ncard :
    (MulAction.orbit U33Subgroup (0 : Fin 28)).ncard = 28 := by
  rw [orbit_zero_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `0` moves `1` to every nonzero point -/

def zeroStabElement (x : Fin 28) (hx : x ≠ 0) : Stab0 :=
  ⟨Word.toU33 (zeroStabWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (zeroStabWord x)) (0 : Fin 28) = 0
    exact zeroStabWord_fixes_zero_all x hx⟩

theorem second_orbit_witness (x : Fin 28) (hx : x ≠ 0) :
    ∃ g : Stab0, g.1.1 (1 : Fin 28) = x :=
  ⟨zeroStabElement x hx, by
    change (Word.eval (zeroStabWord x)) (1 : Fin 28) = x
    exact zeroStabWord_maps_one_all x hx⟩

theorem stab0_orbit_one_eq_nonzero :
    MulAction.orbit Stab0 (1 : Fin 28) = {x : Fin 28 | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨g, hg⟩ hx0
    have hfix : g.1.1 (0 : Fin 28) = 0 := by
      have hg0 := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg0
    have hmap : g.1.1 (1 : Fin 28) = 0 := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def, hx0] using hg
    have h10 : (1 : Fin 28) = 0 := g.1.1.injective (by rw [hmap, hfix])
    exact (by decide : (1 : Fin 28) ≠ 0) h10
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_witness x hx
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab0_orbit_one_ncard :
    (MulAction.orbit Stab0 (1 : Fin 28)).ncard = 27 := by
  rw [stab0_orbit_one_eq_nonzero]
  have hset : ({x : Fin 28 | x ≠ 0} : Set (Fin 28)) = ({0} : Set (Fin 28))ᶜ := by
    ext x
    simp
  rw [hset, Set.ncard_compl, Set.ncard_singleton]
  simp

/-! ## The 756-fold formula -/

theorem card_U33_eq_first_orbit_mul_stabilizer :
    Nat.card U33Subgroup = 28 * Nat.card Stab0 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group U33Subgroup (0 : Fin 28)]
  rw [Set.fintypeCard_eq_ncard, orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab0)]

theorem card_stab0_eq_second_orbit_mul_stabilizer :
    Nat.card Stab0 = 27 * Nat.card Stab01 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab0 (1 : Fin 28)]
  rw [Set.fintypeCard_eq_ncard, stab0_orbit_one_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab01)]

theorem card_U33_eq_756_mul_stab01 :
    Nat.card U33Subgroup = 756 * Nat.card Stab01 := by
  rw [card_U33_eq_first_orbit_mul_stabilizer,
    card_stab0_eq_second_orbit_mul_stabilizer]
  ring

/-! ## Lower bound for the two-point stabilizer -/

/-- The list of 8 two-point stabilizer elements built from the words. -/
noncomputable def stab01List : List Stab01 :=
  stab01WordList.pmap
    (fun w hw =>
      (⟨⟨Word.toU33 w, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (0 : Fin 28) = 0
          exact stab01WordList_fixes_zero w hw⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (1 : Fin 28) = 1
        exact stab01WordList_fixes_one w hw⟩ : Stab01))
    (fun _ h => h)

theorem stab01List_map_eval :
    stab01List.map (fun g : Stab01 => g.1.1.1) = stab01WordList.map Word.eval := by
  rw [stab01List, List.map_pmap]
  exact List.pmap_eq_map _

theorem stab01List_nodup : stab01List.Nodup := by
  have h := stab01WordList_evals_nodup
  rw [← stab01List_map_eval] at h
  exact h.of_map _

theorem stab01List_length : stab01List.length = 8 := by
  rw [stab01List, List.length_pmap]
  exact stab01WordList_length

/-- The two-point stabilizer has at least 8 elements. -/
theorem stab01_lower : 8 ≤ Nat.card Stab01 := by
  classical
  haveI : Fintype Stab01 := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 8 = stab01List.length := stab01List_length.symm
    _ ≤ Fintype.card Stab01 := stab01List_nodup.length_le_card

end U33
end Sporadic

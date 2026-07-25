/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.L211.Transitivity

/-!
# Cardinality bookkeeping for L211

Orbit-stabilizer along the base `0, 1` gives
`|L211| = 12 * 11 * |Stab01| = 132 * |Stab01|`,
and the 5-word certificate gives `5 ≤ |Stab01|`.

The matching upper bound (`|L211| ≤ 660`, hence `|Stab01| = 5` and
`|L211| = 660`) comes from embedding `L211` into the point stabilizer of
`J1` and lives in `SporadicJ1/PointStabilizer.lean`.
-/

namespace Sporadic
namespace L211

/-- Stabilizer of the first base point in the 12-point action. -/
abbrev Stab0 : Type :=
  MulAction.stabilizer L211Subgroup (0 : Fin 12)

/-- Stabilizer of the first two base points. -/
abbrev Stab01 : Type :=
  MulAction.stabilizer Stab0 (1 : Fin 12)

/-! ## Level 1: the orbit of `0` is everything -/

theorem first_orbit_witness (x : Fin 12) :
    ∃ g : L211Subgroup, g.1 (0 : Fin 12) = x :=
  ⟨Word.toL211 (orbitZeroWord x), by simpa using orbitZeroWord_maps_zero_all x⟩

theorem orbit_zero_eq_univ :
    MulAction.orbit L211Subgroup (0 : Fin 12) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_zero_ncard :
    (MulAction.orbit L211Subgroup (0 : Fin 12)).ncard = 12 := by
  rw [orbit_zero_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `0` moves `1` to every nonzero point -/

def zeroStabElement (x : Fin 12) (hx : x ≠ 0) : Stab0 :=
  ⟨Word.toL211 (zeroStabWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (zeroStabWord x)) (0 : Fin 12) = 0
    exact zeroStabWord_fixes_zero_all x hx⟩

theorem second_orbit_witness (x : Fin 12) (hx : x ≠ 0) :
    ∃ g : Stab0, g.1.1 (1 : Fin 12) = x :=
  ⟨zeroStabElement x hx, by
    change (Word.eval (zeroStabWord x)) (1 : Fin 12) = x
    exact zeroStabWord_maps_one_all x hx⟩

theorem stab0_orbit_one_eq_nonzero :
    MulAction.orbit Stab0 (1 : Fin 12) = {x : Fin 12 | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨g, hg⟩ hx0
    have hfix : g.1.1 (0 : Fin 12) = 0 := by
      have hg0 := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg0
    have hmap : g.1.1 (1 : Fin 12) = 0 := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def, hx0] using hg
    have h10 : (1 : Fin 12) = 0 := g.1.1.injective (by rw [hmap, hfix])
    exact (by decide : (1 : Fin 12) ≠ 0) h10
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_witness x hx
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab0_orbit_one_ncard :
    (MulAction.orbit Stab0 (1 : Fin 12)).ncard = 11 := by
  rw [stab0_orbit_one_eq_nonzero]
  have hset : ({x : Fin 12 | x ≠ 0} : Set (Fin 12)) = ({0} : Set (Fin 12))ᶜ := by
    ext x
    simp
  rw [hset, Set.ncard_compl, Set.ncard_singleton]
  simp

/-! ## The 132-fold formula -/

theorem card_L211_eq_first_orbit_mul_stabilizer :
    Nat.card L211Subgroup = 12 * Nat.card Stab0 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group L211Subgroup (0 : Fin 12)]
  rw [Set.fintypeCard_eq_ncard, orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab0)]

theorem card_stab0_eq_second_orbit_mul_stabilizer :
    Nat.card Stab0 = 11 * Nat.card Stab01 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab0 (1 : Fin 12)]
  rw [Set.fintypeCard_eq_ncard, stab0_orbit_one_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab01)]

theorem card_L211_eq_132_mul_stab01 :
    Nat.card L211Subgroup = 132 * Nat.card Stab01 := by
  rw [card_L211_eq_first_orbit_mul_stabilizer,
    card_stab0_eq_second_orbit_mul_stabilizer]
  ring

/-! ## Lower bound for the two-point stabilizer -/

/-- The list of 5 two-point stabilizer elements built from the words. -/
noncomputable def stab01List : List Stab01 :=
  stab01WordList.pmap
    (fun w hw =>
      (⟨⟨Word.toL211 w, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (0 : Fin 12) = 0
          exact stab01WordList_fixes_zero w hw⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (1 : Fin 12) = 1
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

theorem stab01List_length : stab01List.length = 5 := by
  rw [stab01List, List.length_pmap]
  exact stab01WordList_length

/-- The two-point stabilizer has at least 5 elements. -/
theorem stab01_lower : 5 ≤ Nat.card Stab01 := by
  classical
  haveI : Fintype Stab01 := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 5 = stab01List.length := stab01List_length.symm
    _ ≤ Fintype.card Stab01 := stab01List_nodup.length_le_card

end L211
end Sporadic

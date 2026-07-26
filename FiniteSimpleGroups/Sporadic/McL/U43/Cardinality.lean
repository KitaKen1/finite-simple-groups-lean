/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.U43.Transitivity

/-!
# Cardinality bookkeeping for U43

Orbit-stabilizer along the base `0, 1, 6, 4` gives

`|U43| = 112 * |Stab0|`, and the word certificates bound each further
level from below: the stabilizer orbits have at least `30`, `54`, `9`
elements and the final stabilizer has at least `2`, so

`3265920 = 112 * 30 * 54 * 9 * 2 ≤ |U43|`.

The matching upper bound (`|U43| ≤ 3265920`, hence equality throughout)
comes from embedding `U43` into the point stabilizer of `McL` and lives
in `McL/PointStabilizer.lean`, exactly as `U33` closes through `J2`.
-/

-- Membership tests against the generated tables unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace U43

open GQ

/-- Stabilizer of the first base point in the 112-line action. -/
abbrev Stab0 : Type :=
  MulAction.stabilizer U43Subgroup (0 : Fin 112)

/-- Stabilizer of the first two base points. -/
abbrev Stab01 : Type :=
  MulAction.stabilizer Stab0 (1 : Fin 112)

/-- Stabilizer of the first three base points. -/
abbrev Stab012 : Type :=
  MulAction.stabilizer Stab01 (6 : Fin 112)

/-- Stabilizer of all four base points. -/
abbrev StabTail : Type :=
  MulAction.stabilizer Stab012 (4 : Fin 112)

/-! ## Level 1: the orbit of `0` is everything -/

theorem first_orbit_witness (x : Fin 112) :
    ∃ g : U43Subgroup, g.1 (0 : Fin 112) = x :=
  ⟨Word.toU43 (orbitZeroWord x), by simpa using orbitZeroWord_maps_zero_all x⟩

theorem orbit_zero_eq_univ :
    MulAction.orbit U43Subgroup (0 : Fin 112) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_zero_ncard :
    (MulAction.orbit U43Subgroup (0 : Fin 112)).ncard = 112 := by
  rw [orbit_zero_eq_univ, Set.ncard_univ]
  simp

theorem card_U43_eq_first_orbit_mul_stabilizer :
    Nat.card U43Subgroup = 112 * Nat.card Stab0 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group U43Subgroup
      (0 : Fin 112)]
  rw [Set.fintypeCard_eq_ncard, orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab0)]

/-! ## Level 2: the stabilizer of `0` moves `1` through the neighbours -/

def stab0Element (x : Fin 112) (hx : x ∈ nbrs 0) : Stab0 :=
  ⟨Word.toU43 (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (0 : Fin 112) = 0
    exact levelTwoWord_fixes_zero_all x hx⟩

theorem second_orbit_witness (x : Fin 112) (hx : x ∈ nbrs 0) :
    ∃ g : Stab0, g.1.1 (1 : Fin 112) = x :=
  ⟨stab0Element x hx, by
    change (Word.eval (levelTwoWord x)) (1 : Fin 112) = x
    exact levelTwoWord_maps_all x hx⟩

theorem stab0_orbit_one_lower :
    30 ≤ (MulAction.orbit Stab0 (1 : Fin 112)).ncard := by
  have hsub : ↑(nbrs 0) ⊆ MulAction.orbit Stab0 (1 : Fin 112) := by
    intro x hx
    obtain ⟨g, hg⟩ := second_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩
  calc 30 = (↑(nbrs 0) : Set (Fin 112)).ncard := by
        rw [Set.ncard_coe_finset]
        decide
    _ ≤ (MulAction.orbit Stab0 (1 : Fin 112)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_stab0_eq :
    Nat.card Stab0 =
      (MulAction.orbit Stab0 (1 : Fin 112)).ncard * Nat.card Stab01 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab0
      (1 : Fin 112)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab01)]

/-! ## Level 3: the stabilizer of `0, 1` moves `6` through the 54-orbit -/

def stab01Element (x : Fin 112) (hx : x ∈ orb54Set) : Stab01 :=
  let g0 : Stab0 :=
    ⟨Word.toU43 (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (0 : Fin 112) = 0
      exact levelThreeWord_fixes_zero_all x hx⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) (1 : Fin 112) = 1
    exact levelThreeWord_fixes_b30_all x hx⟩

theorem third_orbit_witness (x : Fin 112) (hx : x ∈ orb54Set) :
    ∃ g : Stab01, g.1.1.1 (6 : Fin 112) = x :=
  ⟨stab01Element x hx, by
    change (Word.eval (levelThreeWord x)) (6 : Fin 112) = x
    exact levelThreeWord_maps_all x hx⟩

theorem stab01_orbit_lower :
    54 ≤ (MulAction.orbit Stab01 (6 : Fin 112)).ncard := by
  have hsub : ↑orb54Set ⊆ MulAction.orbit Stab01 (6 : Fin 112) := by
    intro x hx
    obtain ⟨g, hg⟩ := third_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩
  calc 54 = (↑orb54Set : Set (Fin 112)).ncard := by
        rw [Set.ncard_coe_finset]
        decide
    _ ≤ (MulAction.orbit Stab01 (6 : Fin 112)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_stab01_eq :
    Nat.card Stab01 =
      (MulAction.orbit Stab01 (6 : Fin 112)).ncard * Nat.card Stab012 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab01
      (6 : Fin 112)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab012)]

/-! ## Level 4: the stabilizer of `0, 1, 6` moves `4` through the 9-orbit -/

def stab012Element (x : Fin 112) (hx : x ∈ orb9Set) : Stab012 :=
  let g0 : Stab0 :=
    ⟨Word.toU43 (levelFourWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (0 : Fin 112) = 0
      exact levelFourWord_fixes_zero_all x hx⟩
  let g1 : Stab01 :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (1 : Fin 112) = 1
      exact levelFourWord_fixes_b30_all x hx⟩
  ⟨g1, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelFourWord x)) (6 : Fin 112) = 6
    exact levelFourWord_fixes_b54_all x hx⟩

theorem fourth_orbit_witness (x : Fin 112) (hx : x ∈ orb9Set) :
    ∃ g : Stab012, g.1.1.1.1 (4 : Fin 112) = x :=
  ⟨stab012Element x hx, by
    change (Word.eval (levelFourWord x)) (4 : Fin 112) = x
    exact levelFourWord_maps_all x hx⟩

theorem stab012_orbit_lower :
    9 ≤ (MulAction.orbit Stab012 (4 : Fin 112)).ncard := by
  have hsub : ↑orb9Set ⊆ MulAction.orbit Stab012 (4 : Fin 112) := by
    intro x hx
    obtain ⟨g, hg⟩ := fourth_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩
  calc 9 = (↑orb9Set : Set (Fin 112)).ncard := by
        rw [Set.ncard_coe_finset]
        decide
    _ ≤ (MulAction.orbit Stab012 (4 : Fin 112)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_stab012_eq :
    Nat.card Stab012 =
      (MulAction.orbit Stab012 (4 : Fin 112)).ncard *
        Nat.card StabTail := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab012
      (4 : Fin 112)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabTail)]

/-! ## The tail: at least two elements -/

/-- The list of tail elements built from the two tail words. -/
noncomputable def tailList : List StabTail :=
  tailWordList.pmap
    (fun w hw =>
      (⟨⟨⟨⟨Word.toU43 w, by
              rw [MulAction.mem_stabilizer_iff]
              change (Word.eval w) (0 : Fin 112) = 0
              exact (tailWordList_fixes_base w hw).1⟩, by
            rw [MulAction.mem_stabilizer_iff]
            change (Word.eval w) (1 : Fin 112) = 1
            exact (tailWordList_fixes_base w hw).2.1⟩, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (6 : Fin 112) = 6
          exact (tailWordList_fixes_base w hw).2.2.1⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (4 : Fin 112) = 4
        exact (tailWordList_fixes_base w hw).2.2.2⟩ : StabTail))
    (fun _ h => h)

theorem tailList_map_eval :
    tailList.map (fun g : StabTail => g.1.1.1.1.1) =
      tailWordList.map Word.eval := by
  rw [tailList, List.map_pmap]
  exact List.pmap_eq_map _

theorem tailList_nodup : tailList.Nodup := by
  have h := tailWordList_evals_nodup
  rw [← tailList_map_eval] at h
  exact h.of_map _

theorem tailList_length : tailList.length = 2 := by
  rw [tailList, List.length_pmap]
  exact tailWordList_length

/-- The final stabilizer has at least 2 elements. -/
theorem stabTail_lower : 2 ≤ Nat.card StabTail := by
  classical
  haveI : Fintype StabTail := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 2 = tailList.length := tailList_length.symm
    _ ≤ Fintype.card StabTail := tailList_nodup.length_le_card

/-! ## The lower bound -/

theorem card_U43_lower : 3265920 ≤ Nat.card U43Subgroup := by
  have h4 : 9 * 2 ≤
      (MulAction.orbit Stab012 (4 : Fin 112)).ncard * Nat.card StabTail :=
    Nat.mul_le_mul stab012_orbit_lower stabTail_lower
  have h3 : 54 * (9 * 2) ≤
      (MulAction.orbit Stab01 (6 : Fin 112)).ncard * Nat.card Stab012 := by
    rw [card_stab012_eq]
    exact Nat.mul_le_mul stab01_orbit_lower h4
  have h2 : 30 * (54 * (9 * 2)) ≤
      (MulAction.orbit Stab0 (1 : Fin 112)).ncard * Nat.card Stab01 := by
    rw [card_stab01_eq]
    exact Nat.mul_le_mul stab0_orbit_one_lower h3
  have h1 : 112 * (30 * (54 * (9 * 2))) ≤ 112 * Nat.card Stab0 := by
    rw [card_stab0_eq]
    exact Nat.mul_le_mul_left 112 h2
  calc (3265920 : ℕ) = 112 * (30 * (54 * (9 * 2))) := by norm_num
    _ ≤ 112 * Nat.card Stab0 := h1
    _ = Nat.card U43Subgroup := card_U43_eq_first_orbit_mul_stabilizer.symm

end U43
end Sporadic

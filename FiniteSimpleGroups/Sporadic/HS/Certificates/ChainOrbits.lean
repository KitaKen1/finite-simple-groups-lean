/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.Certificates.StabilizerChain

/-!
# Orbit equalities for the stabilizer chain

This file turns the word certificates of `StabilizerChain.lean` into the six
orbit-size theorems used by the cardinality proof:

* `orbit_star_ncard = 100`,
* `stab99_orbit_zero_ncard = 22` (the neighbours of `*`),
* `stab990_orbit_one_ncard = 21`,
* `stab9901_orbit_two_ncard = 20`,
* `stab99012_orbit_five_ncard = 16` (the points outside the block `B0`),
* `stab990125_orbit_three_ncard = 3` (the rest of the block `B0`).

The upper bounds use the verified neighbour-map certificates: an element
fixing `*` maps points to points, and an element fixing `*,0,1,2` also
fixes the `B0`-vertex `22` (the unique common neighbour of `0,1,2` besides
`*`), which pins the last two levels.
-/

namespace Sporadic
namespace HSCertificates
namespace ChainOrbits

open StabilizerChain Graph

/-! ## Level 1: the orbit of `*` -/

theorem first_orbit_HS_witness (x : Fin 100) :
    ∃ g : HS, g.1 (99 : Fin 100) = x :=
  ⟨Word.toHS (levelOneWord x), by simpa using levelOneWord_maps_star_all x⟩

theorem orbit_star_eq_univ : MulAction.orbit HS (99 : Fin 100) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_HS_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_star_ncard : (MulAction.orbit HS (99 : Fin 100)).ncard = 100 := by
  rw [orbit_star_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `*` moving `0` through the 22 points -/

def starStabilizerElement (x : Fin 100) (hx : x ∈ nbrs 99) :
    MulAction.stabilizer HS (99 : Fin 100) :=
  ⟨Word.toHS (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (99 : Fin 100) = 99
    exact levelTwoWord_fixes_99_all x hx⟩

theorem second_orbit_stabilizer_witness (x : Fin 100) (hx : x ∈ nbrs 99) :
    ∃ g : MulAction.stabilizer HS (99 : Fin 100), g.1.1 (0 : Fin 100) = x :=
  ⟨starStabilizerElement x hx, by
    change (Word.eval (levelTwoWord x)) (0 : Fin 100) = x
    exact levelTwoWord_maps_0_all x hx⟩

theorem stab99_orbit_zero_eq :
    MulAction.orbit (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100) =
      ↑(nbrs 99) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix : g.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1 (0 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hx : g.1.1 (0 : Fin 100) ∈ nbrs 99 :=
      mem_nbrs_map g.1.1 (HS_preserves_nbrs g.1) hfix (by decide)
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_stabilizer_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab99_orbit_zero_ncard :
    (MulAction.orbit (MulAction.stabilizer HS (99 : Fin 100))
      (0 : Fin 100)).ncard = 22 := by
  rw [stab99_orbit_zero_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 3: the stabilizer of `*,0` moving `1` -/

def stab990Element (x : Fin 100) (hx : x ∈ nbrs 99) (hx0 : x ≠ 0) :
    MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100) :=
  let g0 : MulAction.stabilizer HS (99 : Fin 100) :=
    ⟨Word.toHS (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (99 : Fin 100) = 99
      exact levelThreeWord_fixes_99_all x hx hx0⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) (0 : Fin 100) = 0
    exact levelThreeWord_fixes_0_all x hx hx0⟩

theorem third_orbit_stabilizer_witness (x : Fin 100)
    (hx : x ∈ nbrs 99) (hx0 : x ≠ 0) :
    ∃ g : MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100),
      g.1.1.1 (1 : Fin 100) = x :=
  ⟨stab990Element x hx hx0, by
    change (Word.eval (levelThreeWord x)) (1 : Fin 100) = x
    exact levelThreeWord_maps_1_all x hx hx0⟩

theorem stab990_orbit_one_eq :
    MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
        (1 : Fin 100) =
      ↑((nbrs 99).erase 0) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix99 : g.1.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1 (0 : Fin 100) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1 (1 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hmem : g.1.1.1 (1 : Fin 100) ∈ nbrs 99 :=
      mem_nbrs_map g.1.1.1 (HS_preserves_nbrs g.1.1) hfix99 (by decide)
    have hne : g.1.1.1 (1 : Fin 100) ≠ 0 :=
      ne_of_value g.1.1.1 hfix0 (by decide)
    rw [hmap] at hmem hne
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hmem⟩)
  · intro hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
    obtain ⟨g, hg⟩ := third_orbit_stabilizer_witness x hmem hne
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab990_orbit_one_ncard :
    (MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
        (1 : Fin 100)).ncard = 21 := by
  rw [stab990_orbit_one_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 4: the stabilizer of `*,0,1` moving `2` -/

def stab9901Element (x : Fin 100)
    (hx : x ∈ nbrs 99) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    MulAction.stabilizer
      (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
      (1 : Fin 100) :=
  let g0 : MulAction.stabilizer HS (99 : Fin 100) :=
    ⟨Word.toHS (levelFourWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (99 : Fin 100) = 99
      exact levelFourWord_fixes_99_all x hx hx0 hx1⟩
  let g1 : MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100) :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (0 : Fin 100) = 0
      exact levelFourWord_fixes_0_all x hx hx0 hx1⟩
  ⟨g1, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelFourWord x)) (1 : Fin 100) = 1
    exact levelFourWord_fixes_1_all x hx hx0 hx1⟩

theorem fourth_orbit_stabilizer_witness (x : Fin 100)
    (hx : x ∈ nbrs 99) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ g : MulAction.stabilizer
        (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
        (1 : Fin 100),
      g.1.1.1.1 (2 : Fin 100) = x :=
  ⟨stab9901Element x hx hx0 hx1, by
    change (Word.eval (levelFourWord x)) (2 : Fin 100) = x
    exact levelFourWord_maps_2_all x hx hx0 hx1⟩

theorem stab9901_orbit_two_eq :
    MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
          (1 : Fin 100))
        (2 : Fin 100) =
      ↑(((nbrs 99).erase 0).erase 1) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix99 : g.1.1.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1 (0 : Fin 100) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1 (1 : Fin 100) = 1 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1 (2 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hmem : g.1.1.1.1 (2 : Fin 100) ∈ nbrs 99 :=
      mem_nbrs_map g.1.1.1.1 (HS_preserves_nbrs g.1.1.1) hfix99 (by decide)
    have hne0 : g.1.1.1.1 (2 : Fin 100) ≠ 0 :=
      ne_of_value g.1.1.1.1 hfix0 (by decide)
    have hne1 : g.1.1.1.1 (2 : Fin 100) ≠ 1 :=
      ne_of_value g.1.1.1.1 hfix1 (by decide)
    rw [hmap] at hmem hne0 hne1
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨hne1, Finset.mem_erase.mpr ⟨hne0, hmem⟩⟩)
  · intro hx
    obtain ⟨hne1, hx'⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
    obtain ⟨hne0, hmem⟩ := Finset.mem_erase.mp hx'
    obtain ⟨g, hg⟩ := fourth_orbit_stabilizer_witness x hmem hne0 hne1
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab9901_orbit_two_ncard :
    (MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
          (1 : Fin 100))
        (2 : Fin 100)).ncard = 20 := by
  rw [stab9901_orbit_two_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 5: the stabilizer of `*,0,1,2` moving `5` outside the block `B0` -/

/-- An element fixing `*,0,1,2` fixes the `B0`-vertex `22` (the unique
common neighbour of `0,1,2` other than `*`). -/
theorem fixes_b0_vertex (π : Perm100) (hpres : PreservesNbrs π)
    (h99 : π 99 = 99) (h0 : π 0 = 0) (h1 : π 1 = 1) (h2 : π 2 = 2) :
    π 22 = 22 := by
  have m0 : π 22 ∈ nbrs 0 := mem_nbrs_map π hpres h0 (by decide)
  have m1 : π 22 ∈ nbrs 1 := mem_nbrs_map π hpres h1 (by decide)
  have m2 : π 22 ∈ nbrs 2 := mem_nbrs_map π hpres h2 (by decide)
  have hor := common_nbrs_012 (π 22) (mem_nbrs_symm _ _ m0)
    (mem_nbrs_symm _ _ m1) (mem_nbrs_symm _ _ m2)
  rcases hor with h | h
  · exact h
  · exact absurd h (ne_of_value π h99 (by decide))

def levelFiveElement (x : Fin 100) (hx : x ∈ nbrs 99) (hx22 : x ∉ nbrs 22) :
    MulAction.stabilizer
      (MulAction.stabilizer
        (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
        (1 : Fin 100))
      (2 : Fin 100) :=
  let g0 : MulAction.stabilizer HS (99 : Fin 100) :=
    ⟨Word.toHS (levelFiveWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (99 : Fin 100) = 99
      exact levelFiveWord_fixes_99_all x hx hx22⟩
  let g1 : MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100) :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (0 : Fin 100) = 0
      exact levelFiveWord_fixes_0_all x hx hx22⟩
  let g2 : MulAction.stabilizer
      (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
      (1 : Fin 100) :=
    ⟨g1, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (1 : Fin 100) = 1
      exact levelFiveWord_fixes_1_all x hx hx22⟩
  ⟨g2, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelFiveWord x)) (2 : Fin 100) = 2
    exact levelFiveWord_fixes_2_all x hx hx22⟩

theorem fifth_orbit_stabilizer_witness (x : Fin 100)
    (hx : x ∈ nbrs 99) (hx22 : x ∉ nbrs 22) :
    ∃ g : MulAction.stabilizer
        (MulAction.stabilizer
          (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
          (1 : Fin 100))
        (2 : Fin 100),
      g.1.1.1.1.1 (5 : Fin 100) = x :=
  ⟨levelFiveElement x hx hx22, by
    change (Word.eval (levelFiveWord x)) (5 : Fin 100) = x
    exact levelFiveWord_maps_5_all x hx hx22⟩

theorem stab99012_orbit_five_eq :
    MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer
            (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
            (1 : Fin 100))
          (2 : Fin 100))
        (5 : Fin 100) = ↑(nbrs 99 \ nbrs 22) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix99 : g.1.1.1.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1.1 (0 : Fin 100) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1.1 (1 : Fin 100) = 1 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix2 : g.1.1.1.1.1 (2 : Fin 100) = 2 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1.1 (5 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hfix22 : g.1.1.1.1.1 (22 : Fin 100) = 22 :=
      fixes_b0_vertex g.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1)
        hfix99 hfix0 hfix1 hfix2
    have hmem : g.1.1.1.1.1 (5 : Fin 100) ∈ nbrs 99 :=
      mem_nbrs_map g.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1) hfix99 (by decide)
    have hnot : g.1.1.1.1.1 (5 : Fin 100) ∉ nbrs 22 :=
      not_mem_nbrs_map g.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1) hfix22
        (by decide)
    rw [hmap] at hmem hnot
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩)
  · intro hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
    obtain ⟨g, hg⟩ := fifth_orbit_stabilizer_witness x hmem hnot
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab99012_orbit_five_ncard :
    (MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer
            (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
            (1 : Fin 100))
          (2 : Fin 100))
        (5 : Fin 100)).ncard = 16 := by
  rw [stab99012_orbit_five_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 6: the stabilizer of `*,0,1,2,5` moving `3` inside the block `B0` -/

theorem mem_targets_iff :
    ∀ x : Fin 100, x ∈ ({3, 4, 21} : Finset (Fin 100)) →
      (x = 3 ∨ x = 4 ∨ x = 21) := by
  decide

def levelSixElement (x : Fin 100) (hx : x = 3 ∨ x = 4 ∨ x = 21) :
    MulAction.stabilizer
      (MulAction.stabilizer
        (MulAction.stabilizer
          (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
          (1 : Fin 100))
        (2 : Fin 100))
      (5 : Fin 100) :=
  let g0 : MulAction.stabilizer HS (99 : Fin 100) :=
    ⟨Word.toHS (levelSixWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelSixWord x)) (99 : Fin 100) = 99
      exact levelSixWord_fixes_99_all x hx⟩
  let g1 : MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100) :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelSixWord x)) (0 : Fin 100) = 0
      exact levelSixWord_fixes_0_all x hx⟩
  let g2 : MulAction.stabilizer
      (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
      (1 : Fin 100) :=
    ⟨g1, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelSixWord x)) (1 : Fin 100) = 1
      exact levelSixWord_fixes_1_all x hx⟩
  let g3 : MulAction.stabilizer
      (MulAction.stabilizer
        (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
        (1 : Fin 100))
      (2 : Fin 100) :=
    ⟨g2, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelSixWord x)) (2 : Fin 100) = 2
      exact levelSixWord_fixes_2_all x hx⟩
  ⟨g3, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelSixWord x)) (5 : Fin 100) = 5
    exact levelSixWord_fixes_5_all x hx⟩

theorem sixth_orbit_stabilizer_witness (x : Fin 100)
    (hx : x = 3 ∨ x = 4 ∨ x = 21) :
    ∃ g : MulAction.stabilizer
        (MulAction.stabilizer
          (MulAction.stabilizer
            (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
            (1 : Fin 100))
          (2 : Fin 100))
        (5 : Fin 100),
      g.1.1.1.1.1.1 (3 : Fin 100) = x :=
  ⟨levelSixElement x hx, by
    change (Word.eval (levelSixWord x)) (3 : Fin 100) = x
    exact levelSixWord_maps_3_all x hx⟩

theorem stab990125_orbit_three_eq :
    MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer
            (MulAction.stabilizer
              (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
              (1 : Fin 100))
            (2 : Fin 100))
          (5 : Fin 100))
        (3 : Fin 100) = ↑({3, 4, 21} : Finset (Fin 100)) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix99 : g.1.1.1.1.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1.1.1 (0 : Fin 100) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1.1.1 (1 : Fin 100) = 1 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix2 : g.1.1.1.1.1.1 (2 : Fin 100) = 2 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1.1.1 (3 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hfix22 : g.1.1.1.1.1.1 (22 : Fin 100) = 22 :=
      fixes_b0_vertex g.1.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1.1)
        hfix99 hfix0 hfix1 hfix2
    have hmem99 : g.1.1.1.1.1.1 (3 : Fin 100) ∈ nbrs 99 :=
      mem_nbrs_map g.1.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1.1) hfix99
        (by decide)
    have hmem22 : g.1.1.1.1.1.1 (3 : Fin 100) ∈ nbrs 22 :=
      mem_nbrs_map g.1.1.1.1.1.1 (HS_preserves_nbrs g.1.1.1.1.1) hfix22
        (by decide)
    have hne0 : g.1.1.1.1.1.1 (3 : Fin 100) ≠ 0 :=
      ne_of_value g.1.1.1.1.1.1 hfix0 (by decide)
    have hne1 : g.1.1.1.1.1.1 (3 : Fin 100) ≠ 1 :=
      ne_of_value g.1.1.1.1.1.1 hfix1 (by decide)
    have hne2 : g.1.1.1.1.1.1 (3 : Fin 100) ≠ 2 :=
      ne_of_value g.1.1.1.1.1.1 hfix2 (by decide)
    have hpin := pin_inside_B0 (g.1.1.1.1.1.1 (3 : Fin 100))
      hmem99 hmem22 hne0 hne1 hne2
    rw [hmap] at hpin
    exact Finset.mem_coe.mpr hpin
  · intro hx
    have hxor := mem_targets_iff x (Finset.mem_coe.mp hx)
    obtain ⟨g, hg⟩ := sixth_orbit_stabilizer_witness x hxor
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab990125_orbit_three_ncard :
    (MulAction.orbit
        (MulAction.stabilizer
          (MulAction.stabilizer
            (MulAction.stabilizer
              (MulAction.stabilizer (MulAction.stabilizer HS (99 : Fin 100)) (0 : Fin 100))
              (1 : Fin 100))
            (2 : Fin 100))
          (5 : Fin 100))
        (3 : Fin 100)).ncard = 3 := by
  rw [stab990125_orbit_three_eq, Set.ncard_coe_finset]
  decide

end ChainOrbits
end HSCertificates
end Sporadic

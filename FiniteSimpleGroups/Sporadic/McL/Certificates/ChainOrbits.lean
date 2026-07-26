/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.Certificates.StabilizerChain

/-!
# Orbit equalities for the stabilizer chain

This file turns the word certificates of `StabilizerChain.lean` into the
five orbit-size theorems used by the cardinality proof:

* `orbit_star_ncard = 275`,
* `stab_star_orbit_zero_ncard = 112` (the line-vertices),
* `orbit30_ncard = 30`, `orbit54_ncard = 54`, `orbit9_ncard = 9`
  (pinned by the graph certificates `pin_orb30`, `pin_orb54`,
  `pin_orb9`).

The upper bounds use the verified neighbour-map certificates through
the adjacency pattern of each base point.
-/

-- Membership tests against the 275-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace McLCertificates
namespace ChainOrbits

open StabilizerChain Graph

/-! ## Level 1: the orbit of `*` -/

theorem first_orbit_witness (x : Fin 275) :
    ∃ g : McL, g.1 (274 : Fin 275) = x :=
  ⟨Word.toMcL (levelOneWord x), by simpa using levelOneWord_maps_star_all x⟩

theorem orbit_star_eq_univ :
    MulAction.orbit McL (274 : Fin 275) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_star_ncard :
    (MulAction.orbit McL (274 : Fin 275)).ncard = 275 := by
  rw [orbit_star_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `*` moving `0` over the line-vertices -/

def starStabilizerElement (x : Fin 275) (hx : x ∈ nbrs 274) :
    MulAction.stabilizer McL (274 : Fin 275) :=
  ⟨Word.toMcL (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (274 : Fin 275) = 274
    exact levelTwoWord_fixes_star_all x hx⟩

theorem second_orbit_witness (x : Fin 275) (hx : x ∈ nbrs 274) :
    ∃ g : MulAction.stabilizer McL (274 : Fin 275), g.1.1 (0 : Fin 275) = x :=
  ⟨starStabilizerElement x hx, by
    change (Word.eval (levelTwoWord x)) (0 : Fin 275) = x
    exact levelTwoWord_maps_0_all x hx⟩

theorem stab_star_orbit_zero_eq :
    MulAction.orbit (MulAction.stabilizer McL (274 : Fin 275))
        (0 : Fin 275) = ↑(nbrs 274) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix : g.1.1 (274 : Fin 275) = 274 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1 (0 : Fin 275) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hx : g.1.1 (0 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map g.1.1 (McL_preserves_nbrs g.1) hfix (by decide)
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab_star_orbit_zero_ncard :
    (MulAction.orbit (MulAction.stabilizer McL (274 : Fin 275))
      (0 : Fin 275)).ncard = 112 := by
  rw [stab_star_orbit_zero_eq, Set.ncard_coe_finset, nbrs_star]
  decide

/-! ## Level 3: the stabilizer of `*, 0` moving `1` over the 30-orbit -/

abbrev Stab2 : Type :=
  MulAction.stabilizer (MulAction.stabilizer McL (274 : Fin 275))
    (0 : Fin 275)

def stab2Element (x : Fin 275) (hx : x ∈ orb30Set) : Stab2 :=
  let g0 : MulAction.stabilizer McL (274 : Fin 275) :=
    ⟨Word.toMcL (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (274 : Fin 275) = 274
      exact (levelThreeWord_fixes_all x hx).1⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) (0 : Fin 275) = 0
    exact (levelThreeWord_fixes_all x hx).2⟩

theorem third_orbit_witness (x : Fin 275) (hx : x ∈ orb30Set) :
    ∃ g : Stab2, g.1.1.1 (1 : Fin 275) = x :=
  ⟨stab2Element x hx, by
    change (Word.eval (levelThreeWord x)) (1 : Fin 275) = x
    exact levelThreeWord_maps_all x hx⟩

theorem stab2_orbit_eq :
    MulAction.orbit Stab2 (1 : Fin 275) = ↑orb30Set := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix274 : g.1.1.1 (274 : Fin 275) = 274 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1 (0 : Fin 275) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1 (1 : Fin 275) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs g.1.1.1 := McL_preserves_nbrs g.1.1
    have h274 : g.1.1.1 (1 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map g.1.1.1 hpres hfix274 (by decide)
    have h0 : g.1.1.1 (1 : Fin 275) ∈ nbrs 0 :=
      mem_nbrs_map g.1.1.1 hpres hfix0 (by decide)
    have hx : g.1.1.1 (1 : Fin 275) ∈ orb30Set := pin_orb30 _ h274 h0
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := third_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab2_orbit_ncard :
    (MulAction.orbit Stab2 (1 : Fin 275)).ncard = 30 := by
  rw [stab2_orbit_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 4: the stabilizer of `*, 0, 1` moving `6` over the 54-orbit -/

abbrev Stab3 : Type :=
  MulAction.stabilizer Stab2 (1 : Fin 275)

def stab3Element (x : Fin 275) (hx : x ∈ orb54Set) : Stab3 :=
  let g0 : MulAction.stabilizer McL (274 : Fin 275) :=
    ⟨Word.toMcL (levelFourWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (274 : Fin 275) = 274
      exact (levelFourWord_fixes_all x hx).1⟩
  let g1 : Stab2 :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFourWord x)) (0 : Fin 275) = 0
      exact (levelFourWord_fixes_all x hx).2.1⟩
  ⟨g1, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelFourWord x)) (1 : Fin 275) = 1
    exact (levelFourWord_fixes_all x hx).2.2⟩

theorem fourth_orbit_witness (x : Fin 275) (hx : x ∈ orb54Set) :
    ∃ g : Stab3, g.1.1.1.1 (6 : Fin 275) = x :=
  ⟨stab3Element x hx, by
    change (Word.eval (levelFourWord x)) (6 : Fin 275) = x
    exact levelFourWord_maps_all x hx⟩

theorem stab3_orbit_eq :
    MulAction.orbit Stab3 (6 : Fin 275) = ↑orb54Set := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix274 : g.1.1.1.1 (274 : Fin 275) = 274 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1 (0 : Fin 275) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1 (1 : Fin 275) = 1 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1 (6 : Fin 275) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs g.1.1.1.1 := McL_preserves_nbrs g.1.1.1
    have h274 : g.1.1.1.1 (6 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map g.1.1.1.1 hpres hfix274 (by decide)
    have h0 : g.1.1.1.1 (6 : Fin 275) ∉ nbrs 0 :=
      not_mem_nbrs_map g.1.1.1.1 hpres hfix0 (by decide)
    have h1 : g.1.1.1.1 (6 : Fin 275) ∉ nbrs 1 :=
      not_mem_nbrs_map g.1.1.1.1 hpres hfix1 (by decide)
    have hx : g.1.1.1.1 (6 : Fin 275) ∈ orb54Set := pin_orb54 _ h274 h0 h1
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := fourth_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab3_orbit_ncard :
    (MulAction.orbit Stab3 (6 : Fin 275)).ncard = 54 := by
  rw [stab3_orbit_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 5: the stabilizer of `*, 0, 1, 6` moving `4` over the
9-orbit -/

abbrev Stab4 : Type :=
  MulAction.stabilizer Stab3 (6 : Fin 275)

def stab4Element (x : Fin 275) (hx : x ∈ orb9Set) : Stab4 :=
  let g0 : MulAction.stabilizer McL (274 : Fin 275) :=
    ⟨Word.toMcL (levelFiveWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (274 : Fin 275) = 274
      exact (levelFiveWord_fixes_all x hx).1⟩
  let g1 : Stab2 :=
    ⟨g0, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (0 : Fin 275) = 0
      exact (levelFiveWord_fixes_all x hx).2.1⟩
  let g2 : Stab3 :=
    ⟨g1, by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelFiveWord x)) (1 : Fin 275) = 1
      exact (levelFiveWord_fixes_all x hx).2.2.1⟩
  ⟨g2, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelFiveWord x)) (6 : Fin 275) = 6
    exact (levelFiveWord_fixes_all x hx).2.2.2⟩

theorem fifth_orbit_witness (x : Fin 275) (hx : x ∈ orb9Set) :
    ∃ g : Stab4, g.1.1.1.1.1 (4 : Fin 275) = x :=
  ⟨stab4Element x hx, by
    change (Word.eval (levelFiveWord x)) (4 : Fin 275) = x
    exact levelFiveWord_maps_all x hx⟩

theorem stab4_orbit_eq :
    MulAction.orbit Stab4 (4 : Fin 275) = ↑orb9Set := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix274 : g.1.1.1.1.1 (274 : Fin 275) = 274 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1.1 (0 : Fin 275) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1.1 (1 : Fin 275) = 1 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix6 : g.1.1.1.1.1 (6 : Fin 275) = 6 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1.1 (4 : Fin 275) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs g.1.1.1.1.1 := McL_preserves_nbrs g.1.1.1.1
    have h274 : g.1.1.1.1.1 (4 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map g.1.1.1.1.1 hpres hfix274 (by decide)
    have h0 : g.1.1.1.1.1 (4 : Fin 275) ∈ nbrs 0 :=
      mem_nbrs_map g.1.1.1.1.1 hpres hfix0 (by decide)
    have h6 : g.1.1.1.1.1 (4 : Fin 275) ∈ nbrs 6 :=
      mem_nbrs_map g.1.1.1.1.1 hpres hfix6 (by decide)
    have h1 : g.1.1.1.1.1 (4 : Fin 275) ∉ nbrs 1 :=
      not_mem_nbrs_map g.1.1.1.1.1 hpres hfix1 (by decide)
    have hx : g.1.1.1.1.1 (4 : Fin 275) ∈ orb9Set :=
      pin_orb9 _ h274 h0 h6 h1
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := fifth_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab4_orbit_ncard :
    (MulAction.orbit Stab4 (4 : Fin 275)).ncard = 9 := by
  rw [stab4_orbit_eq, Set.ncard_coe_finset]
  decide

end ChainOrbits
end McLCertificates
end Sporadic

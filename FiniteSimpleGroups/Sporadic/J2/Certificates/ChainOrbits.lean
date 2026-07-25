/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.Certificates.StabilizerChain

/-!
# Orbit equalities for the stabilizer chain

This file turns the word certificates of `StabilizerChain.lean` into the
three orbit-size theorems used by the cardinality proof:

* `orbit_star_ncard = 100`,
* `stab99_orbit_zero_ncard = 36` (the neighbours of `*`),
* `stab990_orbit_38_ncard = 42` (the level-three orbit, pinned by
  `pin_orb42`).

The upper bounds use the verified neighbour-map certificates: an element
fixing `*` maps neighbours of `*` to neighbours of `*`, and an element
fixing `*, 0` keeps `38` inside the 42-vertex set of vertices that are
adjacent to neither `*` nor `0`.
-/

-- Membership tests against the 100-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace J2Certificates
namespace ChainOrbits

open StabilizerChain Graph

/-! ## Level 1: the orbit of `*` -/

theorem first_orbit_J2_witness (x : Fin 100) :
    ∃ g : J2, g.1 (99 : Fin 100) = x :=
  ⟨Word.toJ2 (levelOneWord x), by simpa using levelOneWord_maps_star_all x⟩

theorem orbit_star_eq_univ : MulAction.orbit J2 (99 : Fin 100) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_J2_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_star_ncard : (MulAction.orbit J2 (99 : Fin 100)).ncard = 100 := by
  rw [orbit_star_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `*` moving `0` through the 36 neighbours -/

def starStabilizerElement (x : Fin 100) (hx : x ∈ nbrs 99) :
    MulAction.stabilizer J2 (99 : Fin 100) :=
  ⟨Word.toJ2 (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (99 : Fin 100) = 99
    exact levelTwoWord_fixes_99_all x hx⟩

theorem second_orbit_stabilizer_witness (x : Fin 100) (hx : x ∈ nbrs 99) :
    ∃ g : MulAction.stabilizer J2 (99 : Fin 100), g.1.1 (0 : Fin 100) = x :=
  ⟨starStabilizerElement x hx, by
    change (Word.eval (levelTwoWord x)) (0 : Fin 100) = x
    exact levelTwoWord_maps_0_all x hx⟩

theorem stab99_orbit_zero_eq :
    MulAction.orbit (MulAction.stabilizer J2 (99 : Fin 100)) (0 : Fin 100) =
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
      mem_nbrs_map g.1.1 (J2_preserves_nbrs g.1) hfix (by decide)
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_stabilizer_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab99_orbit_zero_ncard :
    (MulAction.orbit (MulAction.stabilizer J2 (99 : Fin 100))
      (0 : Fin 100)).ncard = 36 := by
  rw [stab99_orbit_zero_eq, Set.ncard_coe_finset, nbrs_star]
  decide

/-! ## Level 3: the stabilizer of `*,0` moving `38` through the 42 vertices -/

def stab990Element (x : Fin 100) (hx : x ∈ orb42Set) :
    MulAction.stabilizer (MulAction.stabilizer J2 (99 : Fin 100)) (0 : Fin 100) :=
  let g0 : MulAction.stabilizer J2 (99 : Fin 100) :=
    ⟨Word.toJ2 (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (99 : Fin 100) = 99
      exact levelThreeWord_fixes_99_all x hx⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) (0 : Fin 100) = 0
    exact levelThreeWord_fixes_0_all x hx⟩

theorem third_orbit_stabilizer_witness (x : Fin 100) (hx : x ∈ orb42Set) :
    ∃ g : MulAction.stabilizer (MulAction.stabilizer J2 (99 : Fin 100)) (0 : Fin 100),
      g.1.1.1 (38 : Fin 100) = x :=
  ⟨stab990Element x hx, by
    change (Word.eval (levelThreeWord x)) (38 : Fin 100) = x
    exact levelThreeWord_maps_38_all x hx⟩

theorem stab990_orbit_38_eq :
    MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer J2 (99 : Fin 100)) (0 : Fin 100))
        (38 : Fin 100) =
      ↑orb42Set := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix99 : g.1.1.1 (99 : Fin 100) = 99 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1 (0 : Fin 100) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1 (38 : Fin 100) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs g.1.1.1 := J2_preserves_nbrs g.1.1
    have hn99 : g.1.1.1 (38 : Fin 100) ∉ nbrs 99 :=
      not_mem_nbrs_map g.1.1.1 hpres hfix99 (by decide)
    have hne99 : g.1.1.1 (38 : Fin 100) ≠ 99 :=
      ne_of_value g.1.1.1 hfix99 (by decide)
    have hn0 : g.1.1.1 (38 : Fin 100) ∉ nbrs 0 :=
      not_mem_nbrs_map g.1.1.1 hpres hfix0 (by decide)
    have hne0 : g.1.1.1 (38 : Fin 100) ≠ 0 :=
      ne_of_value g.1.1.1 hfix0 (by decide)
    have hx : g.1.1.1 (38 : Fin 100) ∈ orb42Set :=
      pin_orb42 _ hn99 hne99 hn0 hne0
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := third_orbit_stabilizer_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab990_orbit_38_ncard :
    (MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer J2 (99 : Fin 100)) (0 : Fin 100))
        (38 : Fin 100)).ncard = 42 := by
  rw [stab990_orbit_38_eq, Set.ncard_coe_finset]
  decide

end ChainOrbits
end J2Certificates
end Sporadic

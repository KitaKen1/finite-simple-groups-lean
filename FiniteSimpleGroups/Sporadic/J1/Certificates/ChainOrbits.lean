/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.Certificates.StabilizerChain

/-!
# Orbit equalities for the stabilizer chain

This file turns the word certificates of `StabilizerChain.lean` into the
three orbit-size theorems used by the cardinality proof:

* `orbit_star_ncard = 266`,
* `stab_orbit_zero_ncard = 11` (the neighbours of `*`),
* `stab0_orbit_one_ncard = 10` (the other neighbours of `*`, pinned by
  `pin_orb10`).

The upper bounds use the verified neighbour-map certificates: an element
fixing `*` maps neighbours of `*` to neighbours of `*`, and an element
fixing `*, 0` keeps `1` inside the 10 neighbours of `*` other than `0`.
-/

-- Membership tests against the 266-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace J1Certificates
namespace ChainOrbits

open StabilizerChain Graph

/-! ## Level 1: the orbit of `*` -/

theorem first_orbit_J1_witness (x : Fin 266) :
    ∃ g : J1, g.1 (265 : Fin 266) = x :=
  ⟨Word.toJ1 (levelOneWord x), by simpa using levelOneWord_maps_star_all x⟩

theorem orbit_star_eq_univ : MulAction.orbit J1 (265 : Fin 266) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_J1_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_star_ncard : (MulAction.orbit J1 (265 : Fin 266)).ncard = 266 := by
  rw [orbit_star_eq_univ, Set.ncard_univ]
  simp

/-! ## Level 2: the stabilizer of `*` moving `0` through the 11 neighbours -/

def starStabilizerElement (x : Fin 266) (hx : x ∈ nbrs 265) :
    MulAction.stabilizer J1 (265 : Fin 266) :=
  ⟨Word.toJ1 (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (265 : Fin 266) = 265
    exact levelTwoWord_fixes_star_all x hx⟩

theorem second_orbit_stabilizer_witness (x : Fin 266) (hx : x ∈ nbrs 265) :
    ∃ g : MulAction.stabilizer J1 (265 : Fin 266), g.1.1 (0 : Fin 266) = x :=
  ⟨starStabilizerElement x hx, by
    change (Word.eval (levelTwoWord x)) (0 : Fin 266) = x
    exact levelTwoWord_maps_0_all x hx⟩

theorem stab_orbit_zero_eq :
    MulAction.orbit (MulAction.stabilizer J1 (265 : Fin 266)) (0 : Fin 266) =
      ↑(nbrs 265) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix : g.1.1 (265 : Fin 266) = 265 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1 (0 : Fin 266) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hx : g.1.1 (0 : Fin 266) ∈ nbrs 265 :=
      mem_nbrs_map g.1.1 (J1_preserves_nbrs g.1) hfix (by decide)
    rw [hmap] at hx
    exact Finset.mem_coe.mpr hx
  · intro hx
    obtain ⟨g, hg⟩ := second_orbit_stabilizer_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab_orbit_zero_ncard :
    (MulAction.orbit (MulAction.stabilizer J1 (265 : Fin 266))
      (0 : Fin 266)).ncard = 11 := by
  rw [stab_orbit_zero_eq, Set.ncard_coe_finset]
  decide

/-! ## Level 3: the stabilizer of `*,0` moving `1` through the 10 vertices -/

def stab0Element (x : Fin 266) (hx : x ∈ nbrs 265) (hx0 : x ≠ 0) :
    MulAction.stabilizer (MulAction.stabilizer J1 (265 : Fin 266)) (0 : Fin 266) :=
  let g0 : MulAction.stabilizer J1 (265 : Fin 266) :=
    ⟨Word.toJ1 (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (265 : Fin 266) = 265
      exact levelThreeWord_fixes_star_all x hx hx0⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) (0 : Fin 266) = 0
    exact levelThreeWord_fixes_0_all x hx hx0⟩

theorem third_orbit_stabilizer_witness (x : Fin 266)
    (hx : x ∈ nbrs 265) (hx0 : x ≠ 0) :
    ∃ g : MulAction.stabilizer (MulAction.stabilizer J1 (265 : Fin 266)) (0 : Fin 266),
      g.1.1.1 (1 : Fin 266) = x :=
  ⟨stab0Element x hx hx0, by
    change (Word.eval (levelThreeWord x)) (1 : Fin 266) = x
    exact levelThreeWord_maps_1_all x hx hx0⟩

theorem stab0_orbit_one_eq :
    MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer J1 (265 : Fin 266)) (0 : Fin 266))
        (1 : Fin 266) =
      ↑(nbrs 265 \ {0}) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix265 : g.1.1.1 (265 : Fin 266) = 265 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.1.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1 (0 : Fin 266) = 0 := by
      have h := (MulAction.mem_stabilizer_iff.mp g.2)
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1 (1 : Fin 266) = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs g.1.1.1 := J1_preserves_nbrs g.1.1
    have hn : g.1.1.1 (1 : Fin 266) ∈ nbrs 265 :=
      mem_nbrs_map g.1.1.1 hpres hfix265 (by decide)
    have hne : g.1.1.1 (1 : Fin 266) ≠ 0 :=
      ne_of_value g.1.1.1 hfix0 (by decide)
    rw [hmap] at hn hne
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
      ⟨hn, by simpa using hne⟩)
  · intro hx
    obtain ⟨hn, hne⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
    have hne' : x ≠ 0 := by simpa using hne
    obtain ⟨g, hg⟩ := third_orbit_stabilizer_witness x hn hne'
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem stab0_orbit_one_ncard :
    (MulAction.orbit
        (MulAction.stabilizer (MulAction.stabilizer J1 (265 : Fin 266)) (0 : Fin 266))
        (1 : Fin 266)).ncard = 10 := by
  rw [stab0_orbit_one_eq, Set.ncard_coe_finset]
  decide

end ChainOrbits
end J1Certificates
end Sporadic

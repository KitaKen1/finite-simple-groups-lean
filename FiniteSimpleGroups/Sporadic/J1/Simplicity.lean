/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Sylow
import FiniteSimpleGroups.Sporadic.J1.PointStabilizer

/-!
# Simplicity of J1

The point-stabilizer argument, adapted to the rank-5 action on the 266
vertices of the Livingstone graph (`J1` is not 2-transitive; the point
stabilizer has four suborbits, of sizes 11, 12, 110, and 132):

Let `N` be a nontrivial normal subgroup and `S` the stabilizer of `*`
(the embedded `L2(11)`, simple by `simple_L211`).

1. The orbit `B = N · *` satisfies `* ∈ B`, and whenever `g · * ∈ B` the
   whole `g`-image of `B` stays inside `B` (normality).  Word
   certificates make the stabilizer of `*` transitive on each of the four
   suborbits, so `B` is `{*}` together with a union of suborbits.  A
   nontrivial normal subgroup moves `*`, so the union is nonempty, and
   fourteen refutation certificates (a word `g` with `g · * ∈ B` but
   `g x ∉ B` for an explicit `x ∈ B`) exclude every proper nonempty
   union.  Hence `B` is everything: `N` is transitive.
2. Orbit-stabilizer: `|N| = 266 * |N ∩ S|`.
3. `N ∩ S ⊴ S` and `S` is simple, so `N ∩ S = ⊥` or `S ≤ N`; in the second
   case `|N| = 175560` and `N = ⊤`.
4. If `N ∩ S = ⊥`: `|N| = 266` and `n ↦ n · *` is an `S`-equivariant
   bijection from `N` to the vertices.  A group of order `266 = 2·7·19`
   has a unique Sylow 19-subgroup (the Sylow count divides 266 and is
   `≡ 1 mod 19`), so it has exactly `18` elements of order 19; but their
   image on the vertices is a nonempty union of suborbits, of size
   `11`, `12`, `23`, `110`, `132`, or larger — never `18`.
-/

-- Membership tests against the 266-entry tables unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace J1Simplicity

open J1Certificates J1Certificates.StabilizerChain J1Certificates.Graph
open J1PointStabilizer

/-! ## Permutation helpers -/

theorem perm_apply_inv_self (f : Perm266) (x : Fin 266) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Perm266) (x : Fin 266) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Stabilizer witnesses along the four suborbits -/

/-- Stabilizer words moving any matching vertex to any matching vertex. -/
theorem stab_match_witness (p q : Fin 266)
    (hp : p ∈ subMatch) (hq : q ∈ subMatch) :
    ∃ s : J1, s.1 265 = 265 ∧ s.1 p = q := by
  have hp' : p ∈ nbrs 265 := by rw [nbrs_star]; exact hp
  have hq' : q ∈ nbrs 265 := by rw [nbrs_star]; exact hq
  set Wp := Word.toJ1 (levelTwoWord p) with hWp
  set Wq := Word.toJ1 (levelTwoWord q) with hWq
  have hWp0 : Wp.1 (0 : Fin 266) = p := by
    simpa [hWp] using levelTwoWord_maps_0_all p hp'
  have hWp265 : Wp.1 (265 : Fin 266) = 265 := by
    simpa [hWp] using levelTwoWord_fixes_star_all p hp'
  have hWq0 : Wq.1 (0 : Fin 266) = q := by
    simpa [hWq] using levelTwoWord_maps_0_all q hq'
  have hWq265 : Wq.1 (265 : Fin 266) = 265 := by
    simpa [hWq] using levelTwoWord_fixes_star_all q hq'
  have hWpInv265 : Wp.1⁻¹ (265 : Fin 266) = 265 := by
    conv_lhs => rw [← hWp265]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 0 := by
    rw [← hWp0, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 265 = 265
    rw [Equiv.Perm.mul_apply, hWpInv265, hWq265]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq0]

/-- Stabilizer words moving any point vertex to any point vertex. -/
theorem stab_point_witness (p q : Fin 266)
    (hp : p ∈ subPoint) (hq : q ∈ subPoint) :
    ∃ s : J1, s.1 265 = 265 ∧ s.1 p = q := by
  set Wp := Word.toJ1 (subPointWord p) with hWp
  set Wq := Word.toJ1 (subPointWord q) with hWq
  have hWpr : Wp.1 (11 : Fin 266) = p := by
    simpa [hWp] using subPointWord_maps_rep p hp
  have hWp265 : Wp.1 (265 : Fin 266) = 265 := by
    simpa [hWp] using subPointWord_fixes_star p hp
  have hWqr : Wq.1 (11 : Fin 266) = q := by
    simpa [hWq] using subPointWord_maps_rep q hq
  have hWq265 : Wq.1 (265 : Fin 266) = 265 := by
    simpa [hWq] using subPointWord_fixes_star q hq
  have hWpInv265 : Wp.1⁻¹ (265 : Fin 266) = 265 := by
    conv_lhs => rw [← hWp265]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 11 := by
    rw [← hWpr, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 265 = 265
    rw [Equiv.Perm.mul_apply, hWpInv265, hWq265]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWqr]

/-- Stabilizer words moving any first-family hexad vertex to any other. -/
theorem stab_hexA_witness (p q : Fin 266)
    (hp : p ∈ subHexA) (hq : q ∈ subHexA) :
    ∃ s : J1, s.1 265 = 265 ∧ s.1 p = q := by
  set Wp := Word.toJ1 (subHexAWord p) with hWp
  set Wq := Word.toJ1 (subHexAWord q) with hWq
  have hWpr : Wp.1 (23 : Fin 266) = p := by
    simpa [hWp] using subHexAWord_maps_rep p hp
  have hWp265 : Wp.1 (265 : Fin 266) = 265 := by
    simpa [hWp] using subHexAWord_fixes_star p hp
  have hWqr : Wq.1 (23 : Fin 266) = q := by
    simpa [hWq] using subHexAWord_maps_rep q hq
  have hWq265 : Wq.1 (265 : Fin 266) = 265 := by
    simpa [hWq] using subHexAWord_fixes_star q hq
  have hWpInv265 : Wp.1⁻¹ (265 : Fin 266) = 265 := by
    conv_lhs => rw [← hWp265]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 23 := by
    rw [← hWpr, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 265 = 265
    rw [Equiv.Perm.mul_apply, hWpInv265, hWq265]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWqr]

/-- Stabilizer words moving any second-family hexad vertex to any other. -/
theorem stab_hexB_witness (p q : Fin 266)
    (hp : p ∈ subHexB) (hq : q ∈ subHexB) :
    ∃ s : J1, s.1 265 = 265 ∧ s.1 p = q := by
  set Wp := Word.toJ1 (subHexBWord p) with hWp
  set Wq := Word.toJ1 (subHexBWord q) with hWq
  have hWpr : Wp.1 (133 : Fin 266) = p := by
    simpa [hWp] using subHexBWord_maps_rep p hp
  have hWp265 : Wp.1 (265 : Fin 266) = 265 := by
    simpa [hWp] using subHexBWord_fixes_star p hp
  have hWqr : Wq.1 (133 : Fin 266) = q := by
    simpa [hWq] using subHexBWord_maps_rep q hq
  have hWq265 : Wq.1 (265 : Fin 266) = 265 := by
    simpa [hWq] using subHexBWord_fixes_star q hq
  have hWpInv265 : Wp.1⁻¹ (265 : Fin 266) = 265 := by
    conv_lhs => rw [← hWp265]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 133 := by
    rw [← hWpr, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 265 = 265
    rw [Equiv.Perm.mul_apply, hWpInv265, hWq265]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWqr]

/-! ## The orbit of `*` under a normal subgroup -/

/-- The orbit of `*` under `N`, as a set of vertices. -/
def orbSet (N : Subgroup J1) : Set (Fin 266) :=
  {x | ∃ m ∈ N, (m : J1).1 265 = x}

theorem orbSet_star_mem (N : Subgroup J1) : (265 : Fin 266) ∈ orbSet N :=
  ⟨1, N.one_mem, by simp⟩

/-- Normality: if `g` maps `*` into the orbit, it maps the orbit into the
orbit. -/
theorem orbSet_apply_mem (N : Subgroup J1) (hN : N.Normal) (g : J1)
    (hg : g.1 265 ∈ orbSet N) {x : Fin 266} (hx : x ∈ orbSet N) :
    g.1 x ∈ orbSet N := by
  obtain ⟨m', hm', hm'x⟩ := hx
  obtain ⟨m'', hm'', hm''s⟩ := hg
  refine ⟨g * m' * g⁻¹ * m'',
    N.mul_mem (by simpa [mul_assoc] using hN.conj_mem m' hm' g) hm'', ?_⟩
  change (g.1 * m'.1 * g.1⁻¹ * m''.1) 265 = g.1 x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    hm''s, perm_inv_apply_self, hm'x]

/-- A closure step: a stabilizer witness transports orbit membership. -/
theorem orbSet_closed_of_witness (N : Subgroup J1) (hN : N.Normal)
    {x y : Fin 266} (hx : x ∈ orbSet N)
    (s : J1) (hs : s.1 265 = 265) (hsxy : s.1 x = y) : y ∈ orbSet N := by
  have hstar : s.1 265 ∈ orbSet N := by
    rw [hs]
    exact orbSet_star_mem N
  have := orbSet_apply_mem N hN s hstar hx
  rwa [hsxy] at this

/-- If the orbit meets the matching suborbit, it contains it. -/
theorem orbSet_match_closed (N : Subgroup J1) (hN : N.Normal)
    (h : ∃ x ∈ orbSet N, x ∈ subMatch) :
    ∀ y ∈ subMatch, y ∈ orbSet N := by
  obtain ⟨x, hxB, hxM⟩ := h
  intro y hy
  obtain ⟨s, hs265, hsxy⟩ := stab_match_witness x y hxM hy
  exact orbSet_closed_of_witness N hN hxB s hs265 hsxy

/-- If the orbit meets the point suborbit, it contains it. -/
theorem orbSet_point_closed (N : Subgroup J1) (hN : N.Normal)
    (h : ∃ x ∈ orbSet N, x ∈ subPoint) :
    ∀ y ∈ subPoint, y ∈ orbSet N := by
  obtain ⟨x, hxB, hxM⟩ := h
  intro y hy
  obtain ⟨s, hs265, hsxy⟩ := stab_point_witness x y hxM hy
  exact orbSet_closed_of_witness N hN hxB s hs265 hsxy

/-- If the orbit meets the first hexad suborbit, it contains it. -/
theorem orbSet_hexA_closed (N : Subgroup J1) (hN : N.Normal)
    (h : ∃ x ∈ orbSet N, x ∈ subHexA) :
    ∀ y ∈ subHexA, y ∈ orbSet N := by
  obtain ⟨x, hxB, hxM⟩ := h
  intro y hy
  obtain ⟨s, hs265, hsxy⟩ := stab_hexA_witness x y hxM hy
  exact orbSet_closed_of_witness N hN hxB s hs265 hsxy

/-- If the orbit meets the second hexad suborbit, it contains it. -/
theorem orbSet_hexB_closed (N : Subgroup J1) (hN : N.Normal)
    (h : ∃ x ∈ orbSet N, x ∈ subHexB) :
    ∀ y ∈ subHexB, y ∈ orbSet N := by
  obtain ⟨x, hxB, hxM⟩ := h
  intro y hy
  obtain ⟨s, hs265, hsxy⟩ := stab_hexB_witness x y hxM hy
  exact orbSet_closed_of_witness N hN hxB s hs265 hsxy

/-- Every non-`*` vertex lies in one of the four suborbits. -/
theorem suborbit_partition :
    ∀ v : Fin 266, v ≠ 265 →
      v ∈ subMatch ∨ v ∈ subPoint ∨ v ∈ subHexA ∨ v ∈ subHexB := by
  decide

/-! ## Excluding the proper unions -/

/-- A refutation certificate contradicts `orbSet N = BU`. -/
theorem refute_case (N : Subgroup J1) (hN : N.Normal)
    (BU : Finset (Fin 266)) (w : Word) (xU : Fin 266)
    (hstar : (Word.eval w) 265 ∈ BU) (hxU : xU ∈ BU)
    (hmv : (Word.eval w) xU ∉ BU)
    (hsub : ∀ y ∈ BU, y ∈ orbSet N) (hsup : ∀ y ∈ orbSet N, y ∈ BU) :
    False := by
  have h1 : (Word.toJ1 w).1 265 ∈ orbSet N := hsub _ hstar
  have h2 : xU ∈ orbSet N := hsub _ hxU
  have h3 := orbSet_apply_mem N hN (Word.toJ1 w) h1 h2
  exact hmv (hsup _ h3)

section Transitivity

variable (N : Subgroup J1) (hN : N.Normal)

/-- The heart of the rank-5 argument: a normal subgroup moving `*` has
full orbit. -/
theorem orbSet_eq_univ_of_moved
    (hN : N.Normal)
    (hmoved : ∃ m ∈ N, (m : J1).1 265 ≠ 265) :
    ∀ x : Fin 266, x ∈ orbSet N := by
  classical
  obtain ⟨m0, hm0N, hm0⟩ := hmoved
  have hz : (m0 : J1).1 265 ∈ orbSet N := ⟨m0, hm0N, rfl⟩
  by_cases hM : ∃ x ∈ orbSet N, x ∈ subMatch
  · by_cases hP : ∃ x ∈ orbSet N, x ∈ subPoint
    · by_cases hA : ∃ x ∈ orbSet N, x ∈ subHexA
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · -- all four suborbits: the orbit is everything
          intro x
          by_cases hx : x = 265
          · rw [hx]; exact orbSet_star_mem N
          rcases suborbit_partition x hx with h | h | h | h
          · exact orbSet_match_closed N hN hM x h
          · exact orbSet_point_closed N hN hP x h
          · exact orbSet_hexA_closed N hN hA x h
          · exact orbSet_hexB_closed N hN hB x h
        · exfalso
          refine refute_case N hN _ _ _ refutMatchPointHexA_star
            refutMatchPointHexA_moved.1 refutMatchPointHexA_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchPointHexASet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | (h | h) | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_point_closed N hN hP y h
            · exact orbSet_hexA_closed N hN hA y h
          · intro y hyB
            simp only [refutMatchPointHexASet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
            · exact absurd ⟨y, hyB, h⟩ hB
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutMatchPointHexB_star
            refutMatchPointHexB_moved.1 refutMatchPointHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchPointHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | (h | h) | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_point_closed N hN hP y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutMatchPointHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutMatchPoint_star
            refutMatchPoint_moved.1 refutMatchPoint_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchPointSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_point_closed N hN hP y h
          · intro y hyB
            simp only [refutMatchPointSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact absurd ⟨y, hyB, h⟩ hB
    · by_cases hA : ∃ x ∈ orbSet N, x ∈ subHexA
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutMatchHexAHexB_star
            refutMatchHexAHexB_moved.1 refutMatchHexAHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchHexAHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | (h | h) | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_hexA_closed N hN hA y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutMatchHexAHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl (Or.inl h))
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutMatchHexA_star
            refutMatchHexA_moved.1 refutMatchHexA_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchHexASet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_hexA_closed N hN hA y h
          · intro y hyB
            simp only [refutMatchHexASet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact Or.inr (Or.inr h)
            · exact absurd ⟨y, hyB, h⟩ hB
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutMatchHexB_star
            refutMatchHexB_moved.1 refutMatchHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutMatchHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutMatch_star
            refutMatch_moved.1 refutMatch_moved.2 ?_ ?_
          · intro y hy
            simp only [refutMatchSet, Finset.mem_insert] at hy
            rcases hy with rfl | h
            · exact orbSet_star_mem N
            · exact orbSet_match_closed N hN hM y h
          · intro y hyB
            simp only [refutMatchSet, Finset.mem_insert]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact Or.inr h
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact absurd ⟨y, hyB, h⟩ hB
  · by_cases hP : ∃ x ∈ orbSet N, x ∈ subPoint
    · by_cases hA : ∃ x ∈ orbSet N, x ∈ subHexA
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutPointHexAHexB_star
            refutPointHexAHexB_moved.1 refutPointHexAHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutPointHexAHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | (h | h) | h
            · exact orbSet_star_mem N
            · exact orbSet_point_closed N hN hP y h
            · exact orbSet_hexA_closed N hN hA y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutPointHexAHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutPointHexA_star
            refutPointHexA_moved.1 refutPointHexA_moved.2 ?_ ?_
          · intro y hy
            simp only [refutPointHexASet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_point_closed N hN hP y h
            · exact orbSet_hexA_closed N hN hA y h
          · intro y hyB
            simp only [refutPointHexASet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact absurd ⟨y, hyB, h⟩ hB
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutPointHexB_star
            refutPointHexB_moved.1 refutPointHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutPointHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_point_closed N hN hP y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutPointHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact Or.inr (Or.inl h)
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutPoint_star
            refutPoint_moved.1 refutPoint_moved.2 ?_ ?_
          · intro y hy
            simp only [refutPointSet, Finset.mem_insert] at hy
            rcases hy with rfl | h
            · exact orbSet_star_mem N
            · exact orbSet_point_closed N hN hP y h
          · intro y hyB
            simp only [refutPointSet, Finset.mem_insert]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact Or.inr h
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact absurd ⟨y, hyB, h⟩ hB
    · by_cases hA : ∃ x ∈ orbSet N, x ∈ subHexA
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutHexAHexB_star
            refutHexAHexB_moved.1 refutHexAHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutHexAHexBSet, Finset.mem_insert,
              Finset.mem_union] at hy
            rcases hy with rfl | h | h
            · exact orbSet_star_mem N
            · exact orbSet_hexA_closed N hN hA y h
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutHexAHexBSet, Finset.mem_insert,
              Finset.mem_union]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        · exfalso
          refine refute_case N hN _ _ _ refutHexA_star
            refutHexA_moved.1 refutHexA_moved.2 ?_ ?_
          · intro y hy
            simp only [refutHexASet, Finset.mem_insert] at hy
            rcases hy with rfl | h
            · exact orbSet_star_mem N
            · exact orbSet_hexA_closed N hN hA y h
          · intro y hyB
            simp only [refutHexASet, Finset.mem_insert]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact Or.inr h
            · exact absurd ⟨y, hyB, h⟩ hB
      · by_cases hB : ∃ x ∈ orbSet N, x ∈ subHexB
        · exfalso
          refine refute_case N hN _ _ _ refutHexB_star
            refutHexB_moved.1 refutHexB_moved.2 ?_ ?_
          · intro y hy
            simp only [refutHexBSet, Finset.mem_insert] at hy
            rcases hy with rfl | h
            · exact orbSet_star_mem N
            · exact orbSet_hexB_closed N hN hB y h
          · intro y hyB
            simp only [refutHexBSet, Finset.mem_insert]
            by_cases hy : y = 265
            · exact Or.inl hy
            rcases suborbit_partition y hy with h | h | h | h
            · exact absurd ⟨y, hyB, h⟩ hM
            · exact absurd ⟨y, hyB, h⟩ hP
            · exact absurd ⟨y, hyB, h⟩ hA
            · exact Or.inr h
        · -- no suborbit is touched: contradiction with the moved element
          exfalso
          have hz265 : (m0 : J1).1 265 ≠ 265 := hm0
          rcases suborbit_partition _ hz265 with h | h | h | h
          · exact hM ⟨_, hz, h⟩
          · exact hP ⟨_, hz, h⟩
          · exact hA ⟨_, hz, h⟩
          · exact hB ⟨_, hz, h⟩

end Transitivity

/-! ## From the orbit set to transitivity -/

theorem exists_moved_of_ne_bot (N : Subgroup J1) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 266, (n : J1).1 p ≠ p := by
  by_contra h
  push Not at h
  apply hbot
  rw [eq_bot_iff]
  intro n hn
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro p
  simpa using h n hn p

/-- A nontrivial normal subgroup moves `*`. -/
theorem moved_star (N : Subgroup J1) (hN : N.Normal) (hbot : N ≠ ⊥) :
    ∃ m ∈ N, (m : J1).1 265 ≠ 265 := by
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  set g := Word.toJ1 (levelOneWord p) with hg
  have hg265 : g.1 (265 : Fin 266) = p := by
    simpa [hg] using levelOneWord_maps_star_all p
  refine ⟨g⁻¹ * n * g, by simpa [mul_assoc] using hN.conj_mem n hnN g⁻¹, ?_⟩
  change (g.1⁻¹ * n.1 * g.1) 265 ≠ 265
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg265]
  intro h
  apply hp
  have := congrArg g.1 h
  rwa [perm_apply_inv_self, hg265] at this

theorem normal_orbit_star_eq_univ (N : Subgroup J1) (hN : N.Normal)
    (hbot : N ≠ ⊥) :
    MulAction.orbit N (265 : Fin 266) = Set.univ := by
  have hall := orbSet_eq_univ_of_moved N hN (moved_star N hN hbot)
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := hall x
    exact ⟨⟨m, hmN⟩, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

theorem card_normal_eq_266_mul_stab (N : Subgroup J1)
    (horbit : MulAction.orbit N (265 : Fin 266) = Set.univ) :
    Nat.card N = 266 * Nat.card (MulAction.stabilizer N (265 : Fin 266)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N (265 : Fin 266)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer N (265 : Fin 266))]
  simp

/-- The stabilizer of `*` inside `N` matches `N` viewed inside `StabLast`. -/
def stabInNEquiv (N : Subgroup J1) :
    MulAction.stabilizer N (265 : Fin 266) ≃* (N.subgroupOf StabLast) where
  toFun g :=
    ⟨⟨g.1.1, by
      rw [StabLast, MulAction.mem_stabilizer_iff]
      have hg := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def] using hg⟩,
    Subgroup.mem_subgroupOf.mpr g.1.2⟩
  invFun g :=
    ⟨⟨g.1.1, Subgroup.mem_subgroupOf.mp g.2⟩, by
      rw [MulAction.mem_stabilizer_iff]
      have hg := MulAction.mem_stabilizer_iff.mp g.1.2
      simpa [Subgroup.smul_def] using hg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem card_stabInN_eq (N : Subgroup J1) :
    Nat.card (MulAction.stabilizer N (265 : Fin 266)) =
      Nat.card (N.subgroupOf StabLast) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_star (N : Subgroup J1)
    (hb : N.subgroupOf StabLast = ⊥)
    {m : J1} (hmN : m ∈ N) (hfix : m.1 265 = 265) : m = 1 := by
  have hmS : m ∈ StabLast := by
    rw [StabLast, MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : StabLast) ∈ N.subgroupOf StabLast :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

theorem orderOf_conj_eq (s x : J1) : orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

/--
A regular normal subgroup of order `266` is impossible: it would have
exactly `18` elements of order 19 (the unique Sylow 19-subgroup), but the
image of that element set on the vertices is a nonempty union of
suborbits, whose size is never `18`.
-/
theorem regular_case_absurd (N : Subgroup J1) (hN : N.Normal)
    (hb : N.subgroupOf StabLast = ⊥) (hcard : Nat.card N = 266) : False := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hF : Fintype.card N = 266 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  -- Cauchy: an element of order 19
  obtain ⟨z0, hz0⟩ :=
    exists_prime_orderOf_dvd_card (G := N) 19 (by rw [hF]; norm_num)
  -- the set of order-19 elements
  set K := Finset.univ.filter (fun n : N => orderOf n = 19) with hK
  have hz0K : z0 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz0⟩
  -- `|N| = 266` forces a unique Sylow 19-subgroup
  obtain ⟨P0, hP0⟩ : ∃ P0 : Sylow 19 N, ∀ Q : Sylow 19 N, Q = P0 := by
    have hmod := card_sylow_modEq_one 19 N
    have hmod' : Nat.card (Sylow 19 N) % 19 = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have hdvd : Nat.card (Sylow 19 N) ∣ 266 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 19 N))
      refine (P.card_dvd_index).trans ?_
      exact Dvd.intro_left _ (by rw [P.1.card_mul_index, hcard])
    have hle : Nat.card (Sylow 19 N) ≤ 266 := Nat.le_of_dvd (by norm_num) hdvd
    have hforce : ∀ k < 267, k ∣ 266 → k % 19 = 1 → k = 1 := by decide
    have hn19 : Nat.card (Sylow 19 N) = 1 :=
      hforce _ (Nat.lt_succ_of_le hle) hdvd hmod'
    rw [Nat.card_eq_one_iff_exists] at hn19
    exact hn19
  -- every order-19 element lies in the unique Sylow subgroup
  have hmemP0 : ∀ n : N, orderOf n = 19 → n ∈ P0.1 := by
    intro n hn
    have hz : IsPGroup 19 (Subgroup.zpowers n) := by
      apply IsPGroup.of_card
      rw [Nat.card_zpowers, hn, pow_one]
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    rw [hP0 Q] at hQ
    exact hQ (Subgroup.mem_zpowers n)
  -- the Sylow subgroup has exactly 19 elements
  have hcardP0 : Nat.card P0.1 = 19 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P0.2
    have hdvdP : Nat.card P0.1 ∣ 266 := by
      rw [← hcard]
      exact Subgroup.card_subgroup_dvd_card P0.1
    have hz0P : z0 ∈ P0.1 := hmemP0 z0 hz0
    have h19dvd : 19 ∣ Nat.card P0.1 := by
      have : orderOf (⟨z0, hz0P⟩ : P0.1) = 19 := by
        exact (orderOf_injective P0.1.subtype P0.1.subtype_injective
          (⟨z0, hz0P⟩ : P0.1)).symm.trans hz0
      simpa only [this] using
        (orderOf_dvd_natCard (⟨z0, hz0P⟩ : P0.1))
    rw [hn] at hdvdP h19dvd ⊢
    have hn1 : 1 ≤ n := by
      by_contra h0
      push Not at h0
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero] at h19dvd
      exact absurd (Nat.le_of_dvd one_pos h19dvd) (by norm_num)
    have hn2 : n < 2 := by
      by_contra hgt
      push Not at hgt
      have h361 : (361 : ℕ) ∣ 19 ^ n := by
        have : (19 : ℕ) ^ 2 ∣ 19 ^ n := Nat.pow_dvd_pow _ hgt
        simpa using this
      have := h361.trans hdvdP
      norm_num at this
    have hn_eq : n = 1 := by omega
    rw [hn_eq, pow_one]
  -- exactly 18 elements of order 19
  have hKcard : K.card = 18 := by
    haveI : Fintype P0.1 := Fintype.ofFinite _
    set KP := Finset.univ.filter (fun n : N => n ∈ P0.1) with hKP
    have hone : (1 : N) ∈ KP := by
      rw [hKP, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, P0.1.one_mem⟩
    have hKeq : K = KP.erase 1 := by
      ext n
      rw [hK, hKP, Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
      constructor
      · intro ⟨_, hn⟩
        refine ⟨?_, Finset.mem_univ _, hmemP0 n hn⟩
        intro h1
        rw [h1, orderOf_one] at hn
        norm_num at hn
      · intro ⟨hne, _, hmem⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        have horder : orderOf (⟨n, hmem⟩ : P0.1) = orderOf n :=
          (orderOf_injective P0.1.subtype P0.1.subtype_injective
            (⟨n, hmem⟩ : P0.1)).symm
        have hdvd19 : orderOf (⟨n, hmem⟩ : P0.1) ∣ 19 := by
          simpa only [hcardP0] using
            (orderOf_dvd_natCard (⟨n, hmem⟩ : P0.1))
        rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd19) with h | h
        · exfalso
          rw [horder, orderOf_eq_one_iff] at h
          exact hne h
        · rw [← horder, h]
    have hKPcard : KP.card = 19 := by
      have : KP.card = Nat.card P0.1 := by
        rw [Nat.card_eq_fintype_card]
        rw [hKP]
        exact (Fintype.card_subtype _).symm
      rw [this, hcardP0]
    rw [hKeq, Finset.card_erase_of_mem hone, hKPcard]
  -- the vertex map n ↦ n · * is injective on N
  have hphi_inj : ∀ n m : N, n.1.1 265 = m.1.1 265 → n = m := by
    intro n m h
    have hmem : (m.1⁻¹ * n.1) ∈ N := N.mul_mem (N.inv_mem m.2) n.2
    have hfix : (m.1⁻¹ * n.1).1 265 = 265 := by
      change (m.1.1⁻¹ * n.1.1) 265 = 265
      rw [Equiv.Perm.mul_apply, h, perm_inv_apply_self]
    have := eq_one_of_fixes_star N hb hmem hfix
    have hmn : m.1⁻¹ * n.1 = 1 := this
    have : n.1 = m.1 := by
      rw [← one_mul n.1, ← mul_inv_cancel m.1, mul_assoc, hmn, mul_one]
    exact Subtype.ext this
  -- order-19 elements move *
  have hK_moves : ∀ n : N, n ∈ K → n.1.1 265 ≠ 265 := by
    intro n hn h
    have h1 : n.1 = 1 := eq_one_of_fixes_star N hb n.2 h
    have : orderOf n = 19 := (Finset.mem_filter.mp hn).2
    have hn1 : n = 1 := Subtype.ext h1
    rw [hn1, orderOf_one] at this
    norm_num at this
  -- conjugation by a stabilizer element permutes K compatibly
  have hconj : ∀ (s : J1), s.1 265 = 265 → ∀ n : N, n ∈ K →
      ∃ m : N, m ∈ K ∧ m.1.1 265 = s.1 (n.1.1 265) := by
    intro s hs n hn
    have hmem : s * n.1 * s⁻¹ ∈ N := hN.conj_mem n.1 n.2 s
    refine ⟨⟨s * n.1 * s⁻¹, hmem⟩, ?_, ?_⟩
    · rw [hK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have horder : orderOf (⟨s * n.1 * s⁻¹, hmem⟩ : N) =
          orderOf (s * n.1 * s⁻¹) :=
        (orderOf_injective N.subtype N.subtype_injective _).symm
      have horder' : orderOf (n : N) = orderOf n.1 :=
        (orderOf_injective N.subtype N.subtype_injective _).symm
      rw [horder, orderOf_conj_eq]
      rw [← horder']
      exact (Finset.mem_filter.mp hn).2
    · change (s.1 * n.1.1 * s.1⁻¹) 265 = s.1 (n.1.1 265)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      congr 2
      conv_lhs => rw [← hs]
      exact perm_inv_apply_self _ _
  -- the image of K on the vertices
  set Kimg := K.image (fun n : N => n.1.1 265) with hKimg
  have hcard_eq : Kimg.card = 18 := by
    rw [hKimg]
    rw [Finset.card_image_of_injOn (fun n _ m _ h => hphi_inj n m h)]
    exact hKcard
  -- closure under the four suborbit stabilizer witnesses
  have hclose : ∀ (sub : Finset (Fin 266))
      (hwit : ∀ p q : Fin 266, p ∈ sub → q ∈ sub →
        ∃ s : J1, s.1 265 = 265 ∧ s.1 p = q),
      ∀ x ∈ Kimg, x ∈ sub → ∀ y ∈ sub, y ∈ Kimg := by
    intro sub hwit x hx hxs y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs265, hsx⟩ := hwit x y hxs hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs265 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  -- Kimg avoids *
  have hKimg265 : (265 : Fin 266) ∉ Kimg := by
    intro h
    obtain ⟨n, hnK, hn⟩ := Finset.mem_image.mp h
    exact hK_moves n hnK hn
  have hz0img : z0.1.1 265 ∈ Kimg := by
    rw [hKimg]
    exact Finset.mem_image_of_mem _ hz0K
  -- the big suborbits are too large
  have hHexA : ¬ ∃ x ∈ Kimg, x ∈ subHexA := by
    rintro ⟨x, hx, hxs⟩
    have hsub : subHexA ⊆ Kimg := fun y hy =>
      hclose subHexA stab_hexA_witness x hx hxs y hy
    have := Finset.card_le_card hsub
    rw [hcard_eq] at this
    have hA : subHexA.card = 110 := by decide
    omega
  have hHexB : ¬ ∃ x ∈ Kimg, x ∈ subHexB := by
    rintro ⟨x, hx, hxs⟩
    have hsub : subHexB ⊆ Kimg := fun y hy =>
      hclose subHexB stab_hexB_witness x hx hxs y hy
    have := Finset.card_le_card hsub
    rw [hcard_eq] at this
    have hB : subHexB.card = 132 := by decide
    omega
  -- so the image lies in the two small suborbits
  have hsmall : ∀ x ∈ Kimg, x ∈ subMatch ∨ x ∈ subPoint := by
    intro x hx
    have hx265 : x ≠ 265 := fun h => hKimg265 (h ▸ hx)
    rcases suborbit_partition x hx265 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨x, hx, h⟩ hHexA
    · exact absurd ⟨x, hx, h⟩ hHexB
  by_cases hM : ∃ x ∈ Kimg, x ∈ subMatch
  · by_cases hP : ∃ x ∈ Kimg, x ∈ subPoint
    · -- both small suborbits: |Kimg| = 23
      have heq : Kimg = subMatch ∪ subPoint := by
        apply Finset.Subset.antisymm
        · intro x hx
          rcases hsmall x hx with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
        · intro y hy
          rcases Finset.mem_union.mp hy with h | h
          · obtain ⟨x, hx, hxs⟩ := hM
            exact hclose subMatch stab_match_witness x hx hxs y h
          · obtain ⟨x, hx, hxs⟩ := hP
            exact hclose subPoint stab_point_witness x hx hxs y h
      have : (subMatch ∪ subPoint).card = 23 := by decide
      rw [heq, this] at hcard_eq
      omega
    · -- matching only: |Kimg| = 11
      have heq : Kimg = subMatch := by
        apply Finset.Subset.antisymm
        · intro x hx
          rcases hsmall x hx with h | h
          · exact h
          · exact absurd ⟨x, hx, h⟩ hP
        · intro y hy
          obtain ⟨x, hx, hxs⟩ := hM
          exact hclose subMatch stab_match_witness x hx hxs y hy
      have : subMatch.card = 11 := by decide
      rw [heq, this] at hcard_eq
      omega
  · by_cases hP : ∃ x ∈ Kimg, x ∈ subPoint
    · -- points only: |Kimg| = 12
      have heq : Kimg = subPoint := by
        apply Finset.Subset.antisymm
        · intro x hx
          rcases hsmall x hx with h | h
          · exact absurd ⟨x, hx, h⟩ hM
          · exact h
        · intro y hy
          obtain ⟨x, hx, hxs⟩ := hP
          exact hclose subPoint stab_point_witness x hx hxs y hy
      have : subPoint.card = 12 := by decide
      rw [heq, this] at hcard_eq
      omega
    · -- neither: contradicts the image of z0
      rcases hsmall _ hz0img with h | h
      · exact hM ⟨_, hz0img, h⟩
      · exact hP ⟨_, hz0img, h⟩

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup J1) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have horbit := normal_orbit_star_eq_univ N hN hbot
  have hcardN := card_normal_eq_266_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  haveI : IsSimpleGroup StabLast := isSimpleGroup_stabLast
  have hnormal : (N.subgroupOf StabLast).Normal := hN.subgroupOf StabLast
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcard266 : Nat.card N = 266 := by
      rw [hcardN, hb, Subgroup.card_bot]
    exact regular_case_absurd N hN hb hcard266
  · have hcardS : Nat.card (N.subgroupOf StabLast) = 660 := by
      rw [ht, Subgroup.card_top]
      exact card_stabLast
    have hcard : Nat.card N = Nat.card J1 := by
      rw [hcardN, hcardS, J1Cardinality.card_J1]
    exact Subgroup.eq_top_of_card_eq N hcard

theorem nontrivial_J1 : Nontrivial J1 := by
  refine ⟨⟨⟨j1a, j1a_mem_J1Subgroup⟩, 1, ?_⟩⟩
  intro h
  exact J1FamilyHom.j1a_ne_one (by simpa using congrArg Subtype.val h)

/-- The Janko group `J1` is simple. -/
theorem simple_J1 : IsSimpleGroup J1 :=
  { toNontrivial := nontrivial_J1
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end J1Simplicity
end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.StabDescent

/-!
# The order of `G2(4)`

The level-0 words witness transitivity on all 416 points, so the
orbit-stabilizer theorem together with the exact stabilizer count
`card_GStab = 604800` gives

  `|G2(4)| = 416 * 604800 = 251596800`.
-/

namespace Sporadic
namespace G24Cardinality

open G24Words G24Descent

/-- Each generator letter evaluates into the subgroup. -/
theorem gen_mem (g : Gen) : g.toPerm ∈ G24Group.G24Subgroup := by
  cases g with
  | a => exact G24Group.g24a_mem
  | aInv => exact inv_mem G24Group.g24a_mem
  | b => exact G24Group.g24b_mem
  | bInv => exact inv_mem G24Group.g24b_mem
  | c => exact G24Group.g24c_mem
  | cInv => exact inv_mem G24Group.g24c_mem
  | d => exact G24Group.g24d_mem
  | dInv => exact inv_mem G24Group.g24d_mem
  | e => exact G24Group.g24e_mem
  | eInv => exact inv_mem G24Group.g24e_mem

/-- Word evaluations are members. -/
theorem eval_mem (w : Word) : Word.eval w ∈ G24Group.G24Subgroup := by
  induction w with
  | nil => exact one_mem _
  | cons g rest ih =>
      rw [Word.eval_cons]
      exact mul_mem ih (gen_mem g)

/-! ## Transitivity on the 416 points -/

theorem first_orbit_witness (x : Fin 416) :
    ∃ g : G24T, g.1 (415 : Fin 416) = x :=
  ⟨⟨Word.eval (G24Chain.levelZeroWord x), eval_mem _⟩,
    G24Chain.levelZeroWord_cert x⟩

theorem orbit_inf_eq_univ :
    MulAction.orbit G24T (415 : Fin 416) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_inf_ncard :
    (MulAction.orbit G24T (415 : Fin 416)).ncard = 416 := by
  rw [orbit_inf_eq_univ, Set.ncard_univ]
  simp

/-! ## The order -/

theorem card_G24_eq_first :
    Nat.card G24T = 416 * Nat.card GStab := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G24T
      (415 : Fin 416)]
  rw [Set.fintypeCard_eq_ncard, orbit_inf_ncard]
  rw [← Nat.card_eq_fintype_card (α := GStab)]

/-- The order of the generated subgroup: `|G2(4)| = 251596800`. -/
theorem card_G24 : Nat.card G24T = 251596800 := by
  rw [card_G24_eq_first, card_GStab]

end G24Cardinality
end Sporadic

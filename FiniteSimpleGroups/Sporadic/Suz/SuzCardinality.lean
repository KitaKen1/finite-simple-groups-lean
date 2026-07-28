/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.SuzDescent

/-!
# The order of `Suz`

The level-0 words witness transitivity on all 1782 points, so the
orbit-stabilizer theorem together with the exact stabilizer count
gives `|Suz| = 1782 * 251596800 = 448345497600`.
-/

namespace Sporadic
namespace SuzCardinality

open SuzWords SuzGroup SuzDescent

/-- Each generator letter evaluates into the subgroup. -/
theorem gen_mem (g : SuzGen) : g.toPerm ∈ SuzSubgroup := by
  cases g with
  | a => exact suza_mem
  | aInv => exact inv_mem suza_mem
  | b => exact suzb_mem
  | bInv => exact inv_mem suzb_mem
  | c => exact suzc_mem
  | cInv => exact inv_mem suzc_mem
  | d => exact suzd_mem
  | dInv => exact inv_mem suzd_mem
  | e => exact suze_mem
  | eInv => exact inv_mem suze_mem
  | f => exact suzf_mem
  | fInv => exact inv_mem suzf_mem

/-- Word evaluations are members. -/
theorem eval_mem (w : Word) : Word.eval w ∈ SuzSubgroup := by
  induction w with
  | nil => exact one_mem _
  | cons g rest ih =>
      rw [Word.eval_cons]
      exact mul_mem (gen_mem g) ih

/-! ## Transitivity on the 1782 points -/

theorem first_orbit_witness (x : Fin 1782) :
    ∃ g : SuzT, g.1 (0 : Fin 1782) = x := by
  refine ⟨⟨Word.eval (SuzChain.levelZeroWord x), eval_mem _⟩, ?_⟩
  have h := SuzChain.levelZeroWord_cert x
  have hx : (⟨x.val + 0, by omega⟩ : Fin 1782) = x :=
    Fin.ext (show x.val + 0 = x.val by omega)
  rw [hx] at h
  exact h

theorem orbit_zero_eq_univ :
    MulAction.orbit SuzT (0 : Fin 1782) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_zero_ncard :
    (MulAction.orbit SuzT (0 : Fin 1782)).ncard = 1782 := by
  rw [orbit_zero_eq_univ, Set.ncard_univ]
  simp

/-! ## The order -/

theorem card_Suz_eq_first :
    Nat.card SuzT = 1782 * Nat.card SStab := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group SuzT
      (0 : Fin 1782)]
  rw [Set.fintypeCard_eq_ncard, orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := SStab)]

/-- The order of the Suzuki subgroup: `|Suz| = 448345497600`. -/
theorem card_Suz : Nat.card SuzT = 448345497600 := by
  rw [card_Suz_eq_first, card_SStab]

end SuzCardinality
end Sporadic

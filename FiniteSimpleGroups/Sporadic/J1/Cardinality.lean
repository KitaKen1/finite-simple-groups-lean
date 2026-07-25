/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.J1.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.J1.Certificates.FinalStabilizer

/-!
# Cardinality proof workspace

The route is a verified stabilizer-chain certificate proving
`Nat.card Sporadic.J1 = 175560` along the base `*(265), 0, 1` with orbit
sizes `266, 11, 10` and a final stabilizer of order exactly `6`:

* the six `tailWordList` words give six distinct final-stabilizer
  elements (lower bound), and
* forced propagation shows every permutation preserving the three committed
  relations and fixing the base is one of the six listed completions (upper
  bound).  Every generated group element preserves those relations, so no
  parity certificate is needed.
-/

-- Membership tests against the 266-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic

namespace J1Cardinality

open J1Certificates J1Certificates.ChainOrbits J1Certificates.Graph
open J1Certificates.StabilizerChain J1Certificates.FinalStabilizer

/-- Stabilizer of the first base point `*` in the 266-vertex action. -/
abbrev StabStar : Type :=
  MulAction.stabilizer J1 (265 : Fin 266)

/-- Stabilizer of the first two base points `*,0`. -/
abbrev Stab0 : Type :=
  MulAction.stabilizer StabStar (0 : Fin 266)

/-- Stabilizer of all three base points `*,0,1`. -/
abbrev StabBase : Type :=
  MulAction.stabilizer Stab0 (1 : Fin 266)

/-- The first orbit-stabilizer step: `|J1| = 266 * |StabStar|`. -/
theorem card_J1_eq_first_orbit_mul_stabilizer :
    Nat.card J1 = 266 * Nat.card StabStar := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group J1 (265 : Fin 266)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.orbit_star_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabStar)]

/-- The second orbit-stabilizer step: `|StabStar| = 11 * |Stab0|`. -/
theorem card_stabStar_eq_second_orbit_mul_stabilizer :
    Nat.card StabStar = 11 * Nat.card Stab0 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group StabStar (0 : Fin 266)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab_orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab0)]

/-- The third orbit-stabilizer step: `|Stab0| = 10 * |StabBase|`. -/
theorem card_stab0_eq_third_orbit_mul_stabilizer :
    Nat.card Stab0 = 10 * Nat.card StabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab0 (1 : Fin 266)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab0_orbit_one_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabBase)]

/--
The verified stabilizer-chain data reduces the cardinality theorem to the
final stabilizer certificate.
-/
theorem card_J1_eq_target_mul_final_stabilizer :
    Nat.card J1 = 29260 * Nat.card StabBase := by
  rw [card_J1_eq_first_orbit_mul_stabilizer,
    card_stabStar_eq_second_orbit_mul_stabilizer,
    card_stab0_eq_third_orbit_mul_stabilizer]
  ring

/-! ## The final stabilizer, bounded above by the six listed completions -/

/-- Elements of the final stabilizer fix the base point `*`. -/
theorem stabBase_fixes_star (g : StabBase) : g.1.1.1.1 265 = 265 := by
  have hmem : g.1.1.1 ∈ MulAction.stabilizer J1 (265 : Fin 266) := g.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (265 : Fin 266) = 265
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `0`. -/
theorem stabBase_fixes_zero (g : StabBase) : g.1.1.1.1 0 = 0 := by
  have hmem : g.1.1 ∈ MulAction.stabilizer StabStar (0 : Fin 266) := g.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (0 : Fin 266) = 0
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `1`. -/
theorem stabBase_fixes_one (g : StabBase) : g.1.1.1.1 1 = 1 := by
  have hmem : g.1 ∈ MulAction.stabilizer Stab0 (1 : Fin 266) := g.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (1 : Fin 266) = 1
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- The six permutations allowed in the final stabilizer. -/
def tailPerms : Finset Perm266 :=
  {tailComp0, tailComp1, tailComp2, tailComp3, tailComp4, tailComp5}

theorem tailPerms_card_le : tailPerms.card ≤ 6 := by
  rw [tailPerms]
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  rw [Finset.card_singleton]

/-- Forced propagation: a final-stabilizer element is one of the six
listed completions. -/
theorem stabBase_toPerm_mem (g : StabBase) : g.1.1.1.1 ∈ tailPerms := by
  have h := fixed_base_cases g.1.1.1.1
    (J1_preserves_nbrs g.1.1.1) (J1_preserves_nbrs2 g.1.1.1)
    (J1_preserves_nbrs4 g.1.1.1)
    (stabBase_fixes_star g) (stabBase_fixes_zero g) (stabBase_fixes_one g)
  rcases h with h | h | h | h | h | h <;> rw [h] <;>
    simp [tailPerms, Finset.mem_insert]

/-- Taking the underlying permutation of a final-stabilizer element is
injective. -/
theorem stabBase_toPerm_injective :
    Function.Injective (fun g : StabBase => g.1.1.1.1) := by
  intro g h hgh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hgh

/-- The final stabilizer has at most 6 elements. -/
theorem card_stabBase_le : Nat.card StabBase ≤ 6 := by
  classical
  haveI : Fintype StabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have himg : Finset.univ.image (fun g : StabBase => g.1.1.1.1) ⊆ tailPerms := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact stabBase_toPerm_mem g
  calc Fintype.card StabBase
      = Finset.univ.card := Finset.card_univ.symm
    _ = (Finset.univ.image (fun g : StabBase => g.1.1.1.1)).card :=
        (Finset.card_image_of_injective _ stabBase_toPerm_injective).symm
    _ ≤ tailPerms.card := Finset.card_le_card himg
    _ ≤ 6 := tailPerms_card_le

/-! ## The final stabilizer, bounded below by the six tail words -/

/-- The list of 6 final-stabilizer elements built from the tail words. -/
noncomputable def tailList : List StabBase :=
  tailWordList.pmap
    (fun w hw =>
      (⟨⟨⟨Word.toJ1 w, by
            rw [MulAction.mem_stabilizer_iff]
            change (Word.eval w) (265 : Fin 266) = 265
            exact tailWordList_fixes_star w hw⟩, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (0 : Fin 266) = 0
          exact tailWordList_fixes_0 w hw⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (1 : Fin 266) = 1
        exact tailWordList_fixes_1 w hw⟩ : StabBase))
    (fun _ h => h)

theorem tailList_map_eval :
    tailList.map (fun g : StabBase => g.1.1.1.1) =
      tailWordList.map Word.eval := by
  rw [tailList, List.map_pmap]
  exact List.pmap_eq_map _

theorem tailList_nodup : tailList.Nodup := by
  have h := tailWordList_evals_nodup
  rw [← tailList_map_eval] at h
  exact h.of_map _

theorem tailList_length : tailList.length = 6 := by
  rw [tailList, List.length_pmap]
  exact tailWordList_length

/-- The final stabilizer has at least 6 elements. -/
theorem card_stabBase_ge : 6 ≤ Nat.card StabBase := by
  classical
  haveI : Fintype StabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 6 = tailList.length := tailList_length.symm
    _ ≤ Fintype.card StabBase := tailList_nodup.length_le_card

/-- The final stabilizer has order exactly six. -/
theorem final_stabilizer_card : Nat.card StabBase = 6 :=
  le_antisymm card_stabBase_le card_stabBase_ge

/-! ## The order of `J1` -/

/-- The verified stabilizer-chain certificate proves `|J1| = 175560`. -/
theorem card_J1 : Nat.card J1 = 175560 := by
  calc
    Nat.card J1 = 29260 * Nat.card StabBase :=
      card_J1_eq_target_mul_final_stabilizer
    _ = 29260 * 6 := by rw [final_stabilizer_card]
    _ = 175560 := by norm_num

/-- The order of the point stabilizer, `|StabStar| = 660 = |L2(11)|`. -/
theorem card_stabStar : Nat.card StabStar = 660 := by
  have h266 := card_J1_eq_first_orbit_mul_stabilizer
  rw [card_J1] at h266
  omega

end J1Cardinality

end Sporadic

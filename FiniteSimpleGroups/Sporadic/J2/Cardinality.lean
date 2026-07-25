/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.GeneratedSubgroup
import FiniteSimpleGroups.Sporadic.J2.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.J2.Certificates.FinalStabilizer

/-!
# Cardinality proof workspace

The route is a verified stabilizer-chain certificate proving
`Nat.card Sporadic.J2 = 604800` along the base `*(99), 0, 38` with orbit
sizes `100, 36, 42` and a final stabilizer of order exactly `4`:

* the four `tailWordList` words give four distinct final-stabilizer
  elements (lower bound), and
* forced propagation plus the parity certificate shows every even
  neighbour-preserving permutation fixing the base is one of the four
  listed completions (upper bound; the four odd completions are killed by
  `sign`, which cuts the graph's full automorphism group `J2:2` down to
  the even part).
-/

-- Membership tests against the 100-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic

namespace J2Cardinality

open J2Certificates J2Certificates.ChainOrbits J2Certificates.Graph
open J2Certificates.StabilizerChain J2Certificates.FinalStabilizer

/-- Stabilizer of the first base point `*` in the 100-vertex action. -/
abbrev Stab99 : Type :=
  MulAction.stabilizer J2 (99 : Fin 100)

/-- Stabilizer of the first two base points `*,0`. -/
abbrev Stab990 : Type :=
  MulAction.stabilizer Stab99 (0 : Fin 100)

/-- Stabilizer of all three base points `*,0,38`. -/
abbrev StabBase : Type :=
  MulAction.stabilizer Stab990 (38 : Fin 100)

/-- The first orbit-stabilizer step: `|J2| = 100 * |Stab99|`. -/
theorem card_J2_eq_first_orbit_mul_stabilizer :
    Nat.card J2 = 100 * Nat.card Stab99 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group J2 (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.orbit_star_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab99)]

/-- The second orbit-stabilizer step: `|Stab99| = 36 * |Stab990|`. -/
theorem card_stab99_eq_second_orbit_mul_stabilizer :
    Nat.card Stab99 = 36 * Nat.card Stab990 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab99 (0 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab99_orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab990)]

/-- The third orbit-stabilizer step: `|Stab990| = 42 * |StabBase|`. -/
theorem card_stab990_eq_third_orbit_mul_stabilizer :
    Nat.card Stab990 = 42 * Nat.card StabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab990 (38 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab990_orbit_38_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabBase)]

/--
The verified stabilizer-chain data reduces the cardinality theorem to the
final stabilizer certificate.
-/
theorem card_J2_eq_target_mul_final_stabilizer :
    Nat.card J2 = 151200 * Nat.card StabBase := by
  rw [card_J2_eq_first_orbit_mul_stabilizer,
    card_stab99_eq_second_orbit_mul_stabilizer,
    card_stab990_eq_third_orbit_mul_stabilizer]
  ring

/-! ## The final stabilizer, bounded above by the four listed completions -/

/-- Elements of the final stabilizer fix the base point `*`. -/
theorem stabBase_fixes_star (g : StabBase) : g.1.1.1.1 99 = 99 := by
  have hmem : g.1.1.1 ∈ MulAction.stabilizer J2 (99 : Fin 100) := g.1.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (99 : Fin 100) = 99
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `0`. -/
theorem stabBase_fixes_zero (g : StabBase) : g.1.1.1.1 0 = 0 := by
  have hmem : g.1.1 ∈ MulAction.stabilizer Stab99 (0 : Fin 100) := g.1.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (0 : Fin 100) = 0
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- Elements of the final stabilizer fix the base point `38`. -/
theorem stabBase_fixes_38 (g : StabBase) : g.1.1.1.1 38 = 38 := by
  have hmem : g.1 ∈ MulAction.stabilizer Stab990 (38 : Fin 100) := g.2
  have hfix := MulAction.mem_stabilizer_iff.mp hmem
  change g.1.1.1.1 (38 : Fin 100) = 38
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-- The four permutations allowed in the final stabilizer. -/
def tailPerms : Finset Perm100 :=
  {tailComp0, tailComp1, tailComp2, tailComp3}

theorem tailPerms_card_le : tailPerms.card ≤ 4 := by
  rw [tailPerms]
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  rw [Finset.card_singleton]

/-- Forced propagation: a final-stabilizer element is one of the four
listed completions. -/
theorem stabBase_toPerm_mem (g : StabBase) : g.1.1.1.1 ∈ tailPerms := by
  have h := fixed_base_cases g.1.1.1.1
    (J2_preserves_nbrs g.1.1.1) (J2_toPerm_sign g.1.1.1)
    (stabBase_fixes_star g) (stabBase_fixes_zero g) (stabBase_fixes_38 g)
  rcases h with h | h | h | h
  · rw [h]
    exact Finset.mem_insert_self _ _
  · rw [h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [h]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · rw [h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Taking the underlying permutation of a final-stabilizer element is
injective. -/
theorem stabBase_toPerm_injective :
    Function.Injective (fun g : StabBase => g.1.1.1.1) := by
  intro g h hgh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hgh

/-- The final stabilizer has at most 4 elements. -/
theorem card_stabBase_le : Nat.card StabBase ≤ 4 := by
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
    _ ≤ 4 := tailPerms_card_le

/-! ## The final stabilizer, bounded below by the four tail words -/

/-- The list of 4 final-stabilizer elements built from the tail words. -/
noncomputable def tailList : List StabBase :=
  tailWordList.pmap
    (fun w hw =>
      (⟨⟨⟨Word.toJ2 w, by
            rw [MulAction.mem_stabilizer_iff]
            change (Word.eval w) (99 : Fin 100) = 99
            exact tailWordList_fixes_99 w hw⟩, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (0 : Fin 100) = 0
          exact tailWordList_fixes_0 w hw⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (38 : Fin 100) = 38
        exact tailWordList_fixes_38 w hw⟩ : StabBase))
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

theorem tailList_length : tailList.length = 4 := by
  rw [tailList, List.length_pmap]
  exact tailWordList_length

/-- The final stabilizer has at least 4 elements. -/
theorem card_stabBase_ge : 4 ≤ Nat.card StabBase := by
  classical
  haveI : Fintype StabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 4 = tailList.length := tailList_length.symm
    _ ≤ Fintype.card StabBase := tailList_nodup.length_le_card

/-- The final stabilizer has order exactly four. -/
theorem final_stabilizer_card : Nat.card StabBase = 4 :=
  le_antisymm card_stabBase_le card_stabBase_ge

/-! ## The order of `J2` -/

/-- The verified stabilizer-chain certificate proves `|J2| = 604800`. -/
theorem card_J2 : Nat.card J2 = 604800 := by
  calc
    Nat.card J2 = 151200 * Nat.card StabBase :=
      card_J2_eq_target_mul_final_stabilizer
    _ = 151200 * 4 := by rw [final_stabilizer_card]
    _ = 604800 := by norm_num

/-- The order of the point stabilizer, `|Stab99| = 6048 = |U3(3)|`. -/
theorem card_stab99 : Nat.card Stab99 = 6048 := by
  have h100 := card_J2_eq_first_orbit_mul_stabilizer
  rw [card_J2] at h100
  omega

end J2Cardinality

end Sporadic

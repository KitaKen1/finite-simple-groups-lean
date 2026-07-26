/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.Certificates.ChainOrbits
import FiniteSimpleGroups.Sporadic.McL.Certificates.FinalStabilizer
import FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeAction

/-!
# Cardinality proof workspace

The route is a verified stabilizer-chain certificate proving
`Nat.card Sporadic.McL = 898128000` along the base `*(274), 0, 1, 6, 4`
with orbit sizes `275, 112, 30, 54, 9` and a final stabilizer of order
exactly `2`:

* the two `tailWordList` words give two distinct final-stabilizer
  elements (lower bound), and
* forced propagation shows that a neighbour-preserving permutation
  fixing the base is one of four completions; the two outer ones (in
  `McL:2 \\ McL`) are excluded by the edge-parity certificate — they
  act oddly on the 15400 edges, while every element of `McL` acts
  evenly because the five generators have order 3.
-/

-- Membership tests against the 275-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic

namespace McLCardinality

open McLCertificates McLCertificates.ChainOrbits McLCertificates.Graph
open McLCertificates.StabilizerChain McLCertificates.FinalStabilizer
open McLCertificates.EdgeParity

/-- Stabilizer of the first base point `*`. -/
abbrev Stab1 : Type :=
  MulAction.stabilizer McL (274 : Fin 275)

/-- Stabilizer of the base prefix `*, 0`. -/
abbrev Stab2' : Type := ChainOrbits.Stab2

/-- Stabilizer of the base prefix `*, 0, 1`. -/
abbrev Stab3' : Type := ChainOrbits.Stab3

/-- Stabilizer of the base prefix `*, 0, 1, 6`. -/
abbrev Stab4' : Type := ChainOrbits.Stab4

/-- Stabilizer of the full base. -/
abbrev StabBase : Type :=
  MulAction.stabilizer Stab4' (4 : Fin 275)

theorem card_McL_eq_first :
    Nat.card McL = 275 * Nat.card Stab1 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group McL
      (274 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.orbit_star_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab1)]

theorem card_stab1_eq :
    Nat.card Stab1 = 112 * Nat.card Stab2' := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab1
      (0 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab_star_orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab2')]

theorem card_stab2_eq :
    Nat.card Stab2' = 30 * Nat.card Stab3' := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab2'
      (1 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab2_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab3')]

theorem card_stab3_eq :
    Nat.card Stab3' = 54 * Nat.card Stab4' := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab3'
      (6 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab3_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab4')]

theorem card_stab4_eq :
    Nat.card Stab4' = 9 * Nat.card StabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab4'
      (4 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, ChainOrbits.stab4_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabBase)]

theorem card_McL_eq_target_mul_final :
    Nat.card McL = 449064000 * Nat.card StabBase := by
  rw [card_McL_eq_first, card_stab1_eq, card_stab2_eq, card_stab3_eq,
    card_stab4_eq]
  ring

/-! ## The final stabilizer, bounded above by the two listed elements -/

/-- The underlying `McL` element of a final-stabilizer element. -/
def toMcL (g : StabBase) : McL := g.1.1.1.1.1

theorem stabBase_fixes (g : StabBase) :
    (toMcL g).1 274 = 274 ∧ (toMcL g).1 0 = 0 ∧ (toMcL g).1 1 = 1 ∧
      (toMcL g).1 6 = 6 ∧ (toMcL g).1 4 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  · have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  · have h := MulAction.mem_stabilizer_iff.mp g.1.1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  · have h := MulAction.mem_stabilizer_iff.mp g.1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  · have h := MulAction.mem_stabilizer_iff.mp g.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h

/-- The two permutations allowed in the final stabilizer. -/
def tailPerms : Finset Perm275 :=
  {tailComp0, tailComp1}

theorem tailPerms_card_le : tailPerms.card ≤ 2 := by
  rw [tailPerms]
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  rw [Finset.card_singleton]

/-- Forced propagation plus the edge-parity kill: a final-stabilizer
element is one of the two listed completions. -/
theorem stabBase_toPerm_mem (g : StabBase) : (toMcL g).1 ∈ tailPerms := by
  obtain ⟨h274, h0, h1, h6, h4⟩ := stabBase_fixes g
  have h := fixed_base_cases (toMcL g).1
    (McL_preserves_nbrs (toMcL g))
    (mem_ne_outer0 (toMcL g)) (mem_ne_outer1 (toMcL g))
    h274 h0 h1 h6 h4
  rcases h with h | h
  · rw [h]
    exact Finset.mem_insert_self _ _
  · rw [h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem stabBase_toPerm_injective :
    Function.Injective (fun g : StabBase => (toMcL g).1) := by
  intro g h hgh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hgh

/-- The final stabilizer has at most 2 elements. -/
theorem card_stabBase_le : Nat.card StabBase ≤ 2 := by
  classical
  haveI : Fintype StabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have himg : Finset.univ.image (fun g : StabBase => (toMcL g).1) ⊆
      tailPerms := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact stabBase_toPerm_mem g
  calc Fintype.card StabBase
      = Finset.univ.card := Finset.card_univ.symm
    _ = (Finset.univ.image (fun g : StabBase => (toMcL g).1)).card :=
        (Finset.card_image_of_injective _ stabBase_toPerm_injective).symm
    _ ≤ tailPerms.card := Finset.card_le_card himg
    _ ≤ 2 := tailPerms_card_le

/-! ## The final stabilizer, bounded below by the two tail words -/

/-- The list of 2 final-stabilizer elements built from the tail words. -/
noncomputable def tailList : List StabBase :=
  tailWordList.pmap
    (fun w hw =>
      (⟨⟨⟨⟨⟨Word.toMcL w, by
                rw [MulAction.mem_stabilizer_iff]
                change (Word.eval w) (274 : Fin 275) = 274
                exact (tailWordList_fixes_base w hw).1⟩, by
              rw [MulAction.mem_stabilizer_iff]
              change (Word.eval w) (0 : Fin 275) = 0
              exact (tailWordList_fixes_base w hw).2.1⟩, by
            rw [MulAction.mem_stabilizer_iff]
            change (Word.eval w) (1 : Fin 275) = 1
            exact (tailWordList_fixes_base w hw).2.2.1⟩, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) (6 : Fin 275) = 6
          exact (tailWordList_fixes_base w hw).2.2.2.1⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) (4 : Fin 275) = 4
        exact (tailWordList_fixes_base w hw).2.2.2.2⟩ : StabBase))
    (fun _ h => h)

theorem tailList_map_eval :
    tailList.map (fun g : StabBase => (toMcL g).1) =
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
theorem card_stabBase_ge : 2 ≤ Nat.card StabBase := by
  classical
  haveI : Fintype StabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 2 = tailList.length := tailList_length.symm
    _ ≤ Fintype.card StabBase := tailList_nodup.length_le_card

/-- The final stabilizer has order exactly two. -/
theorem final_stabilizer_card : Nat.card StabBase = 2 :=
  le_antisymm card_stabBase_le card_stabBase_ge

/-! ## The order of `McL` -/

/-- The verified stabilizer-chain certificate proves
`|McL| = 898128000`. -/
theorem card_McL : Nat.card McL = 898128000 := by
  calc
    Nat.card McL = 449064000 * Nat.card StabBase :=
      card_McL_eq_target_mul_final
    _ = 449064000 * 2 := by rw [final_stabilizer_card]
    _ = 898128000 := by norm_num

/-- The order of the point stabilizer,
`|Stab1| = 3265920 = |U4(3)|`. -/
theorem card_stab_star : Nat.card Stab1 = 3265920 := by
  have h := card_McL_eq_first
  rw [card_McL] at h
  omega

end McLCardinality

end Sporadic

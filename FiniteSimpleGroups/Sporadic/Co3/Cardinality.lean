/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Co3.ChainOrbits

/-!
# The order of Co3

The verified stabilizer chain along `inf, 274, 0, 1, 6, 4` has orbit
sizes `276, 275, 112, 30, 54, 9`, and the final stabilizer has order
exactly 4: the residual certificate pins a base-fixing member to one of
the four completions (identity, lifted involution, and the two lifted
outer completions), and all four belong to Co3 -- the outer completion
through its kernel-checked 1027-letter word.  Hence

`|Co3| = 276 * 275 * 112 * 30 * 54 * 9 * 4 = 495766656000`.
-/

set_option maxRecDepth 400000

namespace Sporadic
namespace Co3Cardinality

open Co3Perm Co3Desc Co3Group Co3Tail Co3Restrict Co3Chain
open McLCertificates McLCertificates.Graph

/-- Stabilizer of the full base. -/
abbrev CStabBase : Type :=
  MulAction.stabilizer CStab5 (i4 : Fin 276)

theorem card_co3_eq_first :
    Nat.card Co3 = 276 * Nat.card CStab1 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Co3
      (inf : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, orbit_inf_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStab1)]

theorem card_stab1_eq :
    Nat.card CStab1 = 275 * Nat.card CStab2 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group CStab1
      (i274 : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, stab1_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStab2)]

theorem card_stab2_eq :
    Nat.card CStab2 = 112 * Nat.card CStab3 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group CStab2
      (i0 : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, stab2_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStab3)]

theorem card_stab3_eq :
    Nat.card CStab3 = 30 * Nat.card CStab4 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group CStab3
      (i1 : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, stab3_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStab4)]

theorem card_stab4_eq :
    Nat.card CStab4 = 54 * Nat.card CStab5 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group CStab4
      (i6 : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, stab4_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStab5)]

theorem card_stab5_eq :
    Nat.card CStab5 = 9 * Nat.card CStabBase := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group CStab5
      (i4 : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, stab5_orbit_ncard]
  rw [← Nat.card_eq_fintype_card (α := CStabBase)]

theorem card_co3_eq_target_mul_final :
    Nat.card Co3 = 123941664000 * Nat.card CStabBase := by
  rw [card_co3_eq_first, card_stab1_eq, card_stab2_eq, card_stab3_eq,
    card_stab4_eq, card_stab5_eq]
  ring

/-! ## The final stabilizer, bounded above by the four completions -/

/-- The underlying 276-point permutation of a final-stabilizer
element. -/
def toPerm (g : CStabBase) : Equiv.Perm (Fin 276) :=
  g.1.1.1.1.1.1.1

theorem toPerm_mem (g : CStabBase) : toPerm g ∈ Co3Subgroup :=
  g.1.1.1.1.1.1.2

theorem stabBase_fixes (g : CStabBase) :
    toPerm g inf = inf ∧ toPerm g i274 = i274 ∧ toPerm g i0 = i0 ∧
      toPerm g i1 = i1 ∧ toPerm g i6 = i6 ∧ toPerm g i4 = i4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.1.1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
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

/-- The lifted inner involution. -/
noncomputable def tC : Equiv.Perm (Fin 276) :=
  liftHom McLCertificates.EdgeParity.tailPerm1

/-- The four permutations allowed in the final stabilizer. -/
noncomputable def tailPerms4 : Finset (Equiv.Perm (Fin 276)) :=
  {1, tC, tauC, tauC⁻¹}

theorem tailPerms4_card_le : tailPerms4.card ≤ 4 := by
  rw [tailPerms4]
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  rw [Finset.card_singleton]

/-- The residual certificate: a final-stabilizer element is one of the
four completions. -/
theorem stabBase_toPerm_mem (g : CStabBase) : toPerm g ∈ tailPerms4 := by
  obtain ⟨hInf, h274, h0, h1, h6, h4⟩ := stabBase_fixes g
  have hpres : PreservesNbrs (restr (toPerm g) hInf) :=
    restr_preserves (co3_preserves_twoG _ (toPerm_mem g)) hInf
  have hres := Co3Residual.fixed_base_cases4 (restr (toPerm g) hInf) hpres
    (restr_fix hInf i274_lt h274) (restr_fix hInf i0_lt h0)
    (restr_fix hInf i1_lt h1) (restr_fix hInf i6_lt h6)
    (restr_fix hInf i4_lt h4)
  have hlift := lift_restr (toPerm g) hInf
  rcases hres with h | h | h | h
  · have : toPerm g = 1 := by
      rw [← hlift, h]
      exact map_one liftHom
    rw [this]
    exact Finset.mem_insert_self _ _
  · have : toPerm g = tC := by
      rw [← hlift, h]
      rfl
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · have : toPerm g = tauC := by
      rw [← hlift, h]
      exact lift_outer0
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _))
  · have : toPerm g = tauC⁻¹ := by
      rw [← hlift, h]
      rw [McLCertificates.EdgeParity.outerComp1_eq_inv, map_inv,
        lift_outer0]
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem stabBase_toPerm_injective : Function.Injective toPerm := by
  intro g h hgh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Subtype.ext hgh

/-- The final stabilizer has at most 4 elements. -/
theorem card_stabBase_le : Nat.card CStabBase ≤ 4 := by
  classical
  haveI : Fintype CStabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have himg : Finset.univ.image toPerm ⊆ tailPerms4 := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact stabBase_toPerm_mem g
  calc Fintype.card CStabBase
      = Finset.univ.card := Finset.card_univ.symm
    _ = (Finset.univ.image toPerm).card :=
        (Finset.card_image_of_injective _ stabBase_toPerm_injective).symm
    _ ≤ tailPerms4.card := Finset.card_le_card himg
    _ ≤ 4 := tailPerms4_card_le

/-! ## The final stabilizer, bounded below by four explicit members -/

set_option maxHeartbeats 25600000 in
-- Point evaluations of the lifted tables; kernel-checked.
theorem tC_fixes : tC inf = inf ∧ tC i274 = i274 ∧ tC i0 = i0 ∧
    tC i1 = i1 ∧ tC i6 = i6 ∧ tC i4 = i4 := by
  refine ⟨lift_fixes_inf _, ?_, ?_, ?_, ?_, ?_⟩
  · exact lift_fix_point _ i274_lt (by decide +kernel)
  · exact lift_fix_point _ i0_lt (by decide +kernel)
  · exact lift_fix_point _ i1_lt (by decide +kernel)
  · exact lift_fix_point _ i6_lt (by decide +kernel)
  · exact lift_fix_point _ i4_lt (by decide +kernel)

set_option maxHeartbeats 25600000 in
-- Point evaluations of the tau table; kernel-checked.
theorem tauC_fixes : tauC inf = inf ∧ tauC i274 = i274 ∧
    tauC i0 = i0 ∧ tauC i1 = i1 ∧ tauC i6 = i6 ∧ tauC i4 = i4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tauC_inv_fixes : tauC⁻¹ inf = inf ∧ tauC⁻¹ i274 = i274 ∧
    tauC⁻¹ i0 = i0 ∧ tauC⁻¹ i1 = i1 ∧ tauC⁻¹ i6 = i6 ∧
    tauC⁻¹ i4 = i4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := tauC_fixes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Equiv.symm_apply_eq tauC).mpr h1.symm
  · exact (Equiv.symm_apply_eq tauC).mpr h2.symm
  · exact (Equiv.symm_apply_eq tauC).mpr h3.symm
  · exact (Equiv.symm_apply_eq tauC).mpr h4.symm
  · exact (Equiv.symm_apply_eq tauC).mpr h5.symm
  · exact (Equiv.symm_apply_eq tauC).mpr h6.symm

/-- Package a Co3 member fixing the whole base as a `CStabBase`. -/
def mkStabBase (p : Equiv.Perm (Fin 276)) (hp : p ∈ Co3Subgroup)
    (hInf : p inf = inf) (h274 : p i274 = i274) (h0 : p i0 = i0)
    (h1 : p i1 = i1) (h6 : p i6 = i6) (h4 : p i4 = i4) : CStabBase :=
  ⟨⟨⟨⟨⟨⟨⟨p, hp⟩, hInf⟩, h274⟩, h0⟩, h1⟩, h6⟩, h4⟩

theorem mkStabBase_toPerm (p : Equiv.Perm (Fin 276)) (hp) (hInf) (h274)
    (h0) (h1) (h6) (h4) :
    toPerm (mkStabBase p hp hInf h274 h0 h1 h6 h4) = p :=
  rfl

/-- The four explicit final-stabilizer members. -/
noncomputable def tailList4 : List CStabBase :=
  [mkStabBase 1 (Subgroup.one_mem _) rfl rfl rfl rfl rfl rfl,
   mkStabBase tC lift_tail_mem tC_fixes.1 tC_fixes.2.1 tC_fixes.2.2.1
     tC_fixes.2.2.2.1 tC_fixes.2.2.2.2.1 tC_fixes.2.2.2.2.2,
   mkStabBase tauC tauC_mem tauC_fixes.1 tauC_fixes.2.1 tauC_fixes.2.2.1
     tauC_fixes.2.2.2.1 tauC_fixes.2.2.2.2.1 tauC_fixes.2.2.2.2.2,
   mkStabBase tauC⁻¹ tauC_inv_mem tauC_inv_fixes.1 tauC_inv_fixes.2.1
     tauC_inv_fixes.2.2.1 tauC_inv_fixes.2.2.2.1
     tauC_inv_fixes.2.2.2.2.1 tauC_inv_fixes.2.2.2.2.2]

set_option maxHeartbeats 102400000 in
-- Pairwise distinctness of the four completions at moved points;
-- kernel-checked through the lifted tables.
theorem tailPerms4_nodup :
    ([1, tC, tauC, tauC⁻¹] : List (Equiv.Perm (Fin 276))).Nodup := by
  have hval : ∀ (a b : Equiv.Perm (Fin 276)) (w : Fin 276),
      a w ≠ b w → a ≠ b := by
    intro a b w hne h
    exact hne (congrArg (fun σ : Equiv.Perm (Fin 276) => σ w) h)
  have h1t : (1 : Equiv.Perm (Fin 276)) ≠ tC := by
    refine hval _ _ (⟨16, by omega⟩ : Fin 276) ?_
    show (⟨16, by omega⟩ : Fin 276) ≠
      liftHom McLCertificates.EdgeParity.tailPerm1 ⟨16, by omega⟩
    decide +kernel
  have h1tau : (1 : Equiv.Perm (Fin 276)) ≠ tauC := by
    refine hval _ _ (⟨8, by omega⟩ : Fin 276) ?_
    decide +kernel
  have h1taui : (1 : Equiv.Perm (Fin 276)) ≠ tauC⁻¹ := by
    intro h
    have h' := congrArg Inv.inv h
    rw [inv_one, inv_inv] at h'
    exact h1tau h'
  have httau : tC ≠ tauC := by
    refine hval _ _ (⟨8, by omega⟩ : Fin 276) ?_
    show liftHom McLCertificates.EdgeParity.tailPerm1 ⟨8, by omega⟩ ≠
      tauC ⟨8, by omega⟩
    decide +kernel
  have httaui : tC ≠ tauC⁻¹ := by
    intro h
    have h8 := congrArg (fun σ : Equiv.Perm (Fin 276) => tauC (σ ⟨8, by omega⟩)) h
    revert h8
    show ¬ (tauC (tC ⟨8, by omega⟩) = tauC (tauC⁻¹ ⟨8, by omega⟩))
    have hsimp : tauC (tauC⁻¹ (⟨8, by omega⟩ : Fin 276)) =
        (⟨8, by omega⟩ : Fin 276) := Equiv.apply_symm_apply tauC _
    rw [hsimp]
    show ¬ (tauC (liftHom McLCertificates.EdgeParity.tailPerm1
      ⟨8, by omega⟩) = _)
    decide +kernel
  have htautaui : tauC ≠ tauC⁻¹ := by
    intro h
    have h16 := congrArg
      (fun σ : Equiv.Perm (Fin 276) => tauC (σ ⟨16, by omega⟩)) h
    revert h16
    show ¬ (tauC (tauC ⟨16, by omega⟩) = tauC (tauC⁻¹ ⟨16, by omega⟩))
    have hsimp : tauC (tauC⁻¹ (⟨16, by omega⟩ : Fin 276)) =
        (⟨16, by omega⟩ : Fin 276) := Equiv.apply_symm_apply tauC _
    rw [hsimp]
    decide +kernel
  have hm1 : (1 : Equiv.Perm (Fin 276)) ∉ [tC, tauC, tauC⁻¹] := by
    intro hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · exact h1t h
    rcases List.mem_cons.mp hmem with h | hmem
    · exact h1tau h
    rcases List.mem_cons.mp hmem with h | hmem
    · exact h1taui h
    · simp at hmem
  have hm2 : tC ∉ [tauC, tauC⁻¹] := by
    intro hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · exact httau h
    rcases List.mem_cons.mp hmem with h | hmem
    · exact httaui h
    · simp at hmem
  have hm3 : tauC ∉ [tauC⁻¹] := by
    intro hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · exact htautaui h
    · simp at hmem
  exact List.nodup_cons.mpr ⟨hm1, List.nodup_cons.mpr ⟨hm2,
    List.nodup_cons.mpr ⟨hm3, List.nodup_singleton _⟩⟩⟩

theorem tailList4_map_toPerm :
    tailList4.map toPerm = [1, tC, tauC, tauC⁻¹] := by
  rfl

theorem tailList4_nodup : tailList4.Nodup := by
  have h := tailPerms4_nodup
  rw [← tailList4_map_toPerm] at h
  exact h.of_map _

theorem tailList4_length : tailList4.length = 4 := by
  rfl

/-- The final stabilizer has at least 4 elements. -/
theorem card_stabBase_ge : 4 ≤ Nat.card CStabBase := by
  classical
  haveI : Fintype CStabBase := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc 4 = tailList4.length := tailList4_length.symm
    _ ≤ Fintype.card CStabBase := tailList4_nodup.length_le_card

/-- The final stabilizer has order exactly four. -/
theorem final_stabilizer_card : Nat.card CStabBase = 4 :=
  le_antisymm card_stabBase_le card_stabBase_ge

/-! ## The order of Co3 -/

/-- The verified stabilizer-chain certificate proves
`|Co3| = 495766656000`. -/
theorem card_co3 : Nat.card Co3 = 495766656000 := by
  calc
    Nat.card Co3 = 123941664000 * Nat.card CStabBase :=
      card_co3_eq_target_mul_final
    _ = 123941664000 * 4 := by rw [final_stabilizer_card]
    _ = 495766656000 := by norm_num

/-- The order of the point stabilizer, `|CStab1| = 1796256000 =
2|McL|`. -/
theorem card_stab_inf : Nat.card CStab1 = 1796256000 := by
  have h := card_co3_eq_first
  rw [card_co3] at h
  omega

end Co3Cardinality
end Sporadic

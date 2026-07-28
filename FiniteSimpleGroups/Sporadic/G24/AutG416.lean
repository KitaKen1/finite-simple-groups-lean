/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.Statement

/-!
# The automorphism group of the 416-graph is at most `2 |G2(4)|`

The Suzuki-layer analogue of `AutHJ`: the full automorphism group of
the rank-3 graph on 416 points is bounded by the descent through the
Hall-Janko stabilizer.  The stabilizer of 415 inside `AutG416`
restricts faithfully into `AutHJ` (the kernel argument is the Bridge
residual, which never assumed membership), so

  `Nat.card AutG416 ≤ 416 * 1209600 = 2 * 251596800`.
-/

namespace Sporadic
namespace G24Aut

open Equiv G24Graph G24HJ G24Descent

/-- The automorphism group of the 416-point graph. -/
def AutG416 : Subgroup (Equiv.Perm (Fin 416)) where
  carrier := {π | PreservesNbrs π}
  one_mem' := G24Group.preservesNbrs_one
  mul_mem' := fun ha hb => G24Group.preservesNbrs_mul ha hb
  inv_mem' := fun ha => G24Group.preservesNbrs_inv ha

theorem mem_AutG416 {π : Equiv.Perm (Fin 416)} :
    π ∈ AutG416 ↔ PreservesNbrs π :=
  Iff.rfl

/-- `AutG416` as a type. -/
abbrev AutG416T : Type := AutG416

noncomputable instance : Fintype AutG416T := by
  classical
  infer_instance

/-- The stabilizer of 415 inside the full automorphism group. -/
abbrev AutStab : Type := MulAction.stabilizer AutG416T (415 : Fin 416)

theorem autstab_pres (g : AutStab) : PreservesNbrs g.1.1 :=
  g.1.2

theorem autstab_fixes (g : AutStab) : g.1.1 (415 : Fin 416) = 415 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-! ## Orbit-stabilizer at the top -/

theorem card_AutG416_eq :
    Nat.card AutG416T =
      (MulAction.orbit AutG416T (415 : Fin 416)).ncard *
        Nat.card AutStab := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group AutG416T
      (415 : Fin 416)]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := AutStab)]

theorem orbit_ncard_le :
    (MulAction.orbit AutG416T (415 : Fin 416)).ncard ≤ 416 := by
  have h := Set.ncard_le_ncard
    (Set.subset_univ (MulAction.orbit AutG416T (415 : Fin 416)))
    Set.finite_univ
  simpa [Set.ncard_univ] using h

/-! ## The stabilizer restricts faithfully into `AutHJ` -/

/-- Restriction homomorphism into the 100-point permutations. -/
def autRestrHom : AutStab →* Equiv.Perm (Fin 100) where
  toFun g := restrPerm g.1.1 (autstab_pres g) (autstab_fixes g)
  map_one' := by
    apply Equiv.ext
    intro v
    apply Fin.ext
    show ((1 : Equiv.Perm (Fin 416)) ⟨v.1, by omega⟩).1 = v.1
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro v
    apply Fin.ext
    show ((g.1.1 * h.1.1) ⟨v.1, by omega⟩).1 =
      (g.1.1 ⟨(h.1.1 ⟨v.1, by omega⟩).1,
        (h.1.1 ⟨v.1, by omega⟩).isLt⟩).1
    rw [Equiv.Perm.mul_apply, Fin.eta]

theorem autRestrHom_injective : Function.Injective autRestrHom := by
  intro g h hgh
  have hker : autRestrHom (g * h⁻¹) = 1 := by
    rw [map_mul, map_inv, hgh, mul_inv_cancel]
  set d := g * h⁻¹ with hd
  have hbelow : ∀ v : Fin 416, v.val < 100 → d.1.1 v = v := by
    intro v hv
    have happ := congrArg (fun σ => σ ⟨v.1, hv⟩) hker
    have hval : (d.1.1 ⟨v.1, by omega⟩).1 = v.1 := by
      simpa [autRestrHom, restrPerm] using congrArg Fin.val happ
    apply Fin.ext
    calc (d.1.1 v).1 = (d.1.1 ⟨v.1, by omega⟩).1 := by rw [Fin.eta]
      _ = v.1 := hval
  have hone : d.1.1 = 1 :=
    G24Bridge.fixed_segment_unique d.1.1 (autstab_pres d)
      (autstab_fixes d) hbelow
  have hd1 : d = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hone
  have := congrArg (fun x => x * h) hd1
  simpa [hd, mul_assoc] using this

theorem autRestr_mem_AutHJ (g : AutStab) :
    autRestrHom g ∈ AutHJ := by
  rw [mem_AutHJ]
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_hjNbrs, hjRow_iff416] at hw ⊢
    have he1 : (⟨(autRestrHom g w).1, by omega⟩ : Fin 416) =
        g.1.1 ⟨w.1, by omega⟩ := by
      apply Fin.ext
      rfl
    have he2 : (⟨(autRestrHom g v).1, by omega⟩ : Fin 416) =
        g.1.1 ⟨v.1, by omega⟩ := by
      apply Fin.ext
      rfl
    rw [he1, he2]
    exact (mem_nbrs_map_iff (autstab_pres g)).mpr hw
  · rw [Finset.card_image_of_injective _ (autRestrHom g).injective,
      hjNbrs_card, hjNbrs_card]

/-! ## The bound -/

theorem card_AutStab_le : Nat.card AutStab ≤ 1209600 := by
  classical
  have hle : Nat.card AutStab ≤ Nat.card AutHJT := by
    have hinj : Function.Injective
        (fun g : AutStab => (⟨autRestrHom g,
          autRestr_mem_AutHJ g⟩ : AutHJT)) := by
      intro g h hgh
      exact autRestrHom_injective (congrArg Subtype.val hgh)
    exact Nat.card_le_card_of_injective _ hinj
  exact le_trans hle card_AutHJ_le

theorem card_AutG416_le : Nat.card AutG416T ≤ 503193600 := by
  calc Nat.card AutG416T
      = (MulAction.orbit AutG416T (415 : Fin 416)).ncard *
        Nat.card AutStab := card_AutG416_eq
    _ ≤ 416 * 1209600 :=
        Nat.mul_le_mul orbit_ncard_le card_AutStab_le
    _ = 503193600 := by norm_num

/-- The generated subgroup sits inside the full automorphism group. -/
theorem G24_le_AutG416 : G24Group.G24Subgroup ≤ AutG416 := by
  intro g hg
  rw [mem_AutG416]
  exact G24Group.g24_preserves_nbrs g hg

/-- The lifted outer field automorphism is in the full automorphism
group. -/
theorem ghatT_mem_AutG416 : G24Fam.ghatT ∈ AutG416 := by
  rw [mem_AutG416]
  exact G24HJ.ghatT_preserves

end G24Aut
end Sporadic

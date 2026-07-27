/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.AutHJ
import FiniteSimpleGroups.Sporadic.J2.Statement

/-!
# The point stabilizer of `G2(4)` has exactly `|J2|` elements

The stabilizer of the point 415 in the generated subgroup restricts
faithfully to the induced Hall-Janko graph.  The restriction image `R`
sits between the verified `J2` (via the Bridge certificates for the
four lifted generators) and `AutHJ`, so its order is `604800` or
`1209600` by Lagrange.  In the second case `R` is all of `AutHJ`, so
the outer restriction `omegaPerm` lifts to a member; the Bridge
uniqueness forces that member to be `ghatT`, contradicting the family
separation certificate `ghatT_not_mem`.  Hence the stabilizer has
order exactly `604800`.
-/

namespace Sporadic
namespace G24Descent

open Equiv G24Graph G24HJ

private theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α)
    (x : α) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

private theorem perm_inv_apply_self {α : Type*} (f : Equiv.Perm α)
    (x : α) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-- The generated subgroup as a type. -/
abbrev G24T : Type := G24Group.G24Subgroup

noncomputable instance : Fintype G24T := by
  classical
  infer_instance

/-- The stabilizer of the point 415. -/
abbrev GStab : Type := MulAction.stabilizer G24T (415 : Fin 416)

theorem gstab_mem (g : GStab) : g.1.1 ∈ G24Group.G24Subgroup :=
  g.1.2

theorem gstab_pres (g : GStab) : PreservesNbrs g.1.1 :=
  G24Group.g24_preserves_nbrs g.1.1 (gstab_mem g)

theorem gstab_fixes (g : GStab) : g.1.1 (415 : Fin 416) = 415 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-! ## Restriction to the Hall-Janko segment -/

theorem maps_lt100 {π : Equiv.Perm (Fin 416)} (hpres : PreservesNbrs π)
    (h415 : π 415 = 415) {v : Fin 416} (hv : v.val < 100) :
    (π v).val < 100 := by
  have hmem : v ∈ nbrs (415 : Fin 416) :=
    mem_nbrs_iff.mpr ((G24Bridge.nbrsRow_inf v).mpr hv)
  have himg : π v ∈ nbrs (415 : Fin 416) :=
    mem_nbrs_map π hpres h415 hmem
  exact (G24Bridge.nbrsRow_inf (π v)).mp (mem_nbrs_iff.mp himg)

theorem inv_fixes {π : Equiv.Perm (Fin 416)} (h415 : π 415 = 415) :
    π⁻¹ (415 : Fin 416) = 415 := by
  conv_lhs => rw [← h415]
  exact perm_inv_apply_self π 415

/-- Restriction of a stabilizing automorphism to the first 100
points. -/
def restrPerm (π : Equiv.Perm (Fin 416)) (hpres : PreservesNbrs π)
    (h415 : π 415 = 415) : Equiv.Perm (Fin 100) where
  toFun v := ⟨(π ⟨v.1, by omega⟩).1,
    maps_lt100 hpres h415 (by exact v.2)⟩
  invFun v := ⟨(π⁻¹ ⟨v.1, by omega⟩).1,
    maps_lt100 (G24Group.preservesNbrs_inv hpres) (inv_fixes h415)
      (by exact v.2)⟩
  left_inv v := by
    apply Fin.ext
    show (π⁻¹ ⟨(π ⟨v.1, _⟩).1, _⟩).1 = v.1
    rw [Fin.eta, perm_inv_apply_self]
  right_inv v := by
    apply Fin.ext
    show (π ⟨(π⁻¹ ⟨v.1, _⟩).1, _⟩).1 = v.1
    rw [Fin.eta, perm_apply_inv_self]

theorem restrPerm_apply (π : Equiv.Perm (Fin 416))
    (hpres : PreservesNbrs π) (h415 : π 415 = 415) (v : Fin 100) :
    restrPerm π hpres h415 v =
      ⟨(π ⟨v.1, by omega⟩).1, maps_lt100 hpres h415 (by exact v.2)⟩ :=
  rfl

/-- The restriction homomorphism on the stabilizer. -/
def restrHom : GStab →* Equiv.Perm (Fin 100) where
  toFun g := restrPerm g.1.1 (gstab_pres g) (gstab_fixes g)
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

/-! ## Injectivity via the Bridge residual -/

theorem restrHom_injective : Function.Injective restrHom := by
  intro g h hgh
  have hker : restrHom (g * h⁻¹) = 1 := by
    rw [map_mul, map_inv, hgh, mul_inv_cancel]
  set d := g * h⁻¹ with hd
  have hbelow : ∀ v : Fin 416, v.val < 100 → d.1.1 v = v := by
    intro v hv
    have happ := congrArg (fun σ => σ ⟨v.1, hv⟩) hker
    have hval : (d.1.1 ⟨v.1, by omega⟩).1 = v.1 := by
      simpa [restrHom, restrPerm] using congrArg Fin.val happ
    apply Fin.ext
    calc (d.1.1 v).1 = (d.1.1 ⟨v.1, by omega⟩).1 := by rw [Fin.eta]
      _ = v.1 := hval
  have hone : d.1.1 = 1 :=
    G24Bridge.fixed_segment_unique d.1.1 (gstab_pres d) (gstab_fixes d)
      hbelow
  have hd1 : d = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hone
  have := congrArg (fun x => x * h) hd1
  simpa [hd, mul_assoc] using this

/-- The restriction image. -/
def RImage : Subgroup (Equiv.Perm (Fin 100)) := restrHom.range

/-! ## The image contains `J2` -/

theorem restr_gen_eq (π : Equiv.Perm (Fin 416))
    (hpres : PreservesNbrs π) (h415 : π 415 = 415)
    (τ : Equiv.Perm (Fin 100))
    (hcert : ∀ v : Fin 100, (π ⟨v.val, by omega⟩ : Fin 416).val =
      (τ v).val) :
    restrPerm π hpres h415 = τ := by
  apply Equiv.ext
  intro v
  apply Fin.ext
  show (π ⟨v.1, _⟩).1 = (τ v).1
  exact hcert v

/-- Package a generator with its membership and fixing facts. -/
def mkStab (π : Equiv.Perm (Fin 416))
    (hmem : π ∈ G24Group.G24Subgroup) (h415 : π 415 = 415) : GStab :=
  ⟨⟨π, hmem⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (⟨π, hmem⟩ : G24T) • (415 : Fin 416) = 415
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h415⟩

theorem j2a_mem_R : Sporadic.j2a ∈ RImage := by
  refine ⟨mkStab G24Perm.g24a G24Group.g24a_mem (by decide), ?_⟩
  show restrPerm _ (gstab_pres _) (gstab_fixes _) = Sporadic.j2a
  exact restr_gen_eq _ _ _ _ G24Bridge.g24a_restr

theorem j2b_mem_R : Sporadic.j2b ∈ RImage := by
  refine ⟨mkStab G24Perm.g24b G24Group.g24b_mem (by decide), ?_⟩
  show restrPerm _ (gstab_pres _) (gstab_fixes _) = Sporadic.j2b
  exact restr_gen_eq _ _ _ _ G24Bridge.g24b_restr

theorem j2c_mem_R : Sporadic.j2c ∈ RImage := by
  refine ⟨mkStab G24Perm.g24c G24Group.g24c_mem (by decide), ?_⟩
  show restrPerm _ (gstab_pres _) (gstab_fixes _) = Sporadic.j2c
  exact restr_gen_eq _ _ _ _ G24Bridge.g24c_restr

theorem j2d_mem_R : Sporadic.j2d ∈ RImage := by
  refine ⟨mkStab G24Perm.g24d G24Group.g24d_mem (by decide), ?_⟩
  show restrPerm _ (gstab_pres _) (gstab_fixes _) = Sporadic.j2d
  exact restr_gen_eq _ _ _ _ G24Bridge.g24d_restr

theorem J2_le_R : Sporadic.J2Subgroup ≤ RImage := by
  rw [Sporadic.J2Subgroup]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact j2a_mem_R
  · exact j2b_mem_R
  · exact j2c_mem_R
  · exact j2d_mem_R

/-! ## The image sits inside `AutHJ` -/

theorem mem_nbrs_map_iff {π : Equiv.Perm (Fin 416)}
    (hpres : PreservesNbrs π) {v w : Fin 416} :
    π w ∈ nbrs (π v) ↔ w ∈ nbrs v := by
  constructor
  · intro h
    rw [← hpres v] at h
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp h
    rwa [← π.injective huw]
  · exact fun h => mem_nbrs_map π hpres rfl h

theorem R_le_AutHJ : RImage ≤ AutHJ := by
  rintro ρ ⟨g, rfl⟩
  rw [mem_AutHJ]
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_hjNbrs, hjRow_iff416] at hw ⊢
    have he1 : (⟨(restrHom g w).1, by omega⟩ : Fin 416) =
        g.1.1 ⟨w.1, by omega⟩ := by
      apply Fin.ext
      rfl
    have he2 : (⟨(restrHom g v).1, by omega⟩ : Fin 416) =
        g.1.1 ⟨v.1, by omega⟩ := by
      apply Fin.ext
      rfl
    rw [he1, he2]
    exact (mem_nbrs_map_iff (gstab_pres g)).mpr hw
  · rw [Finset.card_image_of_injective _ (restrHom g).injective,
      hjNbrs_card, hjNbrs_card]

/-! ## The Lagrange dichotomy and the family kill -/

theorem card_R_ge : 604800 ≤ Nat.card RImage := by
  classical
  have h := Subgroup.card_le_of_le J2_le_R
  rwa [Sporadic.J2Cardinality.card_J2] at h

theorem card_R_le : Nat.card RImage ≤ 1209600 := by
  classical
  exact le_trans (Subgroup.card_le_of_le R_le_AutHJ) card_AutHJ_le

theorem card_R_dvd : (604800 : ℕ) ∣ Nat.card RImage := by
  classical
  have h := Subgroup.card_dvd_of_le J2_le_R
  rwa [Sporadic.J2Cardinality.card_J2] at h

theorem card_R_cases :
    Nat.card RImage = 604800 ∨ Nat.card RImage = 1209600 := by
  obtain ⟨k, hk⟩ := card_R_dvd
  have hge := card_R_ge
  have hle := card_R_le
  rw [hk] at hge hle ⊢
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · left; norm_num
  · right; norm_num

/-- In the doubled case the outer restriction lifts to a member, which
the family separation certificate forbids. -/
theorem card_R_ne_double : Nat.card RImage ≠ 1209600 := by
  intro hcase
  have hEq : RImage = AutHJ := by
    apply Subgroup.eq_of_le_of_card_ge R_le_AutHJ
    rw [hcase]
    exact card_AutHJ_le
  have homega : omegaPerm ∈ RImage := by
    rw [hEq, mem_AutHJ]
    exact omega_preservesHJ
  obtain ⟨g, hg⟩ := homega
  -- the lift agrees with `ghatT` on 415 and on the whole segment
  have hpi_pres := gstab_pres g
  have hghat_pres := G24HJ.ghatT_preserves
  have hbelow : ∀ v : Fin 416, v.val < 100 →
      (g.1.1⁻¹ * G24Fam.ghatT) v = v := by
    intro v hv
    have hval : (g.1.1 ⟨v.1, by omega⟩).1 = (omegaPerm ⟨v.1, hv⟩).1 := by
      have := congrArg Fin.val (congrArg (fun σ => σ ⟨v.1, hv⟩) hg)
      simpa [restrHom, restrPerm] using this
    have hghat : (G24Fam.ghatT ⟨v.1, by omega⟩).1 =
        (omegaPerm ⟨v.1, hv⟩).1 := G24HJ.ghatT_restr ⟨v.1, hv⟩
    have hagree : G24Fam.ghatT v = g.1.1 v := by
      apply Fin.ext
      calc (G24Fam.ghatT v).1 = (G24Fam.ghatT ⟨v.1, by omega⟩).1 := by
            rw [Fin.eta]
        _ = (omegaPerm ⟨v.1, hv⟩).1 := hghat
        _ = (g.1.1 ⟨v.1, by omega⟩).1 := hval.symm
        _ = (g.1.1 v).1 := by rw [Fin.eta]
    show g.1.1⁻¹ (G24Fam.ghatT v) = v
    rw [hagree, perm_inv_apply_self]
  have hδ_pres : PreservesNbrs (g.1.1⁻¹ * G24Fam.ghatT) :=
    G24Group.preservesNbrs_mul
      (G24Group.preservesNbrs_inv hpi_pres) hghat_pres
  have hδ415 : (g.1.1⁻¹ * G24Fam.ghatT) (415 : Fin 416) = 415 := by
    show g.1.1⁻¹ (G24Fam.ghatT 415) = 415
    rw [G24HJ.ghatT_fixes_inf]
    exact inv_fixes (gstab_fixes g)
  have hone := G24Bridge.fixed_segment_unique _ hδ_pres hδ415 hbelow
  have hghat_eq : G24Fam.ghatT = g.1.1 := by
    rw [inv_mul_eq_one] at hone
    exact hone.symm
  exact G24Fam.ghatT_not_mem (hghat_eq ▸ gstab_mem g)

theorem card_R : Nat.card RImage = 604800 := by
  rcases card_R_cases with h | h
  · exact h
  · exact absurd h card_R_ne_double

/-- The stabilizer of 415 has exactly `|J2|` elements. -/
theorem card_GStab : Nat.card GStab = 604800 := by
  classical
  have hequiv := MonoidHom.ofInjective restrHom_injective
  have hcard : Nat.card GStab = Nat.card restrHom.range :=
    Nat.card_congr hequiv.toEquiv
  rw [hcard]
  exact card_R

/-! ## The stabilizer is `J2` -/

theorem R_eq_J2 : Sporadic.J2Subgroup = RImage := by
  classical
  apply Subgroup.eq_of_le_of_card_ge J2_le_R
  rw [card_R, Sporadic.J2Cardinality.card_J2]

/-- The stabilizer of 415 is isomorphic to the verified `J2`. -/
noncomputable def gstabEquivJ2 : GStab ≃* Sporadic.J2Subgroup :=
  (MonoidHom.ofInjective restrHom_injective).trans
    (MulEquiv.subgroupCongr R_eq_J2.symm)

/-- The stabilizer of 415 is a simple group. -/
theorem isSimpleGroup_GStab : IsSimpleGroup GStab := by
  haveI := Sporadic.simple_J2
  exact gstabEquivJ2.isSimpleGroup

end G24Descent
end Sporadic

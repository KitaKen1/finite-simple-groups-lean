/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.BetaPres

/-!
# The point stabilizer of `Suz` has exactly `|G2(4)|` elements

The stabilizer of 0 in the Suzuki subgroup restricts faithfully to
the 416-part, which carries the verified rank-3 graph.  The image
sits between `G24Subgroup` (via the lift restriction certificates)
and `AutG416` (bounded by `2 |G2(4)|`), so Lagrange leaves the orders
`{N, 2N}`.  In the doubled case the image is all of `AutG416`, so the
outer restriction `rhoPerm` lifts to a stabilizer member; the Suzuki
residual forces that member to be the explicit witness `betaPerm`,
whose 1782-point sign is odd — contradicting the evenness of every
member.  Hence the stabilizer has order exactly `251596800`.
-/

namespace Sporadic
namespace SuzDescent

open Equiv SuzGraph SuzGroup

private theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α)
    (x : α) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

private theorem perm_inv_apply_self {α : Type*} (f : Equiv.Perm α)
    (x : α) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

private theorem inv_fixes_zero {π : Equiv.Perm (Fin 1782)}
    (h0 : π 0 = 0) : π⁻¹ 0 = 0 := by
  conv_lhs => rw [← h0]
  exact perm_inv_apply_self π 0

/-- The Suzuki subgroup as a type. -/
abbrev SuzT : Type := SuzSubgroup

noncomputable instance : Fintype SuzT := by
  classical
  infer_instance

/-- Members preserve the graph. -/
theorem suz_preserves :
    ∀ g ∈ SuzSubgroup, PreservesSuz g := by
  intro g hg
  refine Subgroup.closure_induction
    (p := fun y _ => PreservesSuz y) ?_ ?_ ?_ ?_ hg
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact suza_preserves
    · exact suzb_preserves
    · exact suzc_preserves
    · exact suzd_preserves
    · exact suze_preserves
    · exact suzf_preserves
  · exact preservesSuz_one
  · intro a b _ _ ha hb
    exact preservesSuz_mul ha hb
  · intro a _ ha
    exact preservesSuz_inv ha

/-- The stabilizer of 0. -/
abbrev SStab : Type := MulAction.stabilizer SuzT (0 : Fin 1782)

theorem sstab_mem (g : SStab) : g.1.1 ∈ SuzSubgroup :=
  g.1.2

theorem sstab_pres (g : SStab) : PreservesSuz g.1.1 :=
  suz_preserves g.1.1 (sstab_mem g)

theorem sstab_fixes (g : SStab) : g.1.1 (0 : Fin 1782) = 0 := by
  have hfix := MulAction.mem_stabilizer_iff.mp g.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix

/-! ## Restriction to the 416-part -/

theorem adj_zero_true {π : Equiv.Perm (Fin 1782)}
    (hpres : PreservesSuz π) (h0 : π 0 = 0) {v : Fin 1782}
    (hv : 1 ≤ v.val ∧ v.val < 417) : 1 ≤ (π v).val ∧ (π v).val < 417 := by
  have hz := SuzResidual.adj_zero_iff v
  have hz' := SuzResidual.adj_zero_iff (π v)
  have hpre := hpres 0 v
  rw [h0] at hpre
  have : suzAdjB 0 (π v) = suzAdjB 0 v := hpre
  rw [hz, hz'] at this
  have hv' : decide (1 ≤ v.val ∧ v.val < 417) = true := by
    simpa using hv
  rw [hv'] at this
  simpa using this.symm

theorem maps_416 {π : Equiv.Perm (Fin 1782)} (hpres : PreservesSuz π)
    (h0 : π 0 = 0) {v : Fin 416} :
    1 ≤ (π ⟨v.val + 1, by omega⟩).val ∧
      (π ⟨v.val + 1, by omega⟩).val < 417 :=
  adj_zero_true hpres h0 (by
    constructor
    · show 1 ≤ v.val + 1
      omega
    · show v.val + 1 < 417
      have := v.isLt
      omega)

/-- Restriction of a stabilizing automorphism to the 416-part. -/
def restr416 (π : Equiv.Perm (Fin 1782)) (hpres : PreservesSuz π)
    (h0 : π 0 = 0) : Equiv.Perm (Fin 416) where
  toFun v := ⟨(π ⟨v.val + 1, by omega⟩).val - 1, by
    have h := maps_416 hpres h0 (v := v)
    omega⟩
  invFun v := ⟨(π⁻¹ ⟨v.val + 1, by omega⟩).val - 1, by
    have h := maps_416 (preservesSuz_inv hpres)
      (inv_fixes_zero h0) (v := v)
    omega⟩
  left_inv v := by
    apply Fin.ext
    show (π⁻¹ ⟨((π ⟨v.val + 1, _⟩).val - 1) + 1, _⟩).val - 1 = v.val
    have h := maps_416 hpres h0 (v := v)
    have hmk : (⟨((π ⟨v.val + 1, by omega⟩).val - 1) + 1, by
        have := (π ⟨v.val + 1, by omega⟩).isLt
        omega⟩ : Fin 1782) = π ⟨v.val + 1, by omega⟩ :=
      Fin.ext (show ((π ⟨v.val + 1, by omega⟩).val - 1) + 1 =
        (π ⟨v.val + 1, by omega⟩).val by omega)
    rw [hmk, perm_inv_apply_self]
    show v.val + 1 - 1 = v.val
    omega
  right_inv v := by
    apply Fin.ext
    show (π ⟨((π⁻¹ ⟨v.val + 1, _⟩).val - 1) + 1, _⟩).val - 1 = v.val
    have h := maps_416 (preservesSuz_inv hpres)
      (inv_fixes_zero h0) (v := v)
    have hmk : (⟨((π⁻¹ ⟨v.val + 1, by omega⟩).val - 1) + 1, by
        have := (π⁻¹ ⟨v.val + 1, by omega⟩).isLt
        omega⟩ : Fin 1782) = π⁻¹ ⟨v.val + 1, by omega⟩ :=
      Fin.ext (show ((π⁻¹ ⟨v.val + 1, by omega⟩).val - 1) + 1 =
        (π⁻¹ ⟨v.val + 1, by omega⟩).val by omega)
    rw [hmk, perm_apply_inv_self]
    show v.val + 1 - 1 = v.val
    omega

theorem restr416_val (π : Equiv.Perm (Fin 1782))
    (hpres : PreservesSuz π) (h0 : π 0 = 0) (v : Fin 416) :
    (restr416 π hpres h0 v).val =
      (π ⟨v.val + 1, by omega⟩).val - 1 :=
  rfl

/-- The restriction homomorphism on the stabilizer. -/
def sRestrHom : SStab →* Equiv.Perm (Fin 416) where
  toFun g := restr416 g.1.1 (sstab_pres g) (sstab_fixes g)
  map_one' := by
    apply Equiv.ext
    intro v
    apply Fin.ext
    show ((1 : Equiv.Perm (Fin 1782)) ⟨v.val + 1, by omega⟩).val - 1 =
      v.val
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro v
    apply Fin.ext
    show ((g.1.1 * h.1.1) ⟨v.val + 1, by omega⟩).val - 1 =
      (g.1.1 ⟨((h.1.1 ⟨v.val + 1, by omega⟩).val - 1) + 1, by
        have := maps_416 (sstab_pres h) (sstab_fixes h) (v := v)
        omega⟩).val - 1
    rw [Equiv.Perm.mul_apply]
    have hmk : (⟨((h.1.1 ⟨v.val + 1, by omega⟩).val - 1) + 1, by
        have := maps_416 (sstab_pres h) (sstab_fixes h) (v := v)
        omega⟩ : Fin 1782) = h.1.1 ⟨v.val + 1, by omega⟩ := by
      apply Fin.ext
      show ((h.1.1 ⟨v.val + 1, by omega⟩).val - 1) + 1 = _
      have := maps_416 (sstab_pres h) (sstab_fixes h) (v := v)
      omega
    rw [hmk]

theorem sRestrHom_injective : Function.Injective sRestrHom := by
  intro g h hgh
  have hker : sRestrHom (g * h⁻¹) = 1 := by
    rw [map_mul, map_inv, hgh, mul_inv_cancel]
  set d := g * h⁻¹ with hd
  have hlow : ∀ v : Fin 1782, 1 ≤ v.val → v.val < 417 →
      d.1.1 v = v := by
    intro v hv1 hv2
    have happ := congrArg (fun σ => σ ⟨v.val - 1, by omega⟩) hker
    have hval : (d.1.1 ⟨(v.val - 1) + 1, by omega⟩).val - 1 =
        v.val - 1 := by
      simpa [sRestrHom, restr416] using congrArg Fin.val happ
    have hb := maps_416 (sstab_pres d) (sstab_fixes d)
      (v := ⟨v.val - 1, by omega⟩)
    have hmk : (⟨(v.val - 1) + 1, by omega⟩ : Fin 1782) = v :=
      Fin.ext (show (v.val - 1) + 1 = v.val by omega)
    rw [hmk] at hval hb
    apply Fin.ext
    omega
  have hone : d.1.1 = 1 :=
    SuzResidual.fixed_low_unique d.1.1 (sstab_pres d) (sstab_fixes d)
      hlow
  have hd1 : d = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact hone
  have := congrArg (fun x => x * h) hd1
  simpa [hd, mul_assoc] using this

/-- The restriction image. -/
def SImage : Subgroup (Equiv.Perm (Fin 416)) := sRestrHom.range

/-! ## The image contains the generated `G2(4)` -/

set_option maxHeartbeats 51200000 in
-- The five lifts fix 0.
set_option maxRecDepth 400000 in
private theorem lifts_fix_zero :
    SuzPerm.suza 0 = 0 ∧ SuzPerm.suzb 0 = 0 ∧ SuzPerm.suzc 0 = 0 ∧
      SuzPerm.suzd 0 = 0 ∧ SuzPerm.suze 0 = 0 := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- The lifts restrict to the verified generators (shifted by one).
set_option maxRecDepth 400000 in
private theorem lifts_restr :
    ∀ v : Fin 416,
      (SuzPerm.suza ⟨v.val + 1, by omega⟩).val =
          (G24Perm.g24a v).val + 1 ∧
        (SuzPerm.suzb ⟨v.val + 1, by omega⟩).val =
          (G24Perm.g24b v).val + 1 ∧
        (SuzPerm.suzc ⟨v.val + 1, by omega⟩).val =
          (G24Perm.g24c v).val + 1 ∧
        (SuzPerm.suzd ⟨v.val + 1, by omega⟩).val =
          (G24Perm.g24d v).val + 1 ∧
        (SuzPerm.suze ⟨v.val + 1, by omega⟩).val =
          (G24Perm.g24e v).val + 1 := by
  decide +kernel

/-- Package a lift with its stabilizer facts. -/
private def mkSStab (π : Equiv.Perm (Fin 1782))
    (hmem : π ∈ SuzSubgroup) (h0 : π 0 = 0) : SStab :=
  ⟨⟨π, hmem⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (⟨π, hmem⟩ : SuzT) • (0 : Fin 1782) = 0
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h0⟩

private theorem restr_eq_of_cert (π : Equiv.Perm (Fin 1782))
    (hpres : PreservesSuz π) (h0 : π 0 = 0)
    (τ : Equiv.Perm (Fin 416))
    (hcert : ∀ v : Fin 416,
      (π ⟨v.val + 1, by omega⟩).val = (τ v).val + 1) :
    restr416 π hpres h0 = τ := by
  apply Equiv.ext
  intro v
  apply Fin.ext
  show (π ⟨v.val + 1, by omega⟩).val - 1 = (τ v).val
  rw [hcert v]
  omega

theorem g24a_mem_S : G24Perm.g24a ∈ SImage := by
  refine ⟨mkSStab SuzPerm.suza suza_mem lifts_fix_zero.1, ?_⟩
  show restr416 _ (sstab_pres _) (sstab_fixes _) = G24Perm.g24a
  exact restr_eq_of_cert _ _ _ _ (fun v => (lifts_restr v).1)

theorem g24b_mem_S : G24Perm.g24b ∈ SImage := by
  refine ⟨mkSStab SuzPerm.suzb suzb_mem lifts_fix_zero.2.1, ?_⟩
  show restr416 _ (sstab_pres _) (sstab_fixes _) = G24Perm.g24b
  exact restr_eq_of_cert _ _ _ _ (fun v => (lifts_restr v).2.1)

theorem g24c_mem_S : G24Perm.g24c ∈ SImage := by
  refine ⟨mkSStab SuzPerm.suzc suzc_mem lifts_fix_zero.2.2.1, ?_⟩
  show restr416 _ (sstab_pres _) (sstab_fixes _) = G24Perm.g24c
  exact restr_eq_of_cert _ _ _ _ (fun v => (lifts_restr v).2.2.1)

theorem g24d_mem_S : G24Perm.g24d ∈ SImage := by
  refine ⟨mkSStab SuzPerm.suzd suzd_mem lifts_fix_zero.2.2.2.1, ?_⟩
  show restr416 _ (sstab_pres _) (sstab_fixes _) = G24Perm.g24d
  exact restr_eq_of_cert _ _ _ _ (fun v => (lifts_restr v).2.2.2.1)

theorem g24e_mem_S : G24Perm.g24e ∈ SImage := by
  refine ⟨mkSStab SuzPerm.suze suze_mem lifts_fix_zero.2.2.2.2, ?_⟩
  show restr416 _ (sstab_pres _) (sstab_fixes _) = G24Perm.g24e
  exact restr_eq_of_cert _ _ _ _ (fun v => (lifts_restr v).2.2.2.2)

theorem G24_le_S : G24Group.G24Subgroup ≤ SImage := by
  rw [G24Group.G24Subgroup]
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact g24a_mem_S
  · exact g24b_mem_S
  · exact g24c_mem_S
  · exact g24d_mem_S
  · exact g24e_mem_S

/-! ## The image sits inside `AutG416` -/

private theorem adjB_iff {π : Equiv.Perm (Fin 1782)}
    (hpres : PreservesSuz π) {u v : Fin 1782} :
    suzAdjB (π u) (π v) = true ↔ suzAdjB u v = true := by
  rw [hpres u v]

theorem S_le_AutG416 : SImage ≤ G24Aut.AutG416 := by
  rintro τ ⟨g, rfl⟩
  rw [G24Aut.mem_AutG416]
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have hb := (SuzBridge.bridge416 v w).mpr hw
    have hpre := (sstab_pres g) ⟨v.val + 1, by omega⟩
      ⟨w.val + 1, by omega⟩
    have himg : suzAdjB
        (g.1.1 ⟨v.val + 1, by omega⟩) (g.1.1 ⟨w.val + 1, by omega⟩) =
          true := by
      rw [hpre]
      exact hb
    have hm1 : g.1.1 ⟨v.val + 1, by omega⟩ =
        ⟨(sRestrHom g v).val + 1, by
          have := (sRestrHom g v).isLt
          omega⟩ := by
      apply Fin.ext
      show (g.1.1 ⟨v.val + 1, by omega⟩).val = _
      have := maps_416 (sstab_pres g) (sstab_fixes g) (v := v)
      show _ = ((g.1.1 ⟨v.val + 1, by omega⟩).val - 1) + 1
      omega
    have hm2 : g.1.1 ⟨w.val + 1, by omega⟩ =
        ⟨(sRestrHom g w).val + 1, by
          have := (sRestrHom g w).isLt
          omega⟩ := by
      apply Fin.ext
      show (g.1.1 ⟨w.val + 1, by omega⟩).val = _
      have := maps_416 (sstab_pres g) (sstab_fixes g) (v := w)
      show _ = ((g.1.1 ⟨w.val + 1, by omega⟩).val - 1) + 1
      omega
    rw [hm1, hm2] at himg
    have := (SuzBridge.bridge416 (sRestrHom g v)
      (sRestrHom g w)).mp himg
    exact this
  · rw [Finset.card_image_of_injective _ (sRestrHom g).injective,
      G24Graph.nbrs_card_all, G24Graph.nbrs_card_all]

/-! ## The dichotomy and the parity kill -/

theorem card_S_ge : 251596800 ≤ Nat.card SImage := by
  classical
  have h := Subgroup.card_le_of_le G24_le_S
  rwa [G24Cardinality.card_G24] at h

theorem card_S_le : Nat.card SImage ≤ 503193600 := by
  classical
  exact le_trans (Subgroup.card_le_of_le S_le_AutG416)
    G24Aut.card_AutG416_le

theorem card_S_dvd : (251596800 : ℕ) ∣ Nat.card SImage := by
  classical
  have h := Subgroup.card_dvd_of_le G24_le_S
  rwa [G24Cardinality.card_G24] at h

theorem card_S_cases :
    Nat.card SImage = 251596800 ∨ Nat.card SImage = 503193600 := by
  obtain ⟨k, hk⟩ := card_S_dvd
  have hge := card_S_ge
  have hle := card_S_le
  rw [hk] at hge hle ⊢
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · left; norm_num
  · right; norm_num

set_option maxHeartbeats 51200000 in
-- The witness restriction agrees with `rhoPerm` at the `Fin 416`
-- level.
private theorem beta_restr416 :
    restr416 SuzBeta.betaPerm SuzBeta.beta_preserves
      SuzBeta.betaPerm_fixes_zero = SuzRho.rhoPerm := by
  apply restr_eq_of_cert
  intro v
  exact SuzRho.beta_restr v

theorem card_S_ne_double : Nat.card SImage ≠ 503193600 := by
  intro hcase
  have hEq : SImage = G24Aut.AutG416 := by
    apply Subgroup.eq_of_le_of_card_ge S_le_AutG416
    rw [hcase]
    exact G24Aut.card_AutG416_le
  have hrho : SuzRho.rhoPerm ∈ SImage := by
    rw [hEq]
    rw [G24Aut.mem_AutG416]
    -- rho preserves the 416-graph: transfer from the witness through
    -- the bridge
    intro v
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hb := (SuzBridge.bridge416 v w).mpr hw
      have hpre := SuzBeta.beta_preserves ⟨v.val + 1, by omega⟩
        ⟨w.val + 1, by omega⟩
      have himg : suzAdjB
          (SuzBeta.betaPerm ⟨v.val + 1, by omega⟩)
          (SuzBeta.betaPerm ⟨w.val + 1, by omega⟩) = true := by
        rw [hpre]
        exact hb
      have hm1 : SuzBeta.betaPerm ⟨v.val + 1, by omega⟩ =
          ⟨(SuzRho.rhoPerm v).val + 1, by
            have := (SuzRho.rhoPerm v).isLt
            omega⟩ :=
        Fin.ext (SuzRho.beta_restr v)
      have hm2 : SuzBeta.betaPerm ⟨w.val + 1, by omega⟩ =
          ⟨(SuzRho.rhoPerm w).val + 1, by
            have := (SuzRho.rhoPerm w).isLt
            omega⟩ :=
        Fin.ext (SuzRho.beta_restr w)
      rw [hm1, hm2] at himg
      have := (SuzBridge.bridge416 (SuzRho.rhoPerm v)
        (SuzRho.rhoPerm w)).mp himg
      exact this
    · rw [Finset.card_image_of_injective _ SuzRho.rhoPerm.injective,
        G24Graph.nbrs_card_all, G24Graph.nbrs_card_all]
  obtain ⟨g, hg⟩ := hrho
  -- the lift agrees with the witness on 0 and the 416-part
  have hlow : ∀ v : Fin 1782, 1 ≤ v.val → v.val < 417 →
      (g.1.1⁻¹ * SuzBeta.betaPerm) v = v := by
    intro v hv1 hv2
    have hval : (g.1.1 ⟨(v.val - 1) + 1, by omega⟩).val - 1 =
        (SuzRho.rhoPerm ⟨v.val - 1, by omega⟩).val := by
      have := congrArg (fun σ => (σ ⟨v.val - 1, by omega⟩).val) hg
      simpa [sRestrHom, restr416] using this
    have hbeta : (SuzBeta.betaPerm ⟨(v.val - 1) + 1, by omega⟩).val =
        (SuzRho.rhoPerm ⟨v.val - 1, by omega⟩).val + 1 :=
      SuzRho.beta_restr ⟨v.val - 1, by omega⟩
    have hmk : (⟨(v.val - 1) + 1, by omega⟩ : Fin 1782) = v :=
      Fin.ext (show (v.val - 1) + 1 = v.val by omega)
    rw [hmk] at hval hbeta
    have hb := maps_416 (sstab_pres g) (sstab_fixes g)
      (v := ⟨v.val - 1, by omega⟩)
    rw [hmk] at hb
    have hagree : SuzBeta.betaPerm v = g.1.1 v := by
      apply Fin.ext
      omega
    show g.1.1⁻¹ (SuzBeta.betaPerm v) = v
    rw [hagree, perm_inv_apply_self]
  have hδ0 : (g.1.1⁻¹ * SuzBeta.betaPerm) 0 = 0 := by
    show g.1.1⁻¹ (SuzBeta.betaPerm 0) = 0
    rw [SuzBeta.betaPerm_fixes_zero]
    exact inv_fixes_zero (sstab_fixes g)
  have hδpres : PreservesSuz (g.1.1⁻¹ * SuzBeta.betaPerm) :=
    preservesSuz_mul (preservesSuz_inv (sstab_pres g))
      SuzBeta.beta_preserves
  have hone := SuzResidual.fixed_low_unique _ hδpres hδ0 hlow
  have hbeta_eq : SuzBeta.betaPerm = g.1.1 := by
    rw [inv_mul_eq_one] at hone
    exact hone.symm
  exact SuzSign.beta_not_mem (hbeta_eq ▸ sstab_mem g)

theorem card_S : Nat.card SImage = 251596800 := by
  rcases card_S_cases with h | h
  · exact h
  · exact absurd h card_S_ne_double

/-- The stabilizer of 0 has exactly `|G2(4)|` elements. -/
theorem card_SStab : Nat.card SStab = 251596800 := by
  classical
  have hequiv := MonoidHom.ofInjective sRestrHom_injective
  have hcard : Nat.card SStab = Nat.card sRestrHom.range :=
    Nat.card_congr hequiv.toEquiv
  rw [hcard]
  exact card_S

end SuzDescent
end Sporadic

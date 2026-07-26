/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Co3.Cardinality
import FiniteSimpleGroups.Sporadic.McL.Simplicity

/-!
# Simplicity of Co3

Point-stabilizer argument on the 2-transitive 276-point action:

Let `N` be a nontrivial normal subgroup.

1. Co3 is pair-transitive (transitivity plus stabilizer-transitivity on
   the remaining 275 points), so conjugating a moved pair shows `N` is
   transitive; hence `|N| = 276 * |N ∩ S|` for `S` the stabilizer of
   `inf`.
2. The lifted copy `M` of `McL` inside `S` is simple, and the
   intersection of `N` with `M` is normal in `M`, hence trivial or all
   of `M`.
3. If `M ≤ N`: then `|N| ≥ 276 * |M| = |Co3| / 2`, so `N` has index at
   most two; the six generators have order 3, hence vanish in the
   quotient, forcing `N = ⊤`.
4. If `N ∩ M = ⊥`: `|N ∩ S| ≤ [S : M] = 2`, so `|N| = 276` or `552`.
   * `|N| = 276`: `N` is regular and `S`-conjugation is transitive on
     its 275 non-identity elements (evaluation bijection), so they all
     share one order -- contradicting Cauchy at the primes 2 and 3.
   * `|N| = 552`: the involution generating `N ∩ S` commutes with the
     transitive lifted `McL`, hence moves every point below `inf` or
     none; a fixed-point-free involution on 275 points is impossible by
     parity, and fixing everything makes it the identity.
-/

set_option maxRecDepth 400000

namespace Sporadic
namespace Co3Simplicity

open Co3Perm Co3Desc Co3Group Co3Tail Co3Restrict Co3Chain Co3Cardinality
open McLCertificates McLCertificates.Graph

/-! ## Pair transitivity -/

theorem exists_map_inf (v : Fin 276) : ∃ g : Co3, g.1 inf = v := by
  have hv : v ∈ MulAction.orbit Co3 (inf : Fin 276) := by
    rw [orbit_inf_eq_univ]
    exact Set.mem_univ v
  obtain ⟨g, hg⟩ := hv
  exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem val_lt_of_ne_inf {a : Fin 276} (ha : a ≠ inf) : a.val < 275 := by
  rcases Nat.lt_or_ge a.val 275 with h | h
  · exact h
  · have h275 : (inf : Fin 276).val = 275 := rfl
    exact absurd (Fin.ext (by have := a.isLt; omega)) ha

theorem exists_stab_map {a b : Fin 276} (ha : a ≠ inf) (hb : b ≠ inf) :
    ∃ g : Co3, g.1 inf = inf ∧ g.1 a = b := by
  have hmem : ∀ {v : Fin 276}, v.val < 275 →
      v ∈ MulAction.orbit CStab1 (i274 : Fin 276) := by
    intro v hv
    rw [stab1_orbit_eq]
    simp [belowSet, hv]
  obtain ⟨g1, hg1⟩ := hmem (val_lt_of_ne_inf ha)
  obtain ⟨g2, hg2⟩ := hmem (val_lt_of_ne_inf hb)
  have hg1' : g1.1.1 i274 = a := by
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg1
  have hg2' : g2.1.1 i274 = b := by
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg2
  have hfix1 : g1.1.1 inf = inf := by
    have h := MulAction.mem_stabilizer_iff.mp g1.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  have hfix2 : g2.1.1 inf = inf := by
    have h := MulAction.mem_stabilizer_iff.mp g2.2
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  refine ⟨g2.1 * (g1.1)⁻¹, ?_, ?_⟩
  · rw [Subgroup.coe_mul]
    show g2.1.1 (((g1.1)⁻¹ : Co3).1 inf) = inf
    have hfix1' : ((g1.1)⁻¹ : Co3).1 inf = inf := by
      set σ : Equiv.Perm (Fin 276) := g1.1.1 with hσ
      have hfixσ : σ inf = inf := hfix1
      have hcoe : ((g1.1)⁻¹ : Co3).1 = σ⁻¹ := rfl
      rw [hcoe]
      nth_rewrite 1 [← hfixσ]
      exact Equiv.symm_apply_apply _ _
    rw [hfix1', hfix2]
  · rw [Subgroup.coe_mul]
    show g2.1.1 (((g1.1)⁻¹ : Co3).1 a) = b
    have hback : ((g1.1)⁻¹ : Co3).1 a = i274 := by
      rw [← hg1']
      simp
    rw [hback, hg2']

theorem pair_transitive {p q a b : Fin 276} (hpq : p ≠ q) (hab : a ≠ b) :
    ∃ g : Co3, g.1 p = a ∧ g.1 q = b := by
  obtain ⟨g1, hg1⟩ := exists_map_inf p
  obtain ⟨t1, ht1⟩ := exists_map_inf a
  have hp' : (g1⁻¹ : Co3).1 p = inf := by
    rw [← hg1]
    simp
  have ha' : (t1⁻¹ : Co3).1 a = inf := by
    rw [← ht1]
    simp
  have hr : (g1⁻¹ : Co3).1 q ≠ inf := by
    intro hcon
    exact hpq ((g1⁻¹ : Co3).1.injective (hp'.trans hcon.symm))
  have hb' : (t1⁻¹ : Co3).1 b ≠ inf := by
    intro hcon
    exact hab ((t1⁻¹ : Co3).1.injective (ha'.trans hcon.symm))
  obtain ⟨m, hmfix, hmmap⟩ := exists_stab_map hr hb'
  refine ⟨t1 * m * g1⁻¹, ?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul]
    show t1.1 (m.1 ((g1⁻¹ : Co3).1 p)) = a
    rw [hp', hmfix, ht1]
  · rw [Subgroup.coe_mul, Subgroup.coe_mul]
    show t1.1 (m.1 ((g1⁻¹ : Co3).1 q)) = b
    rw [hmmap]
    simp

/-! ## A nontrivial normal subgroup is transitive -/

theorem exists_moved_of_ne_bot (N : Subgroup Co3) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 276, n.1 p ≠ p := by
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

theorem normal_orbit_inf_eq_univ (N : Subgroup Co3) (hN : N.Normal)
    {n : Co3} (hnN : n ∈ N) {p : Fin 276} (hp : n.1 p ≠ p) :
    MulAction.orbit N (inf : Fin 276) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    by_cases hx : x = inf
    · subst hx
      exact ⟨⟨1, N.one_mem⟩, by
        simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩
    · obtain ⟨g, hg1, hg2⟩ := pair_transitive
        (show p ≠ n.1 p from fun h => hp h.symm)
        (show (inf : Fin 276) ≠ x from fun h => hx h.symm)
      refine ⟨⟨g * n * g⁻¹, hN.conj_mem n hnN g⟩, ?_⟩
      show (g * n * g⁻¹ : Co3) • (inf : Fin 276) = x
      rw [Subgroup.smul_def, Equiv.Perm.smul_def]
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      show g.1 (n.1 ((g⁻¹ : Co3).1 inf)) = x
      have hback : (g⁻¹ : Co3).1 inf = p := by
        rw [← hg1]
        simp
      rw [hback, hg2]

/-! ## Orbit-stabilizer for the normal subgroup -/

/-- The stabilizer of `inf` as a subgroup of Co3. -/
def SInf : Subgroup Co3 :=
  MulAction.stabilizer Co3 (inf : Fin 276)

theorem card_SInf : Nat.card SInf = 1796256000 :=
  card_stab_inf

theorem card_normal_eq_276_mul_stab (N : Subgroup Co3)
    (horbit : MulAction.orbit N (inf : Fin 276) = Set.univ) :
    Nat.card N =
      276 * Nat.card (MulAction.stabilizer N (inf : Fin 276)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N
      (inf : Fin 276)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card
    (α := MulAction.stabilizer N (inf : Fin 276))]
  simp

/-- The stabilizer of `inf` inside `N` matches `N` viewed inside
`SInf`. -/
def stabInNEquiv (N : Subgroup Co3) :
    MulAction.stabilizer N (inf : Fin 276) ≃* (N.subgroupOf SInf) where
  toFun g :=
    ⟨⟨g.1.1, by
      rw [SInf, MulAction.mem_stabilizer_iff]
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

theorem card_stabInN_eq (N : Subgroup Co3) :
    Nat.card (MulAction.stabilizer N (inf : Fin 276)) =
      Nat.card (N.subgroupOf SInf) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The embedded McL inside the stabilizer -/

/-- The Co3-side copy of the lifted McL. -/
def MInCo3 : Subgroup Co3 :=
  (McLSubgroup.map liftHom).comap Co3Subgroup.subtype

theorem mem_MInCo3 {g : Co3} :
    g ∈ MInCo3 ↔ ∃ m ∈ McLSubgroup, liftHom m = g.1 := by
  rw [MInCo3, Subgroup.mem_comap, Subgroup.mem_map]
  rfl

/-- The lift as a homomorphism into Co3. -/
def mclToCo3 : McL →* Co3 where
  toFun m := ⟨liftHom m.1, lift_mem m.2⟩
  map_one' := by
    apply Subtype.ext
    show liftHom 1 = 1
    exact map_one liftHom
  map_mul' a b := by
    apply Subtype.ext
    show liftHom (a.1 * b.1) = liftHom a.1 * liftHom b.1
    exact map_mul liftHom a.1 b.1

theorem mclToCo3_mem (m : McL) : mclToCo3 m ∈ MInCo3 :=
  mem_MInCo3.mpr ⟨m.1, m.2, rfl⟩

/-- The restricted lift onto its image. -/
def mclToM : McL →* MInCo3 :=
  (mclToCo3).codRestrict MInCo3 mclToCo3_mem

theorem mclToM_bijective : Function.Bijective mclToM := by
  constructor
  · intro a b hab
    have h : liftHom a.1 = liftHom b.1 := by
      have := congrArg (fun x : MInCo3 => x.1.1) hab
      simpa [mclToM, mclToCo3, MonoidHom.codRestrict] using this
    exact Subtype.ext (liftHom_injective h)
  · rintro ⟨g, hg⟩
    obtain ⟨m, hm, hlift⟩ := mem_MInCo3.mp hg
    refine ⟨⟨m, hm⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa [mclToM, mclToCo3, MonoidHom.codRestrict] using hlift

/-- The lifted copy is isomorphic to McL. -/
noncomputable def mclEquivM : McL ≃* MInCo3 :=
  MulEquiv.ofBijective mclToM mclToM_bijective

theorem isSimpleGroup_M : IsSimpleGroup MInCo3 := by
  haveI := McLSimplicity.simple_McL
  exact mclEquivM.symm.isSimpleGroup

theorem card_M : Nat.card MInCo3 = 898128000 := by
  rw [← Nat.card_congr mclEquivM.toEquiv]
  exact McLCardinality.card_McL

theorem M_le_SInf : MInCo3 ≤ SInf := by
  intro g hg
  obtain ⟨m, _, hlift⟩ := mem_MInCo3.mp hg
  rw [SInf, MulAction.mem_stabilizer_iff]
  show g • (inf : Fin 276) = inf
  rw [Subgroup.smul_def, Equiv.Perm.smul_def, ← hlift]
  exact lift_fixes_inf m

/-! ## Bounding the stabilizer when the McL part is trivial -/

/-- The copy of `MInCo3` inside `SInf`. -/
def MInS : Subgroup SInf :=
  MInCo3.subgroupOf SInf

theorem card_MInS : Nat.card MInS = 898128000 := by
  rw [← card_M]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe M_le_SInf).toEquiv

theorem card_quot_MInS : Nat.card (SInf ⧸ MInS) = 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (s := MInS)
  rw [card_SInf, card_MInS] at h
  omega

theorem stab_card_le_two (N : Subgroup Co3)
    (hb : (N.subgroupOf MInCo3) = ⊥) :
    Nat.card (N.subgroupOf SInf) ≤ 2 := by
  classical
  have hinj : Function.Injective
      (fun k : N.subgroupOf SInf =>
        (QuotientGroup.mk k.1 : SInf ⧸ MInS)) := by
    intro k1 k2 h12
    have hmem : (k1.1)⁻¹ * k2.1 ∈ MInS := QuotientGroup.eq.mp h12
    have hMC : ((k1.1)⁻¹ * k2.1).1 ∈ MInCo3 :=
      Subgroup.mem_subgroupOf.mp hmem
    have hNC : ((k1.1)⁻¹ * k2.1).1 ∈ N := by
      have hK : (k1.1)⁻¹ * k2.1 ∈ N.subgroupOf SInf :=
        (N.subgroupOf SInf).mul_mem
          ((N.subgroupOf SInf).inv_mem k1.2) k2.2
      exact Subgroup.mem_subgroupOf.mp hK
    have hMN : (⟨((k1.1)⁻¹ * k2.1).1, hMC⟩ : MInCo3) ∈
        N.subgroupOf MInCo3 := Subgroup.mem_subgroupOf.mpr hNC
    rw [hb, Subgroup.mem_bot] at hMN
    have h1 : ((k1.1)⁻¹ * k2.1).1 = 1 := congrArg Subtype.val hMN
    have h2 : (k1.1)⁻¹ * k2.1 = 1 := Subtype.ext h1
    exact Subtype.ext (inv_mul_eq_one.mp h2)
  haveI : Finite (SInf ⧸ MInS) := Quotient.finite _
  calc Nat.card (N.subgroupOf SInf)
      ≤ Nat.card (SInf ⧸ MInS) :=
        Nat.card_le_card_of_injective
          (fun k : N.subgroupOf SInf =>
            (QuotientGroup.mk k.1 : SInf ⧸ MInS)) hinj
    _ = 2 := card_quot_MInS

/-! ## Index at most two forces the whole group -/

theorem mem_of_index_le_two (N : Subgroup Co3) (hN : N.Normal)
    (hidx : N.index ≤ 2) {g : Co3} (hg3 : g ^ 3 = 1) : g ∈ N := by
  haveI : N.Normal := hN
  have hpos : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hcard : Nat.card (Co3 ⧸ N) = N.index :=
    (Subgroup.index_eq_card N).symm
  haveI : Finite (Co3 ⧸ N) := Quotient.finite _
  have h2 : (QuotientGroup.mk g : Co3 ⧸ N) ^ N.index = 1 := by
    rw [← hcard]
    exact pow_card_eq_one'
  have h3 : (QuotientGroup.mk g : Co3 ⧸ N) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, hg3]
    rfl
  have hone : (QuotientGroup.mk g : Co3 ⧸ N) = 1 := by
    have hor : N.index = 1 ∨ N.index = 2 := by omega
    rcases hor with h | h
    · rw [h, pow_one] at h2
      exact h2
    · rw [h] at h2
      calc (QuotientGroup.mk g : Co3 ⧸ N)
          = ((QuotientGroup.mk g : Co3 ⧸ N) ^ 3) *
              (((QuotientGroup.mk g : Co3 ⧸ N) ^ 2))⁻¹ := by
            group
        _ = 1 := by
            rw [h3, h2]
            simp
  exact (QuotientGroup.eq_one_iff g).mp hone

theorem eq_top_of_contains_gens (N : Subgroup Co3)
    (ha : (⟨co3a, co3a_mem⟩ : Co3) ∈ N)
    (hb : (⟨co3b, co3b_mem⟩ : Co3) ∈ N)
    (hc : (⟨co3c, co3c_mem⟩ : Co3) ∈ N)
    (hd : (⟨co3d, co3d_mem⟩ : Co3) ∈ N)
    (he : (⟨co3e, co3e_mem⟩ : Co3) ∈ N)
    (hf : (⟨co3f, co3f_mem⟩ : Co3) ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have key : ∀ y, y ∈ Co3Subgroup → ∀ hy : y ∈ Co3Subgroup,
      (⟨y, hy⟩ : Co3) ∈ N := by
    intro y hy0
    refine Subgroup.closure_induction
      (p := fun z _ => ∀ hz : z ∈ Co3Subgroup, (⟨z, hz⟩ : Co3) ∈ N)
      ?_ ?_ ?_ ?_ hy0
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · intro hz'
        exact ha
      · intro hz'
        exact hb
      · intro hz'
        exact hc
      · intro hz'
        exact hd
      · intro hz'
        exact he
      · intro hz'
        exact hf
    · intro hz'
      have h1 : (⟨1, hz'⟩ : Co3) = 1 := rfl
      rw [h1]
      exact N.one_mem
    · intro u v hu hv ihu ihv hz'
      have hm : (⟨u * v, hz'⟩ : Co3) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [hm]
      exact N.mul_mem (ihu hu) (ihv hv)
    · intro u hu ihu hz'
      have hi : (⟨u⁻¹, hz'⟩ : Co3) = (⟨u, hu⟩ : Co3)⁻¹ := rfl
      rw [hi]
      exact N.inv_mem (ihu hu)
  exact key x hx hx

theorem top_case (N : Subgroup Co3) (hN : N.Normal)
    (horbit : MulAction.orbit N (inf : Fin 276) = Set.univ)
    (ht : (N.subgroupOf MInCo3) = ⊤) : N = ⊤ := by
  have hMN : MInCo3 ≤ N := by
    intro g hg
    have hmem : (⟨g, hg⟩ : MInCo3) ∈ N.subgroupOf MInCo3 := by
      rw [ht]
      exact Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.mp hmem
  have hcardN := card_normal_eq_276_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  have hMle : (898128000 : ℕ) ≤ Nat.card (N.subgroupOf SInf) := by
    have hle : MInS ≤ N.subgroupOf SInf := by
      intro g hg
      exact Subgroup.mem_subgroupOf.mpr
        (hMN (Subgroup.mem_subgroupOf.mp hg))
    have hc := Subgroup.card_le_of_le hle
    rw [card_MInS] at hc
    exact hc
  have hNcard : 247883328000 ≤ Nat.card N := by
    rw [hcardN]
    omega
  have hidx : N.index ≤ 2 := by
    have hmul := Subgroup.card_mul_index N
    rw [card_co3] at hmul
    by_contra hgt
    push Not at hgt
    nlinarith [hNcard, hmul, hgt]
  refine eq_top_of_contains_gens N
    (mem_of_index_le_two N hN hidx (Subtype.ext co3a_cube))
    (mem_of_index_le_two N hN hidx (Subtype.ext co3b_cube))
    (mem_of_index_le_two N hN hidx (Subtype.ext co3c_cube))
    (mem_of_index_le_two N hN hidx (Subtype.ext co3d_cube))
    (mem_of_index_le_two N hN hidx (Subtype.ext co3e_cube))
    (mem_of_index_le_two N hN hidx (Subtype.ext co3f_cube))

/-! ## The regular case `|N| = 276` -/

theorem regular_case_absurd (N : Subgroup Co3) (hN : N.Normal)
    (horbit : MulAction.orbit N (inf : Fin 276) = Set.univ)
    (hcard : Nat.card N = 276) : False := by
  classical
  haveI : Fintype N := Fintype.ofFinite _
  have hcardstab :
      Nat.card (MulAction.stabilizer N (inf : Fin 276)) = 1 := by
    have h := card_normal_eq_276_mul_stab N horbit
    rw [hcard] at h
    omega
  have hstabtriv : ∀ n : N, n.1.1 inf = inf → n = 1 := by
    intro n hfix
    have hmem : n ∈ MulAction.stabilizer N (inf : Fin 276) := by
      rw [MulAction.mem_stabilizer_iff]
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
    haveI : Subsingleton (MulAction.stabilizer N (inf : Fin 276)) :=
      (Nat.card_eq_one_iff_unique.mp hcardstab).1
    have h := Subsingleton.elim
      (⟨n, hmem⟩ : MulAction.stabilizer N (inf : Fin 276))
      ⟨1, (MulAction.stabilizer N (inf : Fin 276)).one_mem⟩
    exact Subtype.ext_iff.mp h
  have hevalinj : ∀ n m : N, n.1.1 inf = m.1.1 inf → n = m := by
    intro n m heq
    have hd : m⁻¹ * n = 1 := by
      apply hstabtriv
      show ((m⁻¹ * n : N) : Co3).1 inf = inf
      rw [Subgroup.coe_mul]
      show ((m⁻¹ : N) : Co3).1 (n.1.1 inf) = inf
      rw [heq]
      have hcoe : ((m⁻¹ : N) : Co3) = (m.1)⁻¹ := rfl
      rw [hcoe]
      show ((m.1)⁻¹ : Co3).1 (m.1.1 inf) = inf
      simp
    exact (inv_mul_eq_one.mp hd).symm
  have hsameorder : ∀ n m : N, n ≠ 1 → m ≠ 1 →
      orderOf (n : N) = orderOf (m : N) := by
    intro n m hn hm
    have hnmoves : n.1.1 inf ≠ inf := fun h => hn (hstabtriv n h)
    have hmmoves : m.1.1 inf ≠ inf := fun h => hm (hstabtriv m h)
    obtain ⟨g, hgfix, hgmap⟩ := exists_stab_map hnmoves hmmoves
    have hconjN : g * n.1 * g⁻¹ ∈ N := hN.conj_mem n.1 n.2 g
    have heval : (⟨g * n.1 * g⁻¹, hconjN⟩ : N).1.1 inf = m.1.1 inf := by
      show (g * n.1 * g⁻¹ : Co3).1 inf = _
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      show g.1 (n.1.1 ((g⁻¹ : Co3).1 inf)) = _
      have hback : (g⁻¹ : Co3).1 inf = inf := by
        nth_rewrite 1 [← hgfix]
        simp
      rw [hback, hgmap]
    have hconj_eq : (⟨g * n.1 * g⁻¹, hconjN⟩ : N) = m :=
      hevalinj _ _ heval
    have horder : orderOf (⟨g * n.1 * g⁻¹, hconjN⟩ : N) =
        orderOf n := by
      have h1 : orderOf (⟨g * n.1 * g⁻¹, hconjN⟩ : N) =
          orderOf (g * n.1 * g⁻¹ : Co3) :=
        (orderOf_injective N.subtype Subtype.val_injective
          (⟨g * n.1 * g⁻¹, hconjN⟩ : N)).symm
      have h2 : orderOf (n : N) = orderOf (n.1 : Co3) :=
        (orderOf_injective N.subtype Subtype.val_injective n).symm
      have h3 : orderOf (g * n.1 * g⁻¹ : Co3) = orderOf (n.1 : Co3) := by
        have h := orderOf_injective (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective n.1
        simpa [MulAut.conj_apply] using h
      rw [h1, h3, h2]
    rw [← hconj_eq, horder]
  have h2dvd : (2 : ℕ) ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, hcard]
    norm_num
  have h3dvd : (3 : ℕ) ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card, hcard]
    norm_num
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n2, hn2⟩ := exists_prime_orderOf_dvd_card (G := N) 2 h2dvd
  obtain ⟨n3, hn3⟩ := exists_prime_orderOf_dvd_card (G := N) 3 h3dvd
  have hn2ne : n2 ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hn2
    omega
  have hn3ne : n3 ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hn3
    omega
  have h := hsameorder n2 n3 hn2ne hn3ne
  rw [hn2, hn3] at h
  omega

/-! ## The order-552 case -/

theorem even_moved_of_involution (x : Equiv.Perm (Fin 276))
    (hxx : ∀ v, x (x v) = v) :
    Even (Finset.univ.filter (fun v : Fin 276 => x v ≠ v)).card := by
  classical
  suffices h : ∀ (T : Finset (Fin 276)), (∀ v ∈ T, x v ∈ T) →
      (∀ v ∈ T, x v ≠ v) → Even T.card by
    apply h
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hxx v]
      exact fun hcon => hv.2 hcon.symm
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact hv.2
  intro T
  induction T using Finset.strongInduction with
  | _ T ih =>
    intro hmaps hmoves
    rcases Finset.eq_empty_or_nonempty T with rfl | ⟨a, ha⟩
    · simp
    · have hxa : x a ∈ T := hmaps a ha
      have hne : x a ≠ a := hmoves a ha
      have hsub : (T.erase a).erase (x a) ⊂ T := by
        apply Finset.ssubset_of_subset_of_ssubset
          (Finset.erase_subset _ _)
        exact Finset.erase_ssubset ha
      have hmaps' : ∀ v ∈ (T.erase a).erase (x a),
          x v ∈ (T.erase a).erase (x a) := by
        intro v hv
        have hvT : v ∈ T :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
        have hva : v ≠ a :=
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
        have hvxa : v ≠ x a := Finset.ne_of_mem_erase hv
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr
          ⟨?_, hmaps v hvT⟩⟩
        · intro hcon
          apply hva
          have h := congrArg x hcon
          rw [hxx, hxx] at h
          exact h
        · intro hcon
          exact hvxa (x.injective (hcon.trans (hxx a).symm))
      have hmoves' : ∀ v ∈ (T.erase a).erase (x a), x v ≠ v :=
        fun v hv => hmoves v
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      have hcard : T.card = ((T.erase a).erase (x a)).card + 2 := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hne, hxa⟩),
          Finset.card_erase_of_mem ha]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, ha⟩
        have h2 : 2 ≤ T.card := by
          have : ({a, x a} : Finset (Fin 276)) ⊆ T := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            · rw [Finset.mem_singleton.mp hv]
              exact hxa
          calc 2 = ({a, x a} : Finset (Fin 276)).card := by
                rw [Finset.card_insert_of_notMem
                  (by simpa using fun h => hne h.symm),
                  Finset.card_singleton]
            _ ≤ T.card := Finset.card_le_card this
        omega
      rw [hcard]
      exact (ih _ hsub hmaps' hmoves').add (by decide)

theorem exists_lift_map_below {v w : Fin 276} (hv : v.val < 275)
    (hw : w.val < 275) : ∃ m : McL, liftHom m.1 v = w := by
  obtain ⟨m1, hm1⟩ :=
    McLCertificates.ChainOrbits.first_orbit_witness ⟨v.val, hv⟩
  obtain ⟨m2, hm2⟩ :=
    McLCertificates.ChainOrbits.first_orbit_witness ⟨w.val, hw⟩
  refine ⟨m2 * m1⁻¹, ?_⟩
  have hback : (m1⁻¹ : McL).1 ⟨v.val, hv⟩ = (274 : Fin 275) := by
    rw [← hm1]
    simp
  have happ : (m2 * m1⁻¹ : McL).1 ⟨v.val, hv⟩ = ⟨w.val, hw⟩ := by
    rw [Subgroup.coe_mul]
    show m2.1 ((m1⁻¹ : McL).1 ⟨v.val, hv⟩) = _
    rw [hback, hm2]
  exact lift_map_point _ hv hw happ

theorem case552_absurd (N : Subgroup Co3) (hN : N.Normal)
    (hcardK : Nat.card (N.subgroupOf SInf) = 2) : False := by
  classical
  set K := N.subgroupOf SInf with hK
  haveI : Fintype K := Fintype.ofFinite _
  have hcardK' : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card, hcardK]
  obtain ⟨ξ, hξ⟩ := Fintype.exists_ne_of_one_lt_card
    (by omega : 1 < Fintype.card K) 1
  have hsq : ξ * ξ = 1 := by
    have h := pow_card_eq_one (G := K) (x := ξ)
    rw [hcardK'] at h
    rw [← pow_two, h]
  have hdichot : ∀ z : K, z = 1 ∨ z = ξ := by
    intro z
    by_contra hcon
    push Not at hcon
    have hcard3 : 3 ≤ Fintype.card K := by
      have hsub : ({1, ξ, z} : Finset K) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hc3 : ({1, ξ, z} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simpa using fun h => hcon.2 h.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          push Not
          exact ⟨fun h => hξ h.symm, fun h => hcon.1 h.symm⟩
      calc 3 = ({1, ξ, z} : Finset K).card := hc3.symm
        _ ≤ Finset.univ.card := Finset.card_le_card hsub
        _ = Fintype.card K := Finset.card_univ
    omega
  -- the Co3-level involution
  set x : Co3 := ξ.1.1 with hx
  have hxN : x ∈ N := Subgroup.mem_subgroupOf.mp ξ.2
  have hxS : x ∈ SInf := ξ.1.2
  have hxne : x ≠ 1 := by
    intro hcon
    apply hξ
    apply Subtype.ext
    apply Subtype.ext
    exact hcon
  have hxsq : x * x = 1 := by
    have h := congrArg (fun z : K => z.1.1) hsq
    simpa [hx, Subgroup.coe_mul] using h
  have hxfix : x.1 inf = inf := by
    have h := MulAction.mem_stabilizer_iff.mp hxS
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
  -- x commutes with every member of the stabilizer
  have hcomm : ∀ s : Co3, s ∈ SInf → s * x * s⁻¹ = x := by
    intro s hs
    have hnorm : K.Normal := hN.subgroupOf SInf
    have hξK : ξ.1 ∈ K := ξ.2
    have hconj : (⟨s, hs⟩ : SInf) * ξ.1 * (⟨s, hs⟩ : SInf)⁻¹ ∈ K :=
      hnorm.conj_mem ξ.1 hξK ⟨s, hs⟩
    rcases hdichot ⟨_, hconj⟩ with h1 | h1
    · exfalso
      apply hxne
      have hv := congrArg (fun z : K => z.1.1) h1
      simp only at hv
      have hv' : s * x * s⁻¹ = 1 := by
        simpa [hx, Subgroup.coe_mul] using hv
      have hx1 : x = s⁻¹ * (s * x * s⁻¹) * s := by
        group
      rw [hv'] at hx1
      simpa using hx1
    · have hv := congrArg (fun z : K => z.1.1) h1
      simpa [hx, Subgroup.coe_mul] using hv
  -- hence with the transitive lifted McL: x is determined below inf
  have hxbelow : ∀ {v : Fin 276}, v.val < 275 → x.1 v = v →
      ∀ {w : Fin 276}, w.val < 275 → x.1 w = w := by
    intro v hv hfixv w hw
    obtain ⟨m, hm⟩ := exists_lift_map_below hv hw
    have hsmem : mclToCo3 m ∈ SInf := M_le_SInf (mclToCo3_mem m)
    have hcm := hcomm (mclToCo3 m) hsmem
    have hmul : (mclToCo3 m) * x = x * (mclToCo3 m) :=
      mul_inv_eq_iff_eq_mul.mp hcm
    have hpt := congrArg (fun z : Co3 => z.1 v) hmul
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply] at hpt
    rw [hfixv] at hpt
    have hlift : (mclToCo3 m).1 v = liftHom m.1 v := rfl
    rw [hlift, hm] at hpt
    exact hpt.symm
  -- an involution cannot move all 275 points below inf
  have hmoved := even_moved_of_involution x.1 (by
    intro v
    have h := congrArg (fun z : Co3 => z.1 v) hxsq
    simpa [Subgroup.coe_mul] using h)
  by_cases hfixsome : ∃ v : Fin 276, v.val < 275 ∧ x.1 v = v
  · obtain ⟨v, hv, hfixv⟩ := hfixsome
    apply hxne
    apply Subtype.ext
    apply Equiv.ext
    intro w
    by_cases hw : w.val < 275
    · exact hxbelow hv hfixv hw
    · have h275 : (inf : Fin 276).val = 275 := rfl
      have hweq : w = inf := Fin.ext (by have := w.isLt; omega)
      rw [hweq, hxfix]
      rfl
  · push Not at hfixsome
    have hmovedset : Finset.univ.filter
        (fun v : Fin 276 => x.1 v ≠ v) = belowSet := by
      ext v
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, hmove⟩
        by_contra hcon
        have hvinf : v = inf := by
          have hval : ¬ v.val < 275 := by
            intro hlt
            apply hcon
            simp [belowSet, hlt]
          have h275 : (inf : Fin 276).val = 275 := rfl
          exact Fin.ext (by have := v.isLt; omega)
        rw [hvinf] at hmove
        exact hmove hxfix
      · intro hv
        have hval : v.val < 275 := by
          simpa [belowSet] using hv
        exact ⟨Finset.mem_univ _, hfixsome v hval⟩
    rw [hmovedset, belowSet_card] at hmoved
    exact (by decide : ¬ Even 275) hmoved

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup Co3) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  have horbit := normal_orbit_inf_eq_univ N hN hnN hp
  haveI : IsSimpleGroup MInCo3 := isSimpleGroup_M
  have hnormal : (N.subgroupOf MInCo3).Normal := hN.subgroupOf MInCo3
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcardN := card_normal_eq_276_mul_stab N horbit
    rw [card_stabInN_eq] at hcardN
    have hle := stab_card_le_two N hb
    have hpos : 0 < Nat.card (N.subgroupOf SInf) := Nat.card_pos
    have hor : Nat.card (N.subgroupOf SInf) = 1 ∨
        Nat.card (N.subgroupOf SInf) = 2 := by omega
    rcases hor with h | h
    · apply regular_case_absurd N hN horbit
      rw [hcardN, h]
    · exact case552_absurd N hN h
  · exact top_case N hN horbit ht

theorem nontrivial_Co3 : Nontrivial Co3 := by
  refine ⟨⟨⟨co3f, co3f_mem⟩, 1, ?_⟩⟩
  intro h
  have h' := congrArg (fun g : Co3 => g.1 inf) h
  revert h'
  show ¬ (co3f inf = (1 : Equiv.Perm (Fin 276)) inf)
  decide

/-- The third Conway group `Co3` is simple. -/
theorem simple_co3 : IsSimpleGroup Co3 :=
  { toNontrivial := nontrivial_Co3
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end Co3Simplicity
end Sporadic

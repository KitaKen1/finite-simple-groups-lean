/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.SuzSimplicity

/-!
# Simplicity of `Suz`: the regular case and the main theorem
-/

namespace Sporadic
namespace SuzSimplicity

open Equiv SuzGraph SuzGroup SuzWords SuzDescent

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_zero (N : Subgroup SuzT)
    (hb : N.subgroupOf SStabSub = ⊥)
    {m : SuzT} (hmN : m ∈ N) (hfix : m.1 0 = 0) : m = 1 := by
  have hmS : m ∈ SStabSub := by
    rw [MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : SStabSub) ∈ N.subgroupOf SStabSub :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

theorem orderOf_conj_eq (s x : SuzT) :
    orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

/-- Stabilizer members moving any 416-part vertex to any other,
restated with adjacency-to-zero hypotheses. -/
private theorem stab_nbr_witness (p q : Fin 1782)
    (hp : p ∈ suzNbrs 0) (hq : q ∈ suzNbrs 0) :
    ∃ s : SuzT, s.1 0 = 0 ∧ s.1 p = q :=
  stab_seg_witness p q (seg416_of_adj_zero (mem_suzNbrs.mp hp))
    (seg416_of_adj_zero (mem_suzNbrs.mp hq))

private theorem stab_far_witness (p q : Fin 1782)
    (hp : p ∉ suzNbrs 0) (hp0 : p ≠ 0)
    (hq : q ∉ suzNbrs 0) (hq0 : q ≠ 0) :
    ∃ s : SuzT, s.1 0 = 0 ∧ s.1 p = q :=
  stab_fam_witness p q
    (fam_of_not_adj_zero (not_adj_of_not_mem hp) hp0)
    (fam_of_not_adj_zero (not_adj_of_not_mem hq) hq0)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 51200000 in
-- The 1783-point divisor scan and the suborbit counts need generous
-- elaboration limits.
/--
A regular normal subgroup of order `1782` is impossible: the order-11
count would be `416`, `1365`, or `1781`, but the unique Sylow
11-subgroup (of order `11`) can hold at most `10` order-11 elements.
-/
theorem regular_case_absurd (N : Subgroup SuzT) (hN : N.Normal)
    (hb : N.subgroupOf SStabSub = ⊥) (hcard : Nat.card N = 1782) :
    False := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hF : Fintype.card N = 1782 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨z0, hz0⟩ :=
    exists_prime_orderOf_dvd_card (G := N) 11 (by rw [hF]; norm_num)
  set K := Finset.univ.filter (fun n : N => orderOf n = 11) with hK
  have hz0K : z0 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz0⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : Sylow 11 N, ∀ Q : Sylow 11 N, Q = P0 := by
    have hmod := card_sylow_modEq_one 11 N
    have hmod' : Nat.card (Sylow 11 N) % 11 = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have hdvd : Nat.card (Sylow 11 N) ∣ 1782 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 11 N))
      refine (P.card_dvd_index).trans ?_
      exact Dvd.intro_left _ (by rw [P.1.card_mul_index, hcard])
    have hle : Nat.card (Sylow 11 N) ≤ 1782 :=
      Nat.le_of_dvd (by norm_num) hdvd
    have hforce : ∀ k < 1783, k ∣ 1782 → k % 11 = 1 → k = 1 := by
      decide
    have hn11 : Nat.card (Sylow 11 N) = 1 :=
      hforce _ (Nat.lt_succ_of_le hle) hdvd hmod'
    rw [Nat.card_eq_one_iff_exists] at hn11
    exact hn11
  have hmemP0 : ∀ n : N, orderOf n = 11 → n ∈ P0.1 := by
    intro n hn
    have hz : IsPGroup 11 (Subgroup.zpowers n) := by
      apply IsPGroup.of_card
      rw [Nat.card_zpowers, hn, pow_one]
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    have hQP := hP0 Q
    subst hQP
    exact hQ (Subgroup.mem_zpowers n)
  have hcardP0 : Nat.card P0.1 ≤ 11 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P0.2
    have hdvdP : Nat.card P0.1 ∣ 1782 := by
      simpa [Nat.card_eq_fintype_card, hF] using
        Subgroup.card_subgroup_dvd_card P0.1
    rw [hn] at hdvdP
    have hn1 : n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact absurd ((pow_dvd_pow 11 hgt).trans hdvdP) (by decide)
    calc Nat.card P0.1 = 11 ^ n := hn
      _ ≤ 11 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
      _ = 11 := by norm_num
  have hKcard : K.card ≤ 11 := by
    have hsub : K ⊆ Finset.univ.filter (fun n : N => n ∈ P0.1) := by
      intro n hn
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hmemP0 n (Finset.mem_filter.mp hn).2⟩
    have hfil : (Finset.univ.filter (fun n : N => n ∈ P0.1)).card =
        Nat.card P0.1 := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    calc K.card
        ≤ (Finset.univ.filter (fun n : N => n ∈ P0.1)).card :=
          Finset.card_le_card hsub
      _ = Nat.card P0.1 := hfil
      _ ≤ 11 := hcardP0
  have hphi_inj : ∀ n m : N, n.1.1 0 = m.1.1 0 → n = m := by
    intro n m h
    have hmem : (m.1⁻¹ * n.1) ∈ N := N.mul_mem (N.inv_mem m.2) n.2
    have hfix : (m.1⁻¹ * n.1).1 0 = 0 := by
      change (m.1.1⁻¹ * n.1.1) 0 = 0
      rw [Equiv.Perm.mul_apply, h, perm_inv_apply_self]
    have := eq_one_of_fixes_zero N hb hmem hfix
    have hmn : m.1⁻¹ * n.1 = 1 := this
    have : n.1 = m.1 := by
      rw [← one_mul n.1, ← mul_inv_cancel m.1, mul_assoc, hmn, mul_one]
    exact Subtype.ext this
  have hK_moves : ∀ n : N, n ∈ K → n.1.1 0 ≠ 0 := by
    intro n hn h
    have h1 : n.1 = 1 := eq_one_of_fixes_zero N hb n.2 h
    have : orderOf n = 11 := (Finset.mem_filter.mp hn).2
    have hn1 : n = 1 := Subtype.ext h1
    rw [hn1, orderOf_one] at this
    norm_num at this
  have hconj : ∀ (s : SuzT), s.1 0 = 0 → ∀ n : N, n ∈ K →
      ∃ m : N, m ∈ K ∧ m.1.1 0 = s.1 (n.1.1 0) := by
    intro s hs n hn
    have hmem : s * n.1 * s⁻¹ ∈ N := hN.conj_mem n.1 n.2 s
    refine ⟨⟨s * n.1 * s⁻¹, hmem⟩, ?_, ?_⟩
    · rw [hK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have horder : orderOf (⟨s * n.1 * s⁻¹, hmem⟩ : N) =
          orderOf (s * n.1 * s⁻¹) :=
        (orderOf_injective N.subtype N.subtype_injective _).symm
      have horder' : orderOf (n : N) = orderOf n.1 :=
        (orderOf_injective N.subtype N.subtype_injective _).symm
      rw [horder, orderOf_conj_eq]
      rw [← horder']
      exact (Finset.mem_filter.mp hn).2
    · change (s.1 * n.1.1 * s.1⁻¹) 0 = s.1 (n.1.1 0)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      congr 2
      conv_lhs => rw [show (0 : Fin 1782) = s.1 0 from hs.symm]
      exact perm_inv_apply_self _ _
  set Kimg := K.image (fun n : N => n.1.1 0) with hKimg
  have hcard_eq : Kimg.card = K.card := by
    rw [hKimg]
    apply Finset.card_image_of_injOn
    intro n _ m _ h
    exact hphi_inj n m h
  have hclose_nbr : ∀ x ∈ Kimg, x ∈ suzNbrs 0 →
      ∀ y ∈ suzNbrs 0, y ∈ Kimg := by
    intro x hx hxn y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs0, hsx⟩ := stab_nbr_witness x y hxn hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs0 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hclose_far : ∀ x ∈ Kimg, x ∉ suzNbrs 0 → x ≠ 0 →
      ∀ y, y ∉ suzNbrs 0 → y ≠ 0 → y ∈ Kimg := by
    intro x hx hxn hx0 y hy hy0
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs0, hsx⟩ := stab_far_witness x y hxn hx0 hy hy0
    obtain ⟨m, hmK, hm⟩ := hconj s hs0 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hKimg0 : (0 : Fin 1782) ∉ Kimg := by
    intro h
    obtain ⟨n, hnK, hn⟩ := Finset.mem_image.mp h
    exact hK_moves n hnK hn
  have hz0img : z0.1.1 0 ∈ Kimg := by
    rw [hKimg]
    exact Finset.mem_image_of_mem _ hz0K
  by_cases hA : ∃ x ∈ Kimg, x ∈ suzNbrs 0
  · by_cases hB : ∃ x ∈ Kimg, x ∉ suzNbrs 0 ∧ x ≠ 0
    · have hAll : Kimg = Finset.univ.erase 0 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          exact Finset.mem_erase.mpr
            ⟨fun h => hKimg0 (h ▸ hy), Finset.mem_univ _⟩
        · intro hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          by_cases hyn : y ∈ suzNbrs 0
          · obtain ⟨x, hx, hxn⟩ := hA
            exact hclose_nbr x hx hxn y hyn
          · obtain ⟨x, hx, hxn, hx0⟩ := hB
            exact hclose_far x hx hxn hx0 y hyn hy0
      rw [hAll] at hcard_eq
      have hcount : K.card = 1781 := by
        rw [← hcard_eq]
        decide +kernel
      omega
    · push Not at hB
      have hAll : Kimg = suzNbrs 0 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          by_contra hyn
          have hy0 : y ≠ 0 := fun h => hKimg0 (h ▸ hy)
          exact hy0 (hB y hy hyn)
        · intro hy
          obtain ⟨x, hx, hxn⟩ := hA
          exact hclose_nbr x hx hxn y hy
      rw [hAll] at hcard_eq
      have hcount : K.card = 416 := by
        rw [← hcard_eq]
        decide +kernel
      omega
  · push Not at hA
    have hz0n : z0.1.1 0 ∉ suzNbrs 0 := hA _ hz0img
    have hz00 : z0.1.1 0 ≠ 0 := hK_moves z0 hz0K
    have hAll : Kimg = (Finset.univ.erase 0) \ suzNbrs 0 := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        have hy0 : y ≠ 0 := fun h => hKimg0 (h ▸ hy)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, hA y hy⟩
      · intro hy
        obtain ⟨hy', hyn⟩ := Finset.mem_sdiff.mp hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy').1
        exact hclose_far _ hz0img hz0n hz00 y hyn hy0
    rw [hAll] at hcard_eq
    have hcount : K.card = 1365 := by
      rw [← hcard_eq]
      decide +kernel
    omega

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup SuzT) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  have horbit := normal_orbit_zero_eq_univ N hN hnN hp
  have hcardN := card_normal_eq_1782_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  haveI : IsSimpleGroup SStabSub := isSimpleGroup_SStab
  have hnormal : (N.subgroupOf SStabSub).Normal := hN.subgroupOf SStabSub
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcard1782 : Nat.card N = 1782 := by
      rw [hcardN, hb, Subgroup.card_bot]
    exact regular_case_absurd N hN hb hcard1782
  · have hcardS : Nat.card (N.subgroupOf SStabSub) = 251596800 := by
      rw [ht, Subgroup.card_top]
      exact card_SStab
    have hcard : Nat.card N = Nat.card SuzT := by
      rw [hcardN, hcardS, SuzCardinality.card_Suz]
    exact Subgroup.eq_top_of_card_eq N hcard

set_option maxHeartbeats 51200000 in
-- The first generator moves a point.
set_option maxRecDepth 400000 in
theorem suza_moves : ∃ x : Fin 1782, SuzPerm.suza x ≠ x := by
  decide +kernel

theorem nontrivial_Suz : Nontrivial SuzT := by
  obtain ⟨x, hx⟩ := suza_moves
  refine ⟨⟨⟨SuzPerm.suza, suza_mem⟩, 1, ?_⟩⟩
  intro h
  apply hx
  have := congrArg (fun g : SuzT => g.1 x) h
  simpa using this

/-- The Suzuki group `Suz` is simple. -/
theorem simple_Suz : IsSimpleGroup SuzT :=
  { toNontrivial := nontrivial_Suz
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end SuzSimplicity
end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, high
reasoning).
-/
import FiniteSimpleGroups.Sporadic.He.S0Suborbits
import FiniteSimpleGroups.Sporadic.He.SimplicityLemmas

/-!
# Simplicity of the S0 = Sp4(4) layer

`S0` acts on its 136-point orbit `Y = orbit0Set` (the S0 chain's level-0
orbit).  The chain base `(33, 37, 38, 39)` lies inside `Y`, so the
trivial final stabilizer makes the `Y`-action faithful; the stabilizer
of `33` has exactly three orbits on `Y` (sizes `1 + 60 + 75`, with
`61 ∤ 136` and `76 ∤ 136`), so the action is primitive; a nontrivial
normal subgroup is then transitive on `Y`, has order divisible by
`136 = 8·17`, and `17² ∤ 979200` puts every order-17 element — in
particular both generators — inside it.
-/

namespace Sporadic
namespace He
namespace S0

open MulAction Subgroup Pointwise HeLemmas

set_option Elab.async false
set_option maxRecDepth 1000000
-- Element-order and orbit certificates walk full 2058-point data by
-- `decide`; give the whole module the certificate-layer budget rather
-- than leaving borderline declarations at the 200000 default.
set_option maxHeartbeats 819200000

/-! ## Permutation helpers -/

theorem perm_apply_inv_self (f : Perm2058) (x : Fin 2058) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Perm2058) (x : Fin 2058) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## The 136-point orbit as a type -/

/-- `Y` as a type: the coercion of the level-0 orbit Finset. -/
abbrev Ypt : Type := ↥orbit0Set

/-- The base point `33` of `Y`. -/
def yb : Ypt := ⟨(33 : Fin 2058), base_mem_Y⟩

instance : MulAction K0T Ypt where
  smul g z := ⟨(g : Perm2058) z.1, by
    have hz : (z.1 : Fin 2058) ∈ orbit K0T ((33 : Fin 2058)) := by
      rw [orbit_eq0]
      exact Finset.mem_coe.mpr z.2
    obtain ⟨h, hh⟩ := hz
    have hmem : g • (z.1 : Fin 2058) ∈ orbit K0T (33 : Fin 2058) := by
      refine ⟨g * h, ?_⟩
      show (g * h) • (33 : Fin 2058) = g • (z.1 : Fin 2058)
      rw [mul_smul]
      exact congrArg (fun w => g • w) hh
    rw [orbit_eq0] at hmem
    exact Finset.mem_coe.mp hmem⟩
  one_smul z := Subtype.ext rfl
  mul_smul g h z := Subtype.ext rfl

theorem ypt_smul_val (g : K0T) (z : Ypt) :
    (g • z).1 = (g : Perm2058) z.1 := rfl

theorem card_Ypt : Nat.card Ypt = 136 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_Y

instance : IsPretransitive K0T Ypt := by
  refine ⟨fun x y => ?_⟩
  have hx : T0 x.1 (33 : Fin 2058) = x.1 := T0_maps x.1 x.2
  have hy : T0 y.1 (33 : Fin 2058) = y.1 := T0_maps y.1 y.2
  refine ⟨⟨T0 y.1, T0_memK y.1⟩ * (⟨T0 x.1, T0_memK x.1⟩)⁻¹, ?_⟩
  apply Subtype.ext
  rw [ypt_smul_val]
  set t := T0 x.1 with ht
  have h33 : t⁻¹ x.1 = (33 : Fin 2058) := by
    conv_lhs => rw [← hx]
    exact perm_inv_apply_self t _
  show (T0 y.1 * t⁻¹) x.1 = y.1
  rw [Equiv.Perm.mul_apply, h33]
  exact hy

instance : FaithfulSMul K0T Ypt := by
  refine ⟨fun {g h} H => ?_⟩
  have hw : ∀ b : Fin 2058, b ∈ orbit0Set →
      (g : Perm2058) b = (h : Perm2058) b := by
    intro b hb
    exact congrArg Subtype.val (H ⟨b, hb⟩)
  have hfix : ∀ b : Fin 2058, b ∈ orbit0Set →
      ((h⁻¹ * g : K0T) : Perm2058) b = b := by
    intro b hb
    show ((h⁻¹ : K0T) : Perm2058) ((g : Perm2058) b) = b
    rw [hw b hb]
    exact perm_inv_apply_self _ _
  have key : ((h⁻¹ * g : K0T) : Perm2058) = 1 :=
    fixes_base_eq_one _ (h⁻¹ * g).2
      (hfix _ base_mem_Y) (hfix _ base1_mem_Y)
      (hfix _ base2_mem_Y) (hfix _ base3_mem_Y)
  have : (h⁻¹ * g : K0T) = 1 := Subtype.ext key
  exact (inv_mul_eq_one.mp this).symm

/-! ## The stabilizer bridge and the three suborbits -/

theorem stab_ypt_eq :
    stabilizer K0T yb = stabilizer K0T (33 : Fin 2058) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  constructor
  · intro hg
    have := congrArg Subtype.val hg
    simpa [ypt_smul_val, Subgroup.smul_def, Equiv.Perm.smul_def, yb]
      using this
  · intro hg
    apply Subtype.ext
    simpa [ypt_smul_val, Subgroup.smul_def, Equiv.Perm.smul_def, yb]
      using hg

theorem stab_orbit_eq (x : Fin 2058) :
    orbit (stabilizer K0T (33 : Fin 2058)) x = orbit K1T x := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨stabEquiv0 g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨stabEquiv0.symm g, rfl⟩

/-- Orbits inside the subtype agree with ambient orbits. -/
theorem orbit_ypt_iff (H : Subgroup K0T) (x z : Ypt) :
    z ∈ orbit H x ↔ z.1 ∈ orbit H x.1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, Subtype.ext hs⟩

/-- The 60-point suborbit, inside the subtype. -/
def deltaY : Set Ypt := {z : Ypt | z.1 ∈ orbit1Set}

/-- The 75-point suborbit, inside the subtype. -/
def gammaY : Set Ypt := {z : Ypt | z.1 ∈ gammaYSet}

theorem orbit_deltaY' : ∀ x ∈ deltaY,
    orbit (stabilizer K0T yb) x = deltaY := by
  intro x hx
  ext z
  rw [orbit_ypt_iff, stab_ypt_eq, stab_orbit_eq,
    orbit_deltaY_of_mem x.1 hx]
  exact ⟨fun hh => Finset.mem_coe.mp hh, fun hh => Finset.mem_coe.mpr hh⟩

theorem orbit_gammaY' : ∀ x ∈ gammaY,
    orbit (stabilizer K0T yb) x = gammaY := by
  intro x hx
  ext z
  rw [orbit_ypt_iff, stab_ypt_eq, stab_orbit_eq,
    orbit_gammaY_of_mem x.1 hx]
  exact ⟨fun hh => Finset.mem_coe.mp hh, fun hh => Finset.mem_coe.mpr hh⟩

/-- The subtype suborbit is equinumerous with its ambient Finset. -/
def deltaYEquiv : ↥deltaY ≃ ↥orbit1Set where
  toFun w := ⟨w.1.1, w.2⟩
  invFun v :=
    ⟨⟨v.1, mem_orbit0.mpr (orbit1_sub_Y v.1 (mem_orbit1.mp v.2))⟩, v.2⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v := rfl

def gammaYEquiv : ↥gammaY ≃ ↥gammaYSet where
  toFun w := ⟨w.1.1, w.2⟩
  invFun v :=
    ⟨⟨v.1, mem_orbit0.mpr (gammaY_sub_Y v.1 (mem_gammaY.mp v.2))⟩, v.2⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv v := rfl

theorem ncard_deltaY : deltaY.ncard = 60 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr deltaYEquiv,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_deltaY

theorem ncard_gammaY : gammaY.ncard = 75 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr gammaYEquiv,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_gammaY

instance s0_isPreprimitive : IsPreprimitive K0T Ypt := by
  refine isPreprimitive_of_three_suborbits (a := yb)
    (Δ := deltaY) (Γ := gammaY) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Set.eq_univ_of_forall
    intro z
    rcases ysuborbit_cover_pt z.1 (mem_orbit0.mp z.2) with h | h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h))
    · exact Set.mem_insert_of_mem _ (Or.inl (mem_orbit1.mpr h))
    · exact Set.mem_insert_of_mem _ (Or.inr (mem_gammaY.mpr h))
  · exact fun hh => base_notin_orbit1 hh
  · exact fun hh => base_notin_gammaY hh
  · exact orbit_deltaY'
  · exact orbit_gammaY'
  · rw [ncard_deltaY, card_Ypt]
    decide
  · rw [ncard_gammaY, card_Ypt]
    decide

/-! ## The generators have order 17 -/

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

set_option maxHeartbeats 819200000 in
private theorem s0a_pow17B :
    SimsChain.permEqB 2058 (s0a ^ 17) 1 = true := by
  decide +kernel

set_option maxHeartbeats 819200000 in
private theorem s0b_pow17B :
    SimsChain.permEqB 2058 (s0b ^ 17) 1 = true := by
  decide +kernel

theorem s0a_pow17 : s0a ^ 17 = 1 := SimsChain.permEqB_sound s0a_pow17B

theorem s0b_pow17 : s0b ^ 17 = 1 := SimsChain.permEqB_sound s0b_pow17B

set_option maxHeartbeats 819200000 in
private theorem s0a_ne_oneB :
    SimsChain.permEqB 2058 s0a 1 = false := by
  decide +kernel

set_option maxHeartbeats 819200000 in
private theorem s0b_ne_oneB :
    SimsChain.permEqB 2058 s0b 1 = false := by
  decide +kernel

set_option maxHeartbeats 819200000 in
private theorem one_eq_oneB :
    SimsChain.permEqB 2058 (1 : Perm2058) 1 = true := by
  decide +kernel

theorem s0a_ne_one : s0a ≠ 1 := by
  intro h
  have := s0a_ne_oneB
  rw [h, one_eq_oneB] at this
  exact absurd this (by decide)

theorem s0b_ne_one : s0b ≠ 1 := by
  intro h
  have := s0b_ne_oneB
  rw [h, one_eq_oneB] at this
  exact absurd this (by decide)

theorem orderOf_s0a : orderOf s0a = 17 := orderOf_eq_prime s0a_pow17 s0a_ne_one

theorem orderOf_s0b : orderOf s0b = 17 := orderOf_eq_prime s0b_pow17 s0b_ne_one

/-- The first generator, viewed inside the subgroup. -/
def gA : K0T := ⟨s0a, s0a_mem⟩

/-- The second generator, viewed inside the subgroup. -/
def gB : K0T := ⟨s0b, s0b_mem⟩

theorem orderOf_gA : orderOf gA = 17 := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_s0a

theorem orderOf_gB : orderOf gB = 17 := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_s0b

theorem closure_gens : Subgroup.closure ({gA, gB} : Set K0T) = ⊤ := by
  have key : ∀ (x : Perm2058) (hx : x ∈ K0),
      (⟨x, hx⟩ : K0T) ∈ Subgroup.closure ({gA, gB} : Set K0T) := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun y hy =>
        (⟨y, hy⟩ : K0T) ∈ Subgroup.closure ({gA, gB} : Set K0T))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp [gA])
      · exact Subgroup.subset_closure (by simp [gB])
    · exact Subgroup.one_mem _
    · intro y z _ _ ihy ihz
      exact Subgroup.mul_mem _ ihy ihz
    · intro y _ ihy
      exact Subgroup.inv_mem _ ihy
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  exact key x hx

/-! ## Simplicity -/

theorem sq17_not_dvd : ¬ (17 ^ 2 ∣ Nat.card K0T) := by
  rw [show Nat.card K0T = 979200 from card_eq]
  decide

theorem normal_eq_bot_or_eq_top (N : Subgroup K0T) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  haveI := hN
  haveI : IsPretransitive N Ypt :=
    isPretransitive_of_normal_of_ne_bot N hbot
  have h136 : (136 : ℕ) ∣ Nat.card N := by
    have := card_dvd_card_of_pretransitive (N := N) (X := Ypt) yb
    rwa [card_Ypt] at this
  have h17 : (17 : ℕ) ∣ Nat.card N := dvd_trans (by decide) h136
  rw [← top_le_iff, ← closure_gens, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact mem_of_orderOf_eq_prime (p := 17) N h17 sq17_not_dvd orderOf_gA
  · exact mem_of_orderOf_eq_prime (p := 17) N h17 sq17_not_dvd orderOf_gB

theorem nontrivial_sub : Nontrivial K0T := by
  refine ⟨⟨gA, 1, ?_⟩⟩
  intro h
  exact s0a_ne_one (congrArg Subtype.val h)

/-- **The Sp4(4) layer is simple.** -/
theorem simple_S0 : IsSimpleGroup S0Subgroup :=
  letI := nontrivial_sub
  { exists_pair_ne := nontrivial_sub.exists_pair_ne
    eq_bot_or_eq_top_of_normal := fun N hN => normal_eq_bot_or_eq_top N hN }

end S0
end He
end Sporadic

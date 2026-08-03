/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, high
reasoning).
-/
import FiniteSimpleGroups.Sporadic.He.Suborbits
import FiniteSimpleGroups.Sporadic.He.S0Simplicity

/-!
# Simplicity of He

The rank-5 action on 2058 points is primitive by pure arithmetic: the
stabilizer of `0` has suborbits `425, 1360, 136, 136`, and no proper
nonempty union sum plus one divides `2058`.  A nontrivial normal
subgroup `N` is therefore transitive, and `|N| = 2058·|N ∩ Stab(0)|`.
The stabilizer contains the simple `S0 = Sp4(4)` with index 2, so
either

* `S0 ≤ N`: then `|N| ≥ |He|/2`, so `N` has index at most 2; but
  `He = ⟨b, ab⟩` with `b` of order 7 and `ab` of order 17, both odd,
  so an index-2 quotient would kill both generators.  `N = ⊤`.
* `N ∩ S0 = ⊥`: then `|N ∩ Stab(0)| ≤ [Stab(0) : S0] = 2`, so
  `|N| ∈ {2058, 4116}`, whose Sylow-7 count is forced to 1; the unique
  Sylow 7-subgroup (order 343) is characteristic in `N`, hence normal
  in `He` — but a nontrivial normal subgroup is transitive and
  `2058 ∤ 343`.  Contradiction.
-/

namespace Sporadic
namespace He

open MulAction Subgroup Pointwise HeLemmas

set_option Elab.async false
set_option maxRecDepth 1000000
-- Element-order and orbit certificates walk full 2058-point data by
-- `decide`; give the whole module the certificate-layer budget rather
-- than leaving borderline declarations at the 200000 default.
set_option maxHeartbeats 819200000

/-! ### Transitivity of He on the 2058 points -/

set_option maxHeartbeats 819200000 in
-- The level-0 orbit is everything.
theorem inOrb0_all : ∀ z : Fin 2058, inOrb0 z = true := by
  decide +kernel

instance he_isPretransitive : IsPretransitive K0T (Fin 2058) := by
  have hall : ∀ z : Fin 2058, z ∈ orbit K0T (0 : Fin 2058) := by
    intro z
    rw [orbit_eq0]
    exact Finset.mem_coe.mpr (mem_orbit0.mpr (inOrb0_all z))
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg⟩ := hall x
  obtain ⟨h, hh⟩ := hall y
  simp only [] at hg hh
  refine ⟨h * g⁻¹, ?_⟩
  rw [mul_smul, ← hg, inv_smul_smul, hh]

/-- The stabilizer of `0` and the level-1 chain subgroup have the same
orbits: `stabEquiv0` keeps the underlying permutation. -/
theorem stab_orbit_eq (x : Fin 2058) :
    orbit (stabilizer K0T (0 : Fin 2058)) x = orbit K1T x := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨stabEquiv0 g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨stabEquiv0.symm g, rfl⟩

/-! ### Primitivity: the five suborbits -/

instance he_isPreprimitive : IsPreprimitive K0T (Fin 2058) := by
  have hcard : Nat.card (Fin 2058) = 2058 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  refine isPreprimitive_of_five_suborbits (a := (0 : Fin 2058))
    (S1 := (↑orbit1Set : Set (Fin 2058)))
    (S2 := (↑gamma1Set : Set (Fin 2058)))
    (S3 := (↑gamma2Set : Set (Fin 2058)))
    (S4 := (↑gamma3Set : Set (Fin 2058)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Set.eq_univ_of_forall
    intro z
    rcases suborbit_cover_pt z with h | h | h | h | h
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · exact Set.mem_insert_of_mem _
        (Or.inl (Finset.mem_coe.mpr (mem_orbit1.mpr h)))
    · exact Set.mem_insert_of_mem _
        (Or.inr (Or.inl (Finset.mem_coe.mpr (mem_gamma1.mpr h))))
    · exact Set.mem_insert_of_mem _
        (Or.inr (Or.inr (Or.inl (Finset.mem_coe.mpr (mem_gamma2.mpr h)))))
    · exact Set.mem_insert_of_mem _
        (Or.inr (Or.inr (Or.inr (Finset.mem_coe.mpr (mem_gamma3.mpr h)))))
  · simpa using zero_notin_orbit1
  · simpa using zero_notin_gamma1
  · simpa using zero_notin_gamma2
  · simpa using zero_notin_gamma3
  · intro x hx
    rw [stab_orbit_eq]
    exact orbit_delta_of_mem x (Finset.mem_coe.mp hx)
  · intro x hx
    rw [stab_orbit_eq]
    exact orbit_gamma1_of_mem x (Finset.mem_coe.mp hx)
  · intro x hx
    rw [stab_orbit_eq]
    exact orbit_gamma2_of_mem x (Finset.mem_coe.mp hx)
  · intro x hx
    rw [stab_orbit_eq]
    exact orbit_gamma3_of_mem x (Finset.mem_coe.mp hx)
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma1_disj_orbit1 z
      ⟨mem_orbit1.mp (Finset.mem_coe.mp hz1),
        mem_gamma1.mp (Finset.mem_coe.mp hz2)⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma2_disj_orbit1 z
      ⟨mem_orbit1.mp (Finset.mem_coe.mp hz1),
        mem_gamma2.mp (Finset.mem_coe.mp hz2)⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma3_disj_orbit1 z
      ⟨mem_orbit1.mp (Finset.mem_coe.mp hz1),
        mem_gamma3.mp (Finset.mem_coe.mp hz2)⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma1_disj_gamma2 z
      ⟨mem_gamma1.mp (Finset.mem_coe.mp hz1),
        mem_gamma2.mp (Finset.mem_coe.mp hz2)⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma1_disj_gamma3 z
      ⟨mem_gamma1.mp (Finset.mem_coe.mp hz1),
        mem_gamma3.mp (Finset.mem_coe.mp hz2)⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    exact gamma2_disj_gamma3 z
      ⟨mem_gamma2.mp (Finset.mem_coe.mp hz1),
        mem_gamma3.mp (Finset.mem_coe.mp hz2)⟩
  · intro s hs
    simp only [Set.ncard_coe_finset, card_delta, card_gamma1, card_gamma2,
      card_gamma3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [hcard]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals decide

/-! ### The point stabilizer: `card K1 = 1958400`, `[K1 : S0] = 2` -/

theorem card_K1 : Nat.card K1T = 1958400 := by
  rw [card_level1, card_level2, card_level3, card_level4, card_level5]

/-- The Sp4(4) layer, as a subgroup of `K1`. -/
def S0K1 : Subgroup K1T := S0.S0Subgroup.subgroupOf K1

theorem card_S0K1 : Nat.card S0K1 = 979200 :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe S0.S0_le_K1).toEquiv).trans
    S0.card_eq

theorem index_S0K1 : S0K1.index = 2 := by
  have h := Subgroup.card_mul_index S0K1
  rw [card_S0K1, card_K1] at h
  omega

/-! ### Generator orders -/

set_option maxHeartbeats 819200000 in
private theorem heb_pow7B :
    SimsChain.permEqB 2058 (heb ^ 7) 1 = true := by
  decide +kernel

set_option maxHeartbeats 819200000 in
private theorem heab_pow17B :
    SimsChain.permEqB 2058 ((hea * heb) ^ 17) 1 = true := by
  decide +kernel

theorem heb_pow7 : heb ^ 7 = 1 := SimsChain.permEqB_sound heb_pow7B

theorem heab_pow17 : (hea * heb) ^ 17 = 1 :=
  SimsChain.permEqB_sound heab_pow17B

set_option maxHeartbeats 819200000 in
private theorem hea_ne_oneB :
    SimsChain.permEqB 2058 hea 1 = false := by
  decide +kernel

set_option maxHeartbeats 819200000 in
private theorem he_one_eq_oneB :
    SimsChain.permEqB 2058 (1 : Perm2058) 1 = true := by
  decide +kernel

theorem hea_ne_one : hea ≠ 1 := by
  intro h
  have := hea_ne_oneB
  rw [h, he_one_eq_oneB] at this
  exact absurd this (by decide)

/-- The generators, viewed inside the subgroup. -/
def gA : K0T := ⟨hea, hea_mem⟩

/-- The second generator, viewed inside the subgroup. -/
def gB : K0T := ⟨heb, heb_mem⟩

/-- Their product, of order 17. -/
def gAB : K0T := ⟨hea * heb, K0.mul_mem hea_mem heb_mem⟩

theorem gB_pow7 : gB ^ 7 = 1 := by
  apply Subtype.ext
  exact heb_pow7

theorem gAB_pow17 : gAB ^ 17 = 1 := by
  apply Subtype.ext
  exact heab_pow17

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

/-- `He = ⟨b, ab⟩`: the two odd-order elements suffice. -/
theorem closure_odd_gens :
    Subgroup.closure ({gB, gAB} : Set K0T) = ⊤ := by
  have hA : gA ∈ Subgroup.closure ({gB, gAB} : Set K0T) := by
    have h1 : gAB * gB⁻¹ = gA := by
      apply Subtype.ext
      show (hea * heb) * heb⁻¹ = hea
      exact mul_inv_cancel_right hea heb
    rw [← h1]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  rw [← top_le_iff, ← closure_gens, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact hA
  · exact Subgroup.subset_closure (by simp)

/-! ### An index-≤2 normal subgroup is everything -/

theorem eq_top_of_index_le_two (N : Subgroup K0T) [hN : N.Normal]
    (hix : N.index ≤ 2) (hix0 : N.index ≠ 0) : N = ⊤ := by
  have hix1 : 1 ≤ N.index := Nat.one_le_iff_ne_zero.mpr hix0
  interval_cases h : N.index
  · exact Subgroup.index_eq_one.mp h
  · -- index 2: the quotient kills the odd-order generators
    have hcard : Nat.card (K0T ⧸ N) = 2 := by
      rw [← Subgroup.index_eq_card]
      exact h
    have hfin : Finite (K0T ⧸ N) := by
      apply Nat.finite_of_card_ne_zero
      omega
    have hkill : ∀ g : K0T, ∀ k : ℕ, g ^ k = 1 → Nat.Coprime k 2 →
        g ∈ N := by
      intro g k hgk hcop
      have h1 : (QuotientGroup.mk g : K0T ⧸ N) ^ k = 1 := by
        rw [← QuotientGroup.mk_pow, hgk]
        rfl
      have h2 : orderOf (QuotientGroup.mk g : K0T ⧸ N) ∣ k :=
        orderOf_dvd_of_pow_eq_one h1
      have h3 : orderOf (QuotientGroup.mk g : K0T ⧸ N) ∣ 2 := by
        rw [← hcard]
        exact orderOf_dvd_natCard _
      have h4 : orderOf (QuotientGroup.mk g : K0T ⧸ N) ∣ 1 := by
        have := Nat.dvd_gcd h2 h3
        rwa [Nat.Coprime.gcd_eq_one hcop] at this
      have h5 : (QuotientGroup.mk g : K0T ⧸ N) = 1 :=
        orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
      exact (QuotientGroup.eq_one_iff g).mp h5
    have hB : gB ∈ N := hkill gB 7 gB_pow7 (by decide)
    have hAB : gAB ∈ N := hkill gAB 17 gAB_pow17 (by decide)
    rw [← top_le_iff, ← closure_odd_gens, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hB
    · exact hAB

/-! ### The stabilizer of a normal subgroup, inside `K1` -/

variable {N : Subgroup K0T}

/-- An element of `N` fixing `0`, pushed into the He point stabilizer. -/
def stabPerm (n : stabilizer N (0 : Fin 2058)) :
    stabilizer K0T (0 : Fin 2058) :=
  ⟨n.1.1, by
    rw [mem_stabilizer_iff]
    exact n.2⟩

/-- The monoid hom from the `N`-stabilizer of `0` into `K1`. -/
noncomputable def stabHom : stabilizer N (0 : Fin 2058) →* K1T where
  toFun n := stabEquiv0 (stabPerm n)
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext rfl

theorem stabHom_val (n : stabilizer N (0 : Fin 2058)) :
    ((stabHom n : K1T) : Perm2058) = ((n.1 : K0T) : Perm2058) := rfl

theorem stabHom_injective :
    Function.Injective (stabHom (N := N)) := by
  intro n m h
  have : ((n.1 : K0T) : Perm2058) = ((m.1 : K0T) : Perm2058) := by
    rw [← stabHom_val, ← stabHom_val, h]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact this

theorem card_eq_stab_mul (hN : IsPretransitive N (Fin 2058)) :
    Nat.card N = Nat.card (stabilizer N (0 : Fin 2058)) * 2058 := by
  have h1 : (stabilizer N (0 : Fin 2058)).index = 2058 := by
    rw [index_stabilizer_of_transitive N (0 : Fin 2058),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := Subgroup.card_mul_index (stabilizer N (0 : Fin 2058))
  rw [h1] at h2
  exact h2.symm

/-! ### The dichotomy over `S0` -/

/-- `N`, viewed inside the Sp4(4) layer. -/
def NS0 (N : Subgroup K0T) : Subgroup ↥S0.S0Subgroup :=
  (N.map K0.subtype).subgroupOf S0.S0Subgroup

theorem NS0_normal (hN : N.Normal) : (NS0 N).Normal := by
  constructor
  intro q hq s
  rw [NS0, Subgroup.mem_subgroupOf, Subgroup.mem_map] at hq ⊢
  obtain ⟨n, hn, hval⟩ := hq
  have hsK0 : ((s : ↥S0.S0Subgroup) : Perm2058) ∈ K0 :=
    K1_le_K0 (S0.S0_le_K1 s.2)
  refine ⟨_, hN.conj_mem n hn ⟨(s : Perm2058), hsK0⟩, ?_⟩
  show (s : Perm2058) * (K0.subtype n) * (s : Perm2058)⁻¹ =
    ((s * q * s⁻¹ : ↥S0.S0Subgroup) : Perm2058)
  rw [hval]
  rfl

/-! ### Case A: `S0 ≤ N` forces `N = ⊤` -/

/-- With `S0` inside `N`, the stabilizer of `0` in `N` is at least as
large as `S0` (every element of `S0` fixes `0`), so `N` has index at
most 2 and the odd-generator argument closes it. -/
theorem eq_top_of_NS0_top (hN : N.Normal)
    (htrans : IsPretransitive N (Fin 2058)) (h : NS0 N = ⊤) : N = ⊤ := by
  have hle : S0.S0Subgroup ≤ N.map K0.subtype := by
    rw [NS0, Subgroup.subgroupOf_eq_top] at h
    exact h
  -- inject S0 into the N-stabilizer of 0
  have hinj : ∃ f : ↥S0.S0Subgroup → stabilizer N (0 : Fin 2058),
      Function.Injective f := by
    classical
    refine ⟨fun p => ?_, ?_⟩
    · have hp : (p : Perm2058) ∈ N.map K0.subtype := hle p.2
      rw [Subgroup.mem_map] at hp
      refine ⟨⟨hp.choose, hp.choose_spec.1⟩, ?_⟩
      rw [mem_stabilizer_iff]
      have hval : (K0.subtype) hp.choose = (p : Perm2058) :=
        hp.choose_spec.2
      have hfix : ((p : Perm2058)) (0 : Fin 2058) = 0 :=
        K1_fix_b0 _ (S0.S0_le_K1 p.2)
      change ((⟨hp.choose, hp.choose_spec.1⟩ : ↥N) : K0T) • (0 : Fin 2058)
        = (0 : Fin 2058)
      have : ((hp.choose : K0T) : Perm2058) = (p : Perm2058) := hval
      simp only [Subgroup.smul_def, Equiv.Perm.smul_def]
      rw [this]
      exact hfix
    · intro p q hpq
      have hp : (p : Perm2058) ∈ N.map K0.subtype := hle p.2
      have hq : (q : Perm2058) ∈ N.map K0.subtype := hle q.2
      have h1 : (K0.subtype) hp.choose = (p : Perm2058) :=
        hp.choose_spec.2
      have h2 : (K0.subtype) hq.choose = (q : Perm2058) :=
        hq.choose_spec.2
      have h3 : hp.choose = hq.choose := by
        have := congrArg (fun w => ((w.1 : ↥N) : K0T)) hpq
        exact Subtype.ext (congrArg Subtype.val this)
      apply Subtype.ext
      rw [← h1, ← h2, h3]
  obtain ⟨f, hf⟩ := hinj
  have hcardge : 979200 ≤ Nat.card (stabilizer N (0 : Fin 2058)) := by
    have := Nat.card_le_card_of_injective f hf
    rwa [show Nat.card ↥S0.S0Subgroup = 979200 from S0.card_eq] at this
  have hcardN := card_eq_stab_mul (N := N) htrans
  have hHe : Nat.card N * N.index = 4030387200 := by
    have := Subgroup.card_mul_index N
    rwa [show Nat.card K0T = 4030387200 from card_eq] at this
  have hix0 : N.index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hHe
    omega
  have hix2 : N.index ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have hNge : 2015193600 ≤ Nat.card N := by
      calc 2015193600 = 979200 * 2058 := by norm_num
        _ ≤ Nat.card (stabilizer N (0 : Fin 2058)) * 2058 :=
            Nat.mul_le_mul_right _ hcardge
        _ = Nat.card N := hcardN.symm
    have : 3 * 2015193600 ≤ N.index * Nat.card N :=
      Nat.mul_le_mul hgt hNge
    rw [mul_comm N.index (Nat.card N)] at this
    rw [hHe] at this
    omega
  exact eq_top_of_index_le_two N hix2 hix0

/-! ### Case B: `N ⊓ S0 = ⊥` is impossible -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- With a trivial `S0`-intersection, the `N`-stabilizer of `0` has at
most 2 elements (it injects into the coset space of `S0` in `K1`). -/
theorem card_stab_le_two (h : NS0 N = ⊥) :
    Nat.card (stabilizer N (0 : Fin 2058)) ≤ 2 := by
  classical
  have hinj : Function.Injective
      (fun n : stabilizer N (0 : Fin 2058) =>
        (QuotientGroup.mk (stabHom n) : K1T ⧸ S0K1)) := by
    intro n m hnm
    have hq : (stabHom n)⁻¹ * stabHom m ∈ S0K1 :=
      QuotientGroup.leftRel_apply.mp (Quotient.eq''.mp hnm)
    have hperm : (((stabHom n)⁻¹ * stabHom m : K1T) : Perm2058) ∈
        S0.S0Subgroup := by
      rw [S0K1, Subgroup.mem_subgroupOf] at hq
      exact hq
    have hval : (((stabHom n)⁻¹ * stabHom m : K1T) : Perm2058) =
        ((n.1 : K0T) : Perm2058)⁻¹ * ((m.1 : K0T) : Perm2058) := by
      rw [MulMemClass.coe_mul, InvMemClass.coe_inv, stabHom_val,
        stabHom_val]
    have hmem : (((stabHom n)⁻¹ * stabHom m : K1T) : Perm2058) ∈
        N.map K0.subtype := by
      rw [hval, Subgroup.mem_map]
      exact ⟨(n.1)⁻¹ * m.1,
        N.mul_mem (N.inv_mem n.1.2) m.1.2, rfl⟩
    have hbot : (⟨_, hperm⟩ : ↥S0.S0Subgroup) ∈ NS0 N := by
      rw [NS0, Subgroup.mem_subgroupOf]
      exact hmem
    rw [h, Subgroup.mem_bot] at hbot
    have h1 : (((stabHom n)⁻¹ * stabHom m : K1T) : Perm2058) = 1 :=
      congrArg Subtype.val hbot
    have h2 : ((n.1 : K0T) : Perm2058) = ((m.1 : K0T) : Perm2058) := by
      rw [hval] at h1
      exact inv_mul_eq_one.mp h1
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact h2
  have hle := Nat.card_le_card_of_injective _ hinj
  have hq2 : Nat.card (K1T ⧸ S0K1) = 2 := index_S0K1
  omega

/-- The unique Sylow 7-subgroup of a small `N` pushes up to a normal
subgroup of order 343 — impossible for a transitive group on 2058
points. -/
theorem caseB_absurd (hN : N.Normal)
    (hcard : Nat.card N = 2058 ∨ Nat.card N = 4116) : False := by
  classical
  -- the 7-part of |N| is 343
  have hfac : (Nat.card N).factorization 7 = 3 := by
    rcases hcard with h | h <;>
      · rw [h]
        exact factorization_eq_of_pow_dvd_of_not_dvd (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨P⟩ : Nonempty (Sylow 7 ↥N) := inferInstance
  have hcardP : Nat.card (P : Subgroup ↥N) = 343 := by
    rw [Sylow.card_eq_multiplicity, hfac]
    norm_num
  -- the Sylow count is 1
  have hone : Nat.card (Sylow 7 ↥N) = 1 := by
    have hmod : Nat.card (Sylow 7 ↥N) % 7 = 1 :=
      card_sylow_modEq_one 7 ↥N
    have hdvd := Sylow.card_dvd_index P
    have hindex : (P : Subgroup ↥N).index ∣ 12 := by
      have hmul := Subgroup.card_mul_index (P : Subgroup ↥N)
      rw [hcardP] at hmul
      rcases hcard with h | h <;> rw [h] at hmul
      · have h6 : (P : Subgroup ↥N).index = 6 := by omega
        rw [h6]
        norm_num
      · have h12 : (P : Subgroup ↥N).index = 12 := by omega
        rw [h12]
    have hd12 : Nat.card (Sylow 7 ↥N) ∣ 12 := hdvd.trans hindex
    have hle : Nat.card (Sylow 7 ↥N) ≤ 12 :=
      Nat.le_of_dvd (by norm_num) hd12
    have hpos : 0 < Nat.card (Sylow 7 ↥N) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 7 ↥N) <;> omega
  haveI hsub : Subsingleton (Sylow 7 ↥N) :=
    (Nat.card_eq_one_iff_unique.mp hone).1
  -- the unique Sylow subgroup is characteristic, hence normal in He
  haveI hchar : ((P : Subgroup ↥N)).Characteristic :=
    Sylow.characteristic_of_subsingleton P
  haveI hnormP : ((P : Subgroup ↥N).map N.subtype).Normal :=
    map_normal_of_characteristic N (P : Subgroup ↥N)
  have hcardP' : Nat.card ((P : Subgroup ↥N).map N.subtype) = 343 := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective (P : Subgroup ↥N)
      N.subtype N.subtype_injective).toEquiv]
    exact hcardP
  have hbotP : (P : Subgroup ↥N).map N.subtype ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hcardP'
    omega
  haveI : IsPretransitive ((P : Subgroup ↥N).map N.subtype) (Fin 2058) :=
    isPretransitive_of_normal_of_ne_bot _ hbotP
  have hdvd2058 : (2058 : ℕ) ∣ 343 := by
    have := card_dvd_card_of_pretransitive
      (N := ((P : Subgroup ↥N).map N.subtype)) (X := Fin 2058)
      (0 : Fin 2058)
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin, hcardP'] at this
  norm_num at hdvd2058

/-! ### Assembly -/

theorem normal_eq_bot_or_eq_top (N : Subgroup K0T) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  haveI := hN
  haveI htrans : IsPretransitive N (Fin 2058) :=
    isPretransitive_of_normal_of_ne_bot N hbot
  by_cases hS0 : NS0 N = ⊤
  · exact eq_top_of_NS0_top hN htrans hS0
  · haveI hns := NS0_normal (N := N) hN
    have hbot0 : NS0 N = ⊥ := by
      rcases S0.simple_S0.eq_bot_or_eq_top_of_normal (NS0 N) hns with h | h
      · exact h
      · exact absurd h hS0
    have hstab2 := card_stab_le_two (N := N) hbot0
    have hcardN := card_eq_stab_mul (N := N) htrans
    have hstabpos : 0 < Nat.card (stabilizer N (0 : Fin 2058)) :=
      Nat.card_pos
    have hcard : Nat.card N = 2058 ∨ Nat.card N = 4116 := by
      interval_cases h : Nat.card (stabilizer N (0 : Fin 2058)) <;> omega
    exact (caseB_absurd hN hcard).elim

theorem nontrivial_sub : Nontrivial K0T := by
  refine ⟨⟨gA, 1, ?_⟩⟩
  intro h
  exact hea_ne_one (congrArg Subtype.val h)

/-- **He is simple.** -/
theorem simple_sub : IsSimpleGroup HeSubgroup :=
  letI := nontrivial_sub
  { exists_pair_ne := nontrivial_sub.exists_pair_ne
    eq_bot_or_eq_top_of_normal := fun N hN => normal_eq_bot_or_eq_top N hN }

end He
end Sporadic

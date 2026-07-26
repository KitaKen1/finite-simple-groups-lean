/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Sylow
import FiniteSimpleGroups.Sporadic.McL.PointStabilizer

/-!
# Simplicity of McL

The point-stabilizer argument, adapted to the rank-3 action on the 275
vertices of the McLaughlin graph:

Let `N` be a nontrivial normal subgroup and `S` the stabilizer of `*`
(the embedded `U4(3)`, simple by `simple_U43`).

1. `McL` is transitive on ordered edges and on ordered non-edges (word
   certificates through the base pairs `(*, 0)` and `(*, 112)`), so a
   nontrivial normal subgroup can move along every edge, or along every
   non-edge.  Since both the graph and its complement have diameter two
   (`decide` certificates), `N` is transitive either way.
2. Orbit-stabilizer: `|N| = 275 * |N ∩ S|`.
3. `N ∩ S ⊴ S` and `S` is simple, so `N ∩ S = ⊥` or `S ≤ N`; in the
   second case `|N| = 898128000` and `N = ⊤`.
4. If `N ∩ S = ⊥`: `|N| = 275` and `n ↦ n · *` is an `S`-equivariant
   bijection from `N` to the vertices.  The `S`-orbits on the non-`*`
   vertices are the 112 line-vertices and the 162 hemisystem vertices,
   so the number of elements of order 11 in `N` is `112`, `162`, or
   `274`.  But `|N| = 275` forces a unique Sylow 11-subgroup `P` (the
   Sylow count divides 275 and is `≡ 1 mod 11`), every order-11 element
   lies in `P`, and `|P| = 11` — so the count is at most `10`, a
   contradiction.
-/

namespace Sporadic
namespace McLSimplicity

-- Several `decide` certificates below walk 275-point vertex sets, which
-- exceeds the default elaborator recursion depth.
set_option maxRecDepth 400000

open McLCertificates McLCertificates.StabilizerChain McLCertificates.Graph
open McLPointStabilizer

/-! ## Permutation helpers -/

theorem perm_apply_inv_self (f : Perm275) (x : Fin 275) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Perm275) (x : Fin 275) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Orbital transitivity certificates -/

/-- Move the base edge `(*, 0)` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin 275) (hxy : y ∈ nbrs x) :
    ∃ g : McL, g.1 274 = x ∧ g.1 0 = y := by
  classical
  set A := Word.toMcL (levelOneWord x) with hA
  have hA274 : A.1 (274 : Fin 275) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 274 := by
    rw [← hA274, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∈ nbrs 274 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (McL_preserves_nbrs A)
    have := mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  set B := Word.toMcL (levelTwoWord z) with hB
  have hBfix : B.1 (274 : Fin 275) = 274 := by
    simpa [hB] using levelTwoWord_fixes_star_all z hz
  have hBzero : B.1 (0 : Fin 275) = z := by
    simpa [hB] using levelTwoWord_maps_0_all z hz
  refine ⟨A * B, ?_, ?_⟩
  · change (A.1 * B.1) 274 = x
    rw [Equiv.Perm.mul_apply, hBfix, hA274]
  · change (A.1 * B.1) 0 = y
    rw [Equiv.Perm.mul_apply, hBzero, hzdef, perm_apply_inv_self]

/-- Move any ordered edge to any ordered edge. -/
theorem edge_witness (p q u v : Fin 275) (hpq : q ∈ nbrs p)
    (huv : v ∈ nbrs u) :
    ∃ g : McL, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := edge_witness_from_base p q hpq
  obtain ⟨g2, h2u, h2v⟩ := edge_witness_from_base u v huv
  have hinvp : g1.1⁻¹ p = 274 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = 0 := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-- Move the base non-edge `(*, 112)` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin 275)
    (hxy : y ∉ nbrs x) (hne : y ≠ x) :
    ∃ g : McL, g.1 274 = x ∧ g.1 112 = y := by
  classical
  set A := Word.toMcL (levelOneWord x) with hA
  have hA274 : A.1 (274 : Fin 275) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 274 := by
    rw [← hA274, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∉ nbrs 274 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (McL_preserves_nbrs A)
    have := not_mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  have hz274 : z ≠ 274 := by
    intro h
    apply hne
    have : y = A.1 (274 : Fin 275) := by
      rw [← h, hzdef, perm_apply_inv_self]
    rw [this, hA274]
  set C := Word.toMcL (hemiWord z) with hC
  have hCfix : C.1 (274 : Fin 275) = 274 := by
    simpa [hC] using hemiWord_fixes_star_all z hz hz274
  have hC112 : C.1 (112 : Fin 275) = z := by
    simpa [hC] using hemiWord_maps_all z hz hz274
  refine ⟨A * C, ?_, ?_⟩
  · change (A.1 * C.1) 274 = x
    rw [Equiv.Perm.mul_apply, hCfix, hA274]
  · change (A.1 * C.1) 112 = y
    rw [Equiv.Perm.mul_apply, hC112, hzdef, perm_apply_inv_self]

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin 275)
    (hpq : q ∉ nbrs p) (hqp : q ≠ p) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ g : McL, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨g2, h2u, h2v⟩ := nonedge_witness_from_base u v huv hvu
  have hinvp : g1.1⁻¹ p = 274 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = 112 := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-! ## Transitivity of nontrivial normal subgroups -/

theorem exists_moved_of_ne_bot (N : Subgroup McL) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 275, n.1 p ≠ p := by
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

theorem normal_edge_witness (N : Subgroup McL) (hN : N.Normal)
    {n : McL} (hnN : n ∈ N) {p : Fin 275} (hadj : n.1 p ∈ nbrs p)
    (u v : Fin 275) (huv : v ∈ nbrs u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := edge_witness p (n.1 p) u v hadj huv
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

theorem normal_nonedge_witness (N : Subgroup McL) (hN : N.Normal)
    {n : McL} (hnN : n ∈ N) {p : Fin 275} (hnadj : n.1 p ∉ nbrs p)
    (hne : n.1 p ≠ p)
    (u v : Fin 275) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := nonedge_witness p (n.1 p) u v hnadj hne huv hvu
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

/-- A nontrivial normal subgroup reaches every vertex from `*`. -/
theorem normal_star_witness (N : Subgroup McL) (hN : N.Normal)
    {n : McL} (hnN : n ∈ N) {p : Fin 275} (hp : n.1 p ≠ p) (x : Fin 275) :
    ∃ m ∈ N, m.1 274 = x := by
  by_cases hx274 : x = 274
  · exact ⟨1, N.one_mem, by simp [hx274]⟩
  by_cases hadj : n.1 p ∈ nbrs p
  · by_cases hxadj : x ∈ nbrs 274
    · exact normal_edge_witness N hN hnN hadj 274 x hxadj
    · obtain ⟨w, hw274, hwx⟩ :=
        common_nbr_exists 274 x (fun h => hx274 h.symm) hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_edge_witness N hN hnN hadj 274 w hw274
      obtain ⟨m2, hm2N, hm2⟩ := normal_edge_witness N hN hnN hadj w x
        (mem_nbrs_symm _ _ hwx)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 274 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
  · by_cases hxadj : x ∈ nbrs 274
    · obtain ⟨w, hw274, hwx, hw274', hwx'⟩ :=
        common_non_nbr_exists 274 x hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_nonedge_witness N hN hnN hadj hp 274 w hw274 hw274'
      have hxw : x ∉ nbrs w := fun h => hwx (mem_nbrs_symm _ _ h)
      obtain ⟨m2, hm2N, hm2⟩ :=
        normal_nonedge_witness N hN hnN hadj hp w x hxw
          (fun h => hwx' h.symm)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 274 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
    · exact normal_nonedge_witness N hN hnN hadj hp 274 x hxadj hx274

theorem normal_orbit_star_eq_univ (N : Subgroup McL) (hN : N.Normal)
    {n : McL} (hnN : n ∈ N) {p : Fin 275} (hp : n.1 p ≠ p) :
    MulAction.orbit N (274 : Fin 275) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := normal_star_witness N hN hnN hp x
    exact ⟨⟨m, hmN⟩,
      by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

theorem card_normal_eq_275_mul_stab (N : Subgroup McL)
    (horbit : MulAction.orbit N (274 : Fin 275) = Set.univ) :
    Nat.card N =
      275 * Nat.card (MulAction.stabilizer N (274 : Fin 275)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N
      (274 : Fin 275)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card
    (α := MulAction.stabilizer N (274 : Fin 275))]
  simp

/-- The stabilizer of `*` inside `N` matches `N` viewed inside
`StabLast`. -/
def stabInNEquiv (N : Subgroup McL) :
    MulAction.stabilizer N (274 : Fin 275) ≃* (N.subgroupOf StabLast) where
  toFun g :=
    ⟨⟨g.1.1, by
      rw [StabLast, MulAction.mem_stabilizer_iff]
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

theorem card_stabInN_eq (N : Subgroup McL) :
    Nat.card (MulAction.stabilizer N (274 : Fin 275)) =
      Nat.card (N.subgroupOf StabLast) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_star (N : Subgroup McL)
    (hb : N.subgroupOf StabLast = ⊥)
    {m : McL} (hmN : m ∈ N) (hfix : m.1 274 = 274) : m = 1 := by
  have hmS : m ∈ StabLast := by
    rw [StabLast, MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : StabLast) ∈ N.subgroupOf StabLast :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

/-- Stabilizer words moving any line-vertex to any line-vertex. -/
theorem stab_line_witness (p q : Fin 275)
    (hp : p ∈ nbrs 274) (hq : q ∈ nbrs 274) :
    ∃ s : McL, s.1 274 = 274 ∧ s.1 p = q := by
  set Wp := Word.toMcL (levelTwoWord p) with hWp
  set Wq := Word.toMcL (levelTwoWord q) with hWq
  have hWp0 : Wp.1 (0 : Fin 275) = p := by
    simpa [hWp] using levelTwoWord_maps_0_all p hp
  have hWp274 : Wp.1 (274 : Fin 275) = 274 := by
    simpa [hWp] using levelTwoWord_fixes_star_all p hp
  have hWq0 : Wq.1 (0 : Fin 275) = q := by
    simpa [hWq] using levelTwoWord_maps_0_all q hq
  have hWq274 : Wq.1 (274 : Fin 275) = 274 := by
    simpa [hWq] using levelTwoWord_fixes_star_all q hq
  have hWpInv274 : Wp.1⁻¹ (274 : Fin 275) = 274 := by
    conv_lhs => rw [← hWp274]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 0 := by
    rw [← hWp0, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 274 = 274
    rw [Equiv.Perm.mul_apply, hWpInv274, hWq274]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq0]

/-- Stabilizer words moving any hemisystem vertex to any hemisystem
vertex. -/
theorem stab_hemi_witness (p q : Fin 275)
    (hp : p ∉ nbrs 274) (hp274 : p ≠ 274)
    (hq : q ∉ nbrs 274) (hq274 : q ≠ 274) :
    ∃ s : McL, s.1 274 = 274 ∧ s.1 p = q := by
  set Wp := Word.toMcL (hemiWord p) with hWp
  set Wq := Word.toMcL (hemiWord q) with hWq
  have hWp112 : Wp.1 (112 : Fin 275) = p := by
    simpa [hWp] using hemiWord_maps_all p hp hp274
  have hWp274 : Wp.1 (274 : Fin 275) = 274 := by
    simpa [hWp] using hemiWord_fixes_star_all p hp hp274
  have hWq112 : Wq.1 (112 : Fin 275) = q := by
    simpa [hWq] using hemiWord_maps_all q hq hq274
  have hWq274 : Wq.1 (274 : Fin 275) = 274 := by
    simpa [hWq] using hemiWord_fixes_star_all q hq hq274
  have hWpInv274 : Wp.1⁻¹ (274 : Fin 275) = 274 := by
    conv_lhs => rw [← hWp274]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 112 := by
    rw [← hWp112, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 274 = 274
    rw [Equiv.Perm.mul_apply, hWpInv274, hWq274]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq112]

theorem orderOf_conj_eq (s x : McL) : orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

/--
A regular normal subgroup of order `275` is impossible: the order-eleven
count would be `112`, `162`, or `274`, but the unique Sylow 11-subgroup
(of order `11`) can hold at most `10` order-eleven elements.
-/
theorem regular_case_absurd (N : Subgroup McL) (hN : N.Normal)
    (hb : N.subgroupOf StabLast = ⊥) (hcard : Nat.card N = 275) :
    False := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hF : Fintype.card N = 275 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨z0, hz0⟩ :=
    exists_prime_orderOf_dvd_card (G := N) 11 (by rw [hF]; norm_num)
  set K := Finset.univ.filter (fun n : N => orderOf n = 11) with hK
  have hz0K : z0 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz0⟩
  -- `|N| = 275` forces a unique Sylow 11-subgroup
  obtain ⟨P0, hP0⟩ : ∃ P0 : Sylow 11 N, ∀ Q : Sylow 11 N, Q = P0 := by
    have hmod := card_sylow_modEq_one 11 N
    have hmod' : Nat.card (Sylow 11 N) % 11 = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have hdvd : Nat.card (Sylow 11 N) ∣ 275 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 11 N))
      refine (P.card_dvd_index).trans ?_
      exact Dvd.intro_left _ (by rw [P.1.card_mul_index, hcard])
    have hle : Nat.card (Sylow 11 N) ≤ 275 :=
      Nat.le_of_dvd (by norm_num) hdvd
    have hforce : ∀ k < 276, k ∣ 275 → k % 11 = 1 → k = 1 := by decide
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
    rw [hP0 Q] at hQ
    exact hQ (Subgroup.mem_zpowers n)
  have hcardP0 : Nat.card P0.1 ≤ 11 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P0.2
    have hdvdP : Nat.card P0.1 ∣ 275 := by
      rw [← hcard]
      exact Subgroup.card_subgroup_dvd_card P0.1
    rw [hn] at hdvdP ⊢
    have hn1 : n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact absurd ((pow_dvd_pow 11 hgt).trans hdvdP) (by decide)
    calc 11 ^ n ≤ 11 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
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
  -- the vertex map n ↦ n · * is injective on N
  have hphi_inj : ∀ n m : N, n.1.1 274 = m.1.1 274 → n = m := by
    intro n m h
    have hmem : (m.1⁻¹ * n.1) ∈ N := N.mul_mem (N.inv_mem m.2) n.2
    have hfix : (m.1⁻¹ * n.1).1 274 = 274 := by
      change (m.1.1⁻¹ * n.1.1) 274 = 274
      rw [Equiv.Perm.mul_apply, h, perm_inv_apply_self]
    have := eq_one_of_fixes_star N hb hmem hfix
    have hmn : m.1⁻¹ * n.1 = 1 := this
    have : n.1 = m.1 := by
      rw [← one_mul n.1, ← mul_inv_cancel m.1, mul_assoc, hmn, mul_one]
    exact Subtype.ext this
  have hK_moves : ∀ n : N, n ∈ K → n.1.1 274 ≠ 274 := by
    intro n hn h
    have h1 : n.1 = 1 := eq_one_of_fixes_star N hb n.2 h
    have : orderOf n = 11 := (Finset.mem_filter.mp hn).2
    have hn1 : n = 1 := Subtype.ext h1
    rw [hn1, orderOf_one] at this
    norm_num at this
  have hconj : ∀ (s : McL), s.1 274 = 274 → ∀ n : N, n ∈ K →
      ∃ m : N, m ∈ K ∧ m.1.1 274 = s.1 (n.1.1 274) := by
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
    · change (s.1 * n.1.1 * s.1⁻¹) 274 = s.1 (n.1.1 274)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      congr 2
      conv_lhs => rw [← hs]
      exact perm_inv_apply_self _ _
  set Kimg := K.image (fun n : N => n.1.1 274) with hKimg
  have hcard_eq : Kimg.card = K.card := by
    rw [hKimg]
    apply Finset.card_image_of_injOn
    intro n _ m _ h
    exact hphi_inj n m h
  have hclose_line : ∀ x ∈ Kimg, x ∈ nbrs 274 →
      ∀ y ∈ nbrs 274, y ∈ Kimg := by
    intro x hx hxn y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs274, hsx⟩ := stab_line_witness x y hxn hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs274 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hclose_hemi : ∀ x ∈ Kimg, x ∉ nbrs 274 → x ≠ 274 →
      ∀ y, y ∉ nbrs 274 → y ≠ 274 → y ∈ Kimg := by
    intro x hx hxn hx274 y hy hy274
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs274, hsx⟩ := stab_hemi_witness x y hxn hx274 hy hy274
    obtain ⟨m, hmK, hm⟩ := hconj s hs274 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hKimg274 : (274 : Fin 275) ∉ Kimg := by
    intro h
    obtain ⟨n, hnK, hn⟩ := Finset.mem_image.mp h
    exact hK_moves n hnK hn
  have hz0img : z0.1.1 274 ∈ Kimg := by
    rw [hKimg]
    exact Finset.mem_image_of_mem _ hz0K
  by_cases hA : ∃ x ∈ Kimg, x ∈ nbrs 274
  · by_cases hB : ∃ x ∈ Kimg, x ∉ nbrs 274 ∧ x ≠ 274
    · have : Kimg = Finset.univ.erase 274 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          exact Finset.mem_erase.mpr
            ⟨fun h => hKimg274 (h ▸ hy), Finset.mem_univ _⟩
        · intro hy
          have hy274 : y ≠ 274 := (Finset.mem_erase.mp hy).1
          by_cases hyn : y ∈ nbrs 274
          · obtain ⟨x, hx, hxn⟩ := hA
            exact hclose_line x hx hxn y hyn
          · obtain ⟨x, hx, hxn, hx274⟩ := hB
            exact hclose_hemi x hx hxn hx274 y hyn hy274
      rw [this] at hcard_eq
      have : K.card = 274 := by
        rw [← hcard_eq]
        decide
      omega
    · push Not at hB
      have : Kimg = nbrs 274 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          by_contra hyn
          have hy274 : y ≠ 274 := fun h => hKimg274 (h ▸ hy)
          exact hy274 (hB y hy hyn)
        · intro hy
          obtain ⟨x, hx, hxn⟩ := hA
          exact hclose_line x hx hxn y hy
      rw [this] at hcard_eq
      have : K.card = 112 := by
        rw [← hcard_eq]
        decide
      omega
  · push Not at hA
    have hz0n : z0.1.1 274 ∉ nbrs 274 := hA _ hz0img
    have hz0274 : z0.1.1 274 ≠ 274 := hK_moves z0 hz0K
    have : Kimg = (Finset.univ.erase 274) \ nbrs 274 := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        have hy274 : y ≠ 274 := fun h => hKimg274 (h ▸ hy)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy274, Finset.mem_univ _⟩, hA y hy⟩
      · intro hy
        obtain ⟨hy', hyn⟩ := Finset.mem_sdiff.mp hy
        have hy274 : y ≠ 274 := (Finset.mem_erase.mp hy').1
        exact hclose_hemi _ hz0img hz0n hz0274 y hyn hy274
    rw [this] at hcard_eq
    have : K.card = 162 := by
      rw [← hcard_eq]
      decide
    omega

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup McL) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  have horbit := normal_orbit_star_eq_univ N hN hnN hp
  have hcardN := card_normal_eq_275_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  haveI : IsSimpleGroup StabLast := isSimpleGroup_stabLast
  have hnormal : (N.subgroupOf StabLast).Normal := hN.subgroupOf StabLast
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcard275 : Nat.card N = 275 := by
      rw [hcardN, hb, Subgroup.card_bot]
    exact regular_case_absurd N hN hb hcard275
  · have hcardS : Nat.card (N.subgroupOf StabLast) = 3265920 := by
      rw [ht, Subgroup.card_top]
      exact card_stabLast
    have hcard : Nat.card N = Nat.card McL := by
      rw [hcardN, hcardS, McLCardinality.card_McL]
    exact Subgroup.eq_top_of_card_eq N hcard

theorem nontrivial_McL : Nontrivial McL := by
  refine ⟨⟨⟨mcla, mcla_mem⟩, 1, ?_⟩⟩
  intro h
  exact McLFamilyHom.mcla_ne_one (by simpa using congrArg Subtype.val h)

/-- The McLaughlin group `McL` is simple. -/
theorem simple_McL : IsSimpleGroup McL :=
  { toNontrivial := nontrivial_McL
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end McLSimplicity
end Sporadic

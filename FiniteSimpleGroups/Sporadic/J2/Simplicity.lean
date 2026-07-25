/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Sylow
import FiniteSimpleGroups.Sporadic.J2.PointStabilizer

/-!
# Simplicity of J2

The point-stabilizer argument, adapted to the rank-3 action on the 100
vertices of the Hall-Janko graph (`J2` is not 2-transitive; the pairs
split into edges and non-edges of the graph):

Let `N` be a nontrivial normal subgroup and `S` the stabilizer of `*`
(the embedded `U3(3)`, simple by `simple_U33`).

1. `J2` is transitive on ordered edges and on ordered non-edges (word
   certificates through the base pairs `(*,0)` and `(*,36)`), so a
   nontrivial normal subgroup can move along every edge, or along every
   non-edge.  Since both the graph and its complement have diameter two
   (`decide` certificates), `N` is transitive either way.
2. Orbit-stabilizer: `|N| = 100 * |N ∩ S|`.
3. `N ∩ S ⊴ S` and `S` is simple, so `N ∩ S = ⊥` or `S ≤ N`; in the second
   case `|N| = 604800` and `N = ⊤`.
4. If `N ∩ S = ⊥`: `|N| = 100` and `n ↦ n · *` is an `S`-equivariant
   bijection from `N` to the vertices.  The `S`-orbits on the non-`*`
   vertices are the 36 family vertices and the 63 secant vertices, so the
   number of elements of order 5 in `N` is `36`, `63`, or `99`.  But
   `|N| = 100` forces a unique Sylow 5-subgroup `P` (the Sylow count
   divides 100 and is `≡ 1 mod 5`), every order-5 element lies in `P`, and
   `|P| ≤ 25` — so the count is at most `24`, a contradiction.
-/

namespace Sporadic
namespace J2Simplicity

open J2Certificates J2Certificates.StabilizerChain J2Certificates.Graph
open J2PointStabilizer

/-! ## Permutation helpers -/

theorem perm_apply_inv_self (f : Perm100) (x : Fin 100) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Perm100) (x : Fin 100) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Orbital transitivity certificates -/

/-- Move the base edge `(*, 0)` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin 100) (hxy : y ∈ nbrs x) :
    ∃ g : J2, g.1 99 = x ∧ g.1 0 = y := by
  classical
  set A := Word.toJ2 (levelOneWord x) with hA
  have hA99 : A.1 (99 : Fin 100) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 99 := by
    rw [← hA99, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∈ nbrs 99 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (J2_preserves_nbrs A)
    have := mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  set B := Word.toJ2 (levelTwoWord z) with hB
  have hBfix : B.1 (99 : Fin 100) = 99 := by
    simpa [hB] using levelTwoWord_fixes_99_all z hz
  have hBzero : B.1 (0 : Fin 100) = z := by
    simpa [hB] using levelTwoWord_maps_0_all z hz
  refine ⟨A * B, ?_, ?_⟩
  · change (A.1 * B.1) 99 = x
    rw [Equiv.Perm.mul_apply, hBfix, hA99]
  · change (A.1 * B.1) 0 = y
    rw [Equiv.Perm.mul_apply, hBzero, hzdef, perm_apply_inv_self]

/-- Move any ordered edge to any ordered edge. -/
theorem edge_witness (p q u v : Fin 100) (hpq : q ∈ nbrs p) (huv : v ∈ nbrs u) :
    ∃ g : J2, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := edge_witness_from_base p q hpq
  obtain ⟨g2, h2u, h2v⟩ := edge_witness_from_base u v huv
  have hinvp : g1.1⁻¹ p = 99 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = 0 := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-- Move the base non-edge `(*, 36)` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin 100)
    (hxy : y ∉ nbrs x) (hne : y ≠ x) :
    ∃ g : J2, g.1 99 = x ∧ g.1 36 = y := by
  classical
  set A := Word.toJ2 (levelOneWord x) with hA
  have hA99 : A.1 (99 : Fin 100) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 99 := by
    rw [← hA99, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∉ nbrs 99 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (J2_preserves_nbrs A)
    have := not_mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  have hz99 : z ≠ 99 := by
    intro h
    apply hne
    have : y = A.1 (99 : Fin 100) := by
      rw [← h, hzdef, perm_apply_inv_self]
    rw [this, hA99]
  set C := Word.toJ2 (secantWord z) with hC
  have hCfix : C.1 (99 : Fin 100) = 99 := by
    simpa [hC] using secantWord_fixes_99_all z hz hz99
  have hC36 : C.1 (36 : Fin 100) = z := by
    simpa [hC] using secantWord_maps_36_all z hz hz99
  refine ⟨A * C, ?_, ?_⟩
  · change (A.1 * C.1) 99 = x
    rw [Equiv.Perm.mul_apply, hCfix, hA99]
  · change (A.1 * C.1) 36 = y
    rw [Equiv.Perm.mul_apply, hC36, hzdef, perm_apply_inv_self]

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin 100)
    (hpq : q ∉ nbrs p) (hqp : q ≠ p) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ g : J2, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨g2, h2u, h2v⟩ := nonedge_witness_from_base u v huv hvu
  have hinvp : g1.1⁻¹ p = 99 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = 36 := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-! ## Transitivity of nontrivial normal subgroups -/

theorem exists_moved_of_ne_bot (N : Subgroup J2) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 100, n.1 p ≠ p := by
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

/-- If some element of `N` moves a point along an edge, `N` moves along
every ordered edge. -/
theorem normal_edge_witness (N : Subgroup J2) (hN : N.Normal)
    {n : J2} (hnN : n ∈ N) {p : Fin 100} (hadj : n.1 p ∈ nbrs p)
    (u v : Fin 100) (huv : v ∈ nbrs u) :
    ∃ m ∈ N, m.1 u = v := by
  have hpq : n.1 p ∈ nbrs p := hadj
  obtain ⟨g, hgp, hgq⟩ := edge_witness p (n.1 p) u v hpq huv
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

/-- If some element of `N` moves a point along a non-edge, `N` moves along
every ordered non-edge. -/
theorem normal_nonedge_witness (N : Subgroup J2) (hN : N.Normal)
    {n : J2} (hnN : n ∈ N) {p : Fin 100} (hnadj : n.1 p ∉ nbrs p)
    (hne : n.1 p ≠ p)
    (u v : Fin 100) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := nonedge_witness p (n.1 p) u v hnadj hne huv hvu
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

/-- A nontrivial normal subgroup reaches every vertex from `*`. -/
theorem normal_star_witness (N : Subgroup J2) (hN : N.Normal)
    {n : J2} (hnN : n ∈ N) {p : Fin 100} (hp : n.1 p ≠ p) (x : Fin 100) :
    ∃ m ∈ N, m.1 99 = x := by
  by_cases hx99 : x = 99
  · exact ⟨1, N.one_mem, by simp [hx99]⟩
  by_cases hadj : n.1 p ∈ nbrs p
  · -- edge moves: through a common neighbour if x is not adjacent to *
    by_cases hxadj : x ∈ nbrs 99
    · exact normal_edge_witness N hN hnN hadj 99 x hxadj
    · obtain ⟨w, hw99, hwx⟩ :=
        common_nbr_exists 99 x (fun h => hx99 h.symm) hxadj
      obtain ⟨m1, hm1N, hm1⟩ := normal_edge_witness N hN hnN hadj 99 w hw99
      obtain ⟨m2, hm2N, hm2⟩ := normal_edge_witness N hN hnN hadj w x
        (mem_nbrs_symm _ _ hwx)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 99 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
  · -- non-edge moves: through a common non-neighbour if x is adjacent to *
    by_cases hxadj : x ∈ nbrs 99
    · obtain ⟨w, hw99, hwx, hw99', hwx'⟩ := common_non_nbr_exists 99 x hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_nonedge_witness N hN hnN hadj hp 99 w hw99 hw99'
      have hxw : x ∉ nbrs w := fun h => hwx (mem_nbrs_symm _ _ h)
      obtain ⟨m2, hm2N, hm2⟩ :=
        normal_nonedge_witness N hN hnN hadj hp w x hxw
          (fun h => hwx' h.symm)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 99 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
    · exact normal_nonedge_witness N hN hnN hadj hp 99 x hxadj hx99

theorem normal_orbit_star_eq_univ (N : Subgroup J2) (hN : N.Normal)
    {n : J2} (hnN : n ∈ N) {p : Fin 100} (hp : n.1 p ≠ p) :
    MulAction.orbit N (99 : Fin 100) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := normal_star_witness N hN hnN hp x
    exact ⟨⟨m, hmN⟩, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

theorem card_normal_eq_100_mul_stab (N : Subgroup J2)
    (horbit : MulAction.orbit N (99 : Fin 100) = Set.univ) :
    Nat.card N = 100 * Nat.card (MulAction.stabilizer N (99 : Fin 100)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer N (99 : Fin 100))]
  simp

/-- The stabilizer of `*` inside `N` matches `N` viewed inside `StabLast`. -/
def stabInNEquiv (N : Subgroup J2) :
    MulAction.stabilizer N (99 : Fin 100) ≃* (N.subgroupOf StabLast) where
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

theorem card_stabInN_eq (N : Subgroup J2) :
    Nat.card (MulAction.stabilizer N (99 : Fin 100)) =
      Nat.card (N.subgroupOf StabLast) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_star (N : Subgroup J2)
    (hb : N.subgroupOf StabLast = ⊥)
    {m : J2} (hmN : m ∈ N) (hfix : m.1 99 = 99) : m = 1 := by
  have hmS : m ∈ StabLast := by
    rw [StabLast, MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : StabLast) ∈ N.subgroupOf StabLast :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

/-- Stabilizer words moving any family vertex to any family vertex. -/
theorem stab_fam_witness (p q : Fin 100)
    (hp : p ∈ nbrs 99) (hq : q ∈ nbrs 99) :
    ∃ s : J2, s.1 99 = 99 ∧ s.1 p = q := by
  set Wp := Word.toJ2 (levelTwoWord p) with hWp
  set Wq := Word.toJ2 (levelTwoWord q) with hWq
  have hWp0 : Wp.1 (0 : Fin 100) = p := by
    simpa [hWp] using levelTwoWord_maps_0_all p hp
  have hWp99 : Wp.1 (99 : Fin 100) = 99 := by
    simpa [hWp] using levelTwoWord_fixes_99_all p hp
  have hWq0 : Wq.1 (0 : Fin 100) = q := by
    simpa [hWq] using levelTwoWord_maps_0_all q hq
  have hWq99 : Wq.1 (99 : Fin 100) = 99 := by
    simpa [hWq] using levelTwoWord_fixes_99_all q hq
  have hWpInv99 : Wp.1⁻¹ (99 : Fin 100) = 99 := by
    conv_lhs => rw [← hWp99]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 0 := by
    rw [← hWp0, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 99 = 99
    rw [Equiv.Perm.mul_apply, hWpInv99, hWq99]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq0]

/-- Stabilizer words moving any secant vertex to any secant vertex. -/
theorem stab_secant_witness (p q : Fin 100)
    (hp : p ∉ nbrs 99) (hp99 : p ≠ 99) (hq : q ∉ nbrs 99) (hq99 : q ≠ 99) :
    ∃ s : J2, s.1 99 = 99 ∧ s.1 p = q := by
  set Wp := Word.toJ2 (secantWord p) with hWp
  set Wq := Word.toJ2 (secantWord q) with hWq
  have hWp36 : Wp.1 (36 : Fin 100) = p := by
    simpa [hWp] using secantWord_maps_36_all p hp hp99
  have hWp99 : Wp.1 (99 : Fin 100) = 99 := by
    simpa [hWp] using secantWord_fixes_99_all p hp hp99
  have hWq36 : Wq.1 (36 : Fin 100) = q := by
    simpa [hWq] using secantWord_maps_36_all q hq hq99
  have hWq99 : Wq.1 (99 : Fin 100) = 99 := by
    simpa [hWq] using secantWord_fixes_99_all q hq hq99
  have hWpInv99 : Wp.1⁻¹ (99 : Fin 100) = 99 := by
    conv_lhs => rw [← hWp99]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 36 := by
    rw [← hWp36, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 99 = 99
    rw [Equiv.Perm.mul_apply, hWpInv99, hWq99]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq36]

theorem orderOf_conj_eq (s x : J2) : orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

/--
A regular normal subgroup of order `100` is impossible: the order-five
count would be `36`, `63`, or `99`, but the unique Sylow 5-subgroup (of
order at most `25`) can hold at most `24` order-five elements.
-/
theorem regular_case_absurd (N : Subgroup J2) (hN : N.Normal)
    (hb : N.subgroupOf StabLast = ⊥) (hcard : Nat.card N = 100) : False := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : Fintype.card N = 100 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  -- Cauchy: an element of order 5
  obtain ⟨z0, hz0⟩ :=
    exists_prime_orderOf_dvd_card (G := N) 5 (by rw [hF]; norm_num)
  -- the set of order-five elements and its image on the vertices
  set K := Finset.univ.filter (fun n : N => orderOf n = 5) with hK
  have hz0K : z0 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz0⟩
  -- `|N| = 100` forces a unique Sylow 5-subgroup
  obtain ⟨P0, hP0⟩ : ∃ P0 : Sylow 5 N, ∀ Q : Sylow 5 N, Q = P0 := by
    have hmod := card_sylow_modEq_one 5 N
    have hmod' : Nat.card (Sylow 5 N) % 5 = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have hdvd : Nat.card (Sylow 5 N) ∣ 100 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 N))
      refine (P.card_dvd_index).trans ?_
      exact Dvd.intro_left _ (by rw [P.1.card_mul_index, hcard])
    have hle : Nat.card (Sylow 5 N) ≤ 100 := Nat.le_of_dvd (by norm_num) hdvd
    have hforce : ∀ k < 101, k ∣ 100 → k % 5 = 1 → k = 1 := by decide
    have hn5 : Nat.card (Sylow 5 N) = 1 :=
      hforce _ (Nat.lt_succ_of_le hle) hdvd hmod'
    rw [Nat.card_eq_one_iff_exists] at hn5
    exact hn5
  -- every order-five element lies in the unique Sylow subgroup
  have hmemP0 : ∀ n : N, orderOf n = 5 → n ∈ P0.1 := by
    intro n hn
    have hz : IsPGroup 5 (Subgroup.zpowers n) := by
      apply IsPGroup.of_card
      rw [Nat.card_zpowers, hn, pow_one]
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    rw [hP0 Q] at hQ
    exact hQ (Subgroup.mem_zpowers n)
  -- the Sylow subgroup has at most 25 elements
  have hcardP0 : Nat.card P0.1 ≤ 25 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P0.2
    have hdvdP : Nat.card P0.1 ∣ 100 := by
      rw [← hcard]
      exact Subgroup.card_subgroup_dvd_card P0.1
    rw [hn] at hdvdP ⊢
    have h5n : 5 ^ n ≤ 100 := Nat.le_of_dvd (by norm_num) hdvdP
    have hn2 : n ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h125 : 5 ^ 3 ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hgt
      norm_num at h125
      omega
    calc 5 ^ n ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) hn2
      _ = 25 := by norm_num
  -- hence at most 25 order-five elements
  have hKcard : K.card ≤ 25 := by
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
      _ ≤ 25 := hcardP0
  -- the vertex map n ↦ n · * is injective on N
  have hphi_inj : ∀ n m : N, n.1.1 99 = m.1.1 99 → n = m := by
    intro n m h
    have hmem : (m.1⁻¹ * n.1) ∈ N := N.mul_mem (N.inv_mem m.2) n.2
    have hfix : (m.1⁻¹ * n.1).1 99 = 99 := by
      change (m.1.1⁻¹ * n.1.1) 99 = 99
      rw [Equiv.Perm.mul_apply, h, perm_inv_apply_self]
    have := eq_one_of_fixes_star N hb hmem hfix
    have hmn : m.1⁻¹ * n.1 = 1 := this
    have : n.1 = m.1 := by
      rw [← one_mul n.1, ← mul_inv_cancel m.1, mul_assoc, hmn, mul_one]
    exact Subtype.ext this
  -- order-five elements move *
  have hK_moves : ∀ n : N, n ∈ K → n.1.1 99 ≠ 99 := by
    intro n hn h
    have h1 : n.1 = 1 := eq_one_of_fixes_star N hb n.2 h
    have : orderOf n = 5 := (Finset.mem_filter.mp hn).2
    have hn1 : n = 1 := Subtype.ext h1
    rw [hn1, orderOf_one] at this
    norm_num at this
  -- conjugation by a stabilizer element permutes K compatibly
  have hconj : ∀ (s : J2), s.1 99 = 99 → ∀ n : N, n ∈ K →
      ∃ m : N, m ∈ K ∧ m.1.1 99 = s.1 (n.1.1 99) := by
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
    · change (s.1 * n.1.1 * s.1⁻¹) 99 = s.1 (n.1.1 99)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      congr 2
      conv_lhs => rw [← hs]
      exact perm_inv_apply_self _ _
  -- the image of K on the vertices
  set Kimg := K.image (fun n : N => n.1.1 99) with hKimg
  have hcard_eq : Kimg.card = K.card := by
    rw [hKimg]
    apply Finset.card_image_of_injOn
    intro n _ m _ h
    exact hphi_inj n m h
  -- closure under the stabilizer orbits
  have hclose_fam : ∀ x ∈ Kimg, x ∈ nbrs 99 → ∀ y ∈ nbrs 99, y ∈ Kimg := by
    intro x hx hxn y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs99, hsx⟩ := stab_fam_witness x y hxn hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs99 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hclose_sec : ∀ x ∈ Kimg, x ∉ nbrs 99 → x ≠ 99 →
      ∀ y ∉ nbrs 99, y ≠ 99 → y ∈ Kimg := by
    intro x hx hxn hx99 y hy hy99
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs99, hsx⟩ := stab_secant_witness x y hxn hx99 hy hy99
    obtain ⟨m, hmK, hm⟩ := hconj s hs99 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  -- Kimg avoids *
  have hKimg99 : (99 : Fin 100) ∉ Kimg := by
    intro h
    obtain ⟨n, hnK, hn⟩ := Finset.mem_image.mp h
    exact hK_moves n hnK hn
  -- case analysis on which orbits Kimg touches
  have hz0img : z0.1.1 99 ∈ Kimg := by
    rw [hKimg]
    exact Finset.mem_image_of_mem _ hz0K
  by_cases hA : ∃ x ∈ Kimg, x ∈ nbrs 99
  · by_cases hB : ∃ x ∈ Kimg, x ∉ nbrs 99 ∧ x ≠ 99
    · -- both orbits: Kimg = everything except *
      have : Kimg = Finset.univ.erase 99 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          exact Finset.mem_erase.mpr
            ⟨fun h => hKimg99 (h ▸ hy), Finset.mem_univ _⟩
        · intro hy
          have hy99 : y ≠ 99 := (Finset.mem_erase.mp hy).1
          by_cases hyn : y ∈ nbrs 99
          · obtain ⟨x, hx, hxn⟩ := hA
            exact hclose_fam x hx hxn y hyn
          · obtain ⟨x, hx, hxn, hx99⟩ := hB
            exact hclose_sec x hx hxn hx99 y hyn hy99
      rw [this] at hcard_eq
      have : K.card = 99 := by
        rw [← hcard_eq]
        decide
      omega
    · -- family vertices only
      push Not at hB
      have : Kimg = nbrs 99 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          by_contra hyn
          have hy99 : y ≠ 99 := fun h => hKimg99 (h ▸ hy)
          exact hy99 (hB y hy hyn)
        · intro hy
          obtain ⟨x, hx, hxn⟩ := hA
          exact hclose_fam x hx hxn y hy
      rw [this] at hcard_eq
      have : K.card = 36 := by
        rw [← hcard_eq]
        decide
      omega
  · -- secant vertices only
    push Not at hA
    have hz0n : z0.1.1 99 ∉ nbrs 99 := hA _ hz0img
    have hz099 : z0.1.1 99 ≠ 99 := hK_moves z0 hz0K
    have : Kimg = (Finset.univ.erase 99) \ nbrs 99 := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        have hy99 : y ≠ 99 := fun h => hKimg99 (h ▸ hy)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy99, Finset.mem_univ _⟩, hA y hy⟩
      · intro hy
        obtain ⟨hy', hyn⟩ := Finset.mem_sdiff.mp hy
        have hy99 : y ≠ 99 := (Finset.mem_erase.mp hy').1
        exact hclose_sec _ hz0img hz0n hz099 y hyn hy99
    rw [this] at hcard_eq
    have : K.card = 63 := by
      rw [← hcard_eq]
      decide
    omega

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup J2) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  have horbit := normal_orbit_star_eq_univ N hN hnN hp
  have hcardN := card_normal_eq_100_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  haveI : IsSimpleGroup StabLast := isSimpleGroup_stabLast
  have hnormal : (N.subgroupOf StabLast).Normal := hN.subgroupOf StabLast
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcard100 : Nat.card N = 100 := by
      rw [hcardN, hb, Subgroup.card_bot]
    exact regular_case_absurd N hN hb hcard100
  · have hcardS : Nat.card (N.subgroupOf StabLast) = 6048 := by
      rw [ht, Subgroup.card_top]
      exact card_stabLast
    have hcard : Nat.card N = Nat.card J2 := by
      rw [hcardN, hcardS, J2Cardinality.card_J2]
    exact Subgroup.eq_top_of_card_eq N hcard

theorem nontrivial_J2 : Nontrivial J2 := by
  refine ⟨⟨⟨j2a, j2a_mem_J2Subgroup⟩, 1, ?_⟩⟩
  intro h
  exact J2FamilyHom.j2a_ne_one (by simpa using congrArg Subtype.val h)

/-- The Hall-Janko group `J2` is simple. -/
theorem simple_J2 : IsSimpleGroup J2 :=
  { toNontrivial := nontrivial_J2
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end J2Simplicity
end Sporadic

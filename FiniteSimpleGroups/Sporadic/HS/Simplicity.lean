/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.PointStabilizer

/-!
# Simplicity of HS

The point-stabilizer argument, adapted to the rank-3 action on the 100
vertices of the Higman-Sims graph (`HS` is not 2-transitive; the pairs
split into edges and non-edges of the graph):

Let `N` be a nontrivial normal subgroup and `S` the stabilizer of `*`
(the embedded `M22`, simple by `simple_M22`).

1. `HS` is transitive on ordered edges and on ordered non-edges (word
   certificates through the base pairs `(*,0)` and `(*, B0-vertex)`), so a
   nontrivial normal subgroup can move along every edge, or along every
   non-edge.  Since both the graph and its complement have diameter two
   (`decide` certificates), `N` is transitive either way.
2. Orbit-stabilizer: `|N| = 100 * |N ∩ S|`.
3. `N ∩ S ⊴ S` and `S` is simple, so `N ∩ S = ⊥` or `S ≤ N`; in the second
   case `|N| = 44352000` and `N = ⊤`.
4. If `N ∩ S = ⊥`: `|N| = 100` and `n ↦ n · *` is an `S`-equivariant
   bijection from `N` to the vertices.  The `S`-orbits on the non-`*`
   vertices are the 22 points and the 77 hexads, so the number of elements
   of order 5 in `N` is `22`, `77`, or `99`; but that count is divisible
   by `φ(5) = 4` in any finite group, and Cauchy provides at least one
   element of order 5 — a contradiction.
-/

namespace Sporadic
namespace HSSimplicity

open HSCertificates HSCertificates.StabilizerChain HSCertificates.Graph
open HSPointStabilizer

/-! ## Permutation helpers -/

theorem perm_apply_inv_self (f : Perm100) (x : Fin 100) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Perm100) (x : Fin 100) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Orbital transitivity certificates -/

/-- Move the base edge `(*, 0)` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin 100) (hxy : y ∈ nbrs x) :
    ∃ g : HS, g.1 99 = x ∧ g.1 0 = y := by
  classical
  set A := Word.toHS (levelOneWord x) with hA
  have hA99 : A.1 (99 : Fin 100) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 99 := by
    rw [← hA99, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∈ nbrs 99 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (HS_preserves_nbrs A)
    have := mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  set B := Word.toHS (levelTwoWord z) with hB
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
    ∃ g : HS, g.1 p = u ∧ g.1 q = v := by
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

/-- Move the base non-edge `(*, 22)` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin 100)
    (hxy : y ∉ nbrs x) (hne : y ≠ x) :
    ∃ g : HS, g.1 99 = x ∧ g.1 22 = y := by
  classical
  set A := Word.toHS (levelOneWord x) with hA
  have hA99 : A.1 (99 : Fin 100) = x := by
    simpa [hA] using levelOneWord_maps_star_all x
  have hAinv : A.1⁻¹ x = 99 := by
    rw [← hA99, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∉ nbrs 99 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv (HS_preserves_nbrs A)
    have := not_mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  have hz99 : z ≠ 99 := by
    intro h
    apply hne
    have : y = A.1 (99 : Fin 100) := by
      rw [← h, hzdef, perm_apply_inv_self]
    rw [this, hA99]
  set C := Word.toHS (hexadWord z) with hC
  have hCfix : C.1 (99 : Fin 100) = 99 := by
    simpa [hC] using hexadWord_fixes_star_all z hz hz99
  have hC22 : C.1 (22 : Fin 100) = z := by
    simpa [hC] using hexadWord_maps_22_all z hz hz99
  refine ⟨A * C, ?_, ?_⟩
  · change (A.1 * C.1) 99 = x
    rw [Equiv.Perm.mul_apply, hCfix, hA99]
  · change (A.1 * C.1) 22 = y
    rw [Equiv.Perm.mul_apply, hC22, hzdef, perm_apply_inv_self]

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin 100)
    (hpq : q ∉ nbrs p) (hqp : q ≠ p) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ g : HS, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨g2, h2u, h2v⟩ := nonedge_witness_from_base u v huv hvu
  have hinvp : g1.1⁻¹ p = 99 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = 22 := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-! ## Transitivity of nontrivial normal subgroups -/

theorem exists_moved_of_ne_bot (N : Subgroup HS) (hbot : N ≠ ⊥) :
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
theorem normal_edge_witness (N : Subgroup HS) (hN : N.Normal)
    {n : HS} (hnN : n ∈ N) {p : Fin 100} (hadj : n.1 p ∈ nbrs p)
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
theorem normal_nonedge_witness (N : Subgroup HS) (hN : N.Normal)
    {n : HS} (hnN : n ∈ N) {p : Fin 100} (hnadj : n.1 p ∉ nbrs p)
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
theorem normal_star_witness (N : Subgroup HS) (hN : N.Normal)
    {n : HS} (hnN : n ∈ N) {p : Fin 100} (hp : n.1 p ≠ p) (x : Fin 100) :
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

theorem normal_orbit_star_eq_univ (N : Subgroup HS) (hN : N.Normal)
    {n : HS} (hnN : n ∈ N) {p : Fin 100} (hp : n.1 p ≠ p) :
    MulAction.orbit N (99 : Fin 100) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := normal_star_witness N hN hnN hp x
    exact ⟨⟨m, hmN⟩, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

theorem card_normal_eq_100_mul_stab (N : Subgroup HS)
    (horbit : MulAction.orbit N (99 : Fin 100) = Set.univ) :
    Nat.card N = 100 * Nat.card (MulAction.stabilizer N (99 : Fin 100)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N (99 : Fin 100)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer N (99 : Fin 100))]
  simp

/-- The stabilizer of `*` inside `N` matches `N` viewed inside `StabLast`. -/
def stabInNEquiv (N : Subgroup HS) :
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

theorem card_stabInN_eq (N : Subgroup HS) :
    Nat.card (MulAction.stabilizer N (99 : Fin 100)) =
      Nat.card (N.subgroupOf StabLast) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## Order-five counting: `φ(5) = 4` divides the count -/

/-- In a finite group, the number of elements of order five is divisible by
four: the elements of order five partition into the generator quadruples
`{x, x², x³, x⁴}` of the distinct cyclic subgroups of order five. -/
theorem card_orderOf_eq_five_dvd (G : Type*) [Group G] [Fintype G] :
    4 ∣ (Finset.univ.filter (fun x : G => orderOf x = 5)).card := by
  classical
  set S := Finset.univ.filter (fun x : G => orderOf x = 5) with hS
  have horder : ∀ x ∈ S, orderOf x = 5 := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  -- each fiber of x ↦ zpowers x is the four-element generator set
  have hfiber : ∀ x ∈ S,
      S.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x) =
        {x, x ^ 2, x ^ 3, x ^ 4} := by
    intro x hx
    have hx5 : orderOf x = 5 := horder x hx
    have hpow_mem : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → x ^ k ∈ S ∧
        Subgroup.zpowers (x ^ k) = Subgroup.zpowers x := by
      intro k hk1 hk4
      have hord : orderOf (x ^ k) = 5 := by
        rw [orderOf_pow' x (by omega), hx5]
        interval_cases k <;> decide
      constructor
      · rw [hS, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hord⟩
      · apply le_antisymm
        · rw [Subgroup.zpowers_le]
          exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k
        · have hcard1 : Nat.card (Subgroup.zpowers (x ^ k)) = 5 := by
            rw [Nat.card_zpowers, hord]
          have hcard2 : Nat.card (Subgroup.zpowers x) = 5 := by
            rw [Nat.card_zpowers, hx5]
          intro y hy
          have hle : Subgroup.zpowers (x ^ k) ≤ Subgroup.zpowers x := by
            rw [Subgroup.zpowers_le]
            exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k
          have : (Subgroup.zpowers (x ^ k) : Set G) = Subgroup.zpowers x := by
            apply Set.eq_of_subset_of_ncard_le
            · exact hle
            · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
                SetLike.coe_sort_coe, SetLike.coe_sort_coe, hcard1, hcard2]
            · exact Set.toFinite _
          rw [← SetLike.mem_coe, ← this, SetLike.mem_coe] at hy
          exact hy
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hyz⟩ := Finset.mem_filter.mp hy
      have hy5 : orderOf y = 5 := horder y hyS
      -- y generates the same C5, hence is a power x^k with k ∈ {1,2,3,4}
      have hymem : y ∈ Subgroup.zpowers x := by
        rw [← hyz]
        exact Subgroup.mem_zpowers y
      have hymem' : y ∈ Submonoid.powers x :=
        mem_powers_iff_mem_zpowers.mpr hymem
      rw [Submonoid.mem_powers_iff] at hymem'
      obtain ⟨k0, hk0⟩ := hymem'
      have hk : x ^ (k0 % 5) = y := by
        calc x ^ (k0 % 5) = x ^ (k0 % orderOf x) := by rw [hx5]
          _ = x ^ k0 := pow_mod_orderOf x k0
          _ = y := hk0
      have hklt : k0 % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hkne : k0 % 5 ≠ 0 := by
        intro h
        rw [h, pow_zero] at hk
        rw [← hk, orderOf_one] at hy5
        norm_num at hy5
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcases : k0 % 5 = 1 ∨ k0 % 5 = 2 ∨ k0 % 5 = 3 ∨ k0 % 5 = 4 := by
        omega
      rcases hcases with h | h | h | h
      · left
        rw [← hk, h, pow_one]
      · right; left
        rw [← hk, h]
      · right; right; left
        rw [← hk, h]
      · right; right; right
        rw [← hk, h]
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [Finset.mem_filter]
        exact ⟨hx, rfl⟩
      · rw [Finset.mem_filter]
        exact ⟨(hpow_mem 2 (by norm_num) (by norm_num)).1,
          (hpow_mem 2 (by norm_num) (by norm_num)).2⟩
      · rw [Finset.mem_filter]
        exact ⟨(hpow_mem 3 (by norm_num) (by norm_num)).1,
          (hpow_mem 3 (by norm_num) (by norm_num)).2⟩
      · rw [Finset.mem_filter]
        exact ⟨(hpow_mem 4 (by norm_num) (by norm_num)).1,
          (hpow_mem 4 (by norm_num) (by norm_num)).2⟩
  -- each fiber has exactly four elements
  have hfibercard : ∀ x ∈ S,
      (S.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)).card = 4 := by
    intro x hx
    have hx5 : orderOf x = 5 := horder x hx
    rw [hfiber x hx]
    have hinj : ∀ i j : ℕ, i < 5 → j < 5 → x ^ i = x ^ j → i = j := by
      intro i j hi hj hij
      have := pow_injOn_Iio_orderOf (x := x)
      rw [hx5] at this
      exact this (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) hij
    have h12 : x ≠ x ^ 2 := by
      intro h
      have := hinj 1 2 (by norm_num) (by norm_num) (by rw [pow_one]; exact h)
      norm_num at this
    have h13 : x ≠ x ^ 3 := by
      intro h
      have := hinj 1 3 (by norm_num) (by norm_num) (by rw [pow_one]; exact h)
      norm_num at this
    have h14 : x ≠ x ^ 4 := by
      intro h
      have := hinj 1 4 (by norm_num) (by norm_num) (by rw [pow_one]; exact h)
      norm_num at this
    have h23 : x ^ 2 ≠ x ^ 3 := by
      intro h
      have := hinj 2 3 (by norm_num) (by norm_num) h
      norm_num at this
    have h24 : x ^ 2 ≠ x ^ 4 := by
      intro h
      have := hinj 2 4 (by norm_num) (by norm_num) h
      norm_num at this
    have h34 : x ^ 3 ≠ x ^ 4 := by
      intro h
      have := hinj 3 4 (by norm_num) (by norm_num) h
      norm_num at this
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]
  -- sum the fibers
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := fun x => Subgroup.zpowers x) (s := S)
    (t := S.image (fun x => Subgroup.zpowers x))
    (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [hcount]
  refine Finset.dvd_sum ?_
  intro H hH
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hH
  rw [hfibercard x hx]

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_star (N : Subgroup HS)
    (hb : N.subgroupOf StabLast = ⊥)
    {m : HS} (hmN : m ∈ N) (hfix : m.1 99 = 99) : m = 1 := by
  have hmS : m ∈ StabLast := by
    rw [StabLast, MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : StabLast) ∈ N.subgroupOf StabLast :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

/-- Stabilizer words moving any point (neighbour of `*`) to any point. -/
theorem stab_point_witness (p q : Fin 100)
    (hp : p ∈ nbrs 99) (hq : q ∈ nbrs 99) :
    ∃ s : HS, s.1 99 = 99 ∧ s.1 p = q := by
  set Wp := Word.toHS (levelTwoWord p) with hWp
  set Wq := Word.toHS (levelTwoWord q) with hWq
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

/-- Stabilizer words moving any hexad vertex to any hexad vertex. -/
theorem stab_hexad_witness (p q : Fin 100)
    (hp : p ∉ nbrs 99) (hp99 : p ≠ 99) (hq : q ∉ nbrs 99) (hq99 : q ≠ 99) :
    ∃ s : HS, s.1 99 = 99 ∧ s.1 p = q := by
  set Wp := Word.toHS (hexadWord p) with hWp
  set Wq := Word.toHS (hexadWord q) with hWq
  have hWp22 : Wp.1 (22 : Fin 100) = p := by
    simpa [hWp] using hexadWord_maps_22_all p hp hp99
  have hWp99 : Wp.1 (99 : Fin 100) = 99 := by
    simpa [hWp] using hexadWord_fixes_star_all p hp hp99
  have hWq22 : Wq.1 (22 : Fin 100) = q := by
    simpa [hWq] using hexadWord_maps_22_all q hq hq99
  have hWq99 : Wq.1 (99 : Fin 100) = 99 := by
    simpa [hWq] using hexadWord_fixes_star_all q hq hq99
  have hWpInv99 : Wp.1⁻¹ (99 : Fin 100) = 99 := by
    conv_lhs => rw [← hWp99]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 22 := by
    rw [← hWp22, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 99 = 99
    rw [Equiv.Perm.mul_apply, hWpInv99, hWq99]
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp, hWq22]

theorem orderOf_conj_eq (s x : HS) : orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

/--
A regular normal subgroup of order `100` is impossible: the order-five
count would be `22`, `77`, or `99`, none of which is divisible by four.
-/
theorem regular_case_absurd (N : Subgroup HS) (hN : N.Normal)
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
  have hdvd : 4 ∣ K.card := card_orderOf_eq_five_dvd N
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
  have hconj : ∀ (s : HS), s.1 99 = 99 → ∀ n : N, n ∈ K →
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
  have hclose_pt : ∀ x ∈ Kimg, x ∈ nbrs 99 → ∀ y ∈ nbrs 99, y ∈ Kimg := by
    intro x hx hxn y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs99, hsx⟩ := stab_point_witness x y hxn hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs99 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hclose_hex : ∀ x ∈ Kimg, x ∉ nbrs 99 → x ≠ 99 →
      ∀ y ∉ nbrs 99, y ≠ 99 → y ∈ Kimg := by
    intro x hx hxn hx99 y hy hy99
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs99, hsx⟩ := stab_hexad_witness x y hxn hx99 hy hy99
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
            exact hclose_pt x hx hxn y hyn
          · obtain ⟨x, hx, hxn, hx99⟩ := hB
            exact hclose_hex x hx hxn hx99 y hyn hy99
      rw [this] at hcard_eq
      have : K.card = 99 := by
        rw [← hcard_eq]
        decide
      omega
    · -- points only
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
          exact hclose_pt x hx hxn y hy
      rw [this] at hcard_eq
      have : K.card = 22 := by
        rw [← hcard_eq]
        decide
      omega
  · -- hexads only
    push Not at hA
    have hz0x := hz0img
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
        exact hclose_hex _ hz0img hz0n hz099 y hyn hy99
    rw [this] at hcard_eq
    have : K.card = 77 := by
      rw [← hcard_eq]
      decide
    omega

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup HS) (hN : N.Normal) :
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
  · have hcardS : Nat.card (N.subgroupOf StabLast) = 443520 := by
      rw [ht, Subgroup.card_top]
      exact card_stabLast
    have hcard : Nat.card N = Nat.card HS := by
      rw [hcardN, hcardS, HSCardinality.card_HS]
    exact Subgroup.eq_top_of_card_eq N hcard

set_option maxRecDepth 400000 in
theorem hsa_ne_one' : hsa ≠ 1 := by
  intro h
  have h0 : hsa (0 : Fin 100) = 0 := by
    rw [h]
    rfl
  exact absurd h0 (by decide)

theorem nontrivial_HS : Nontrivial HS := by
  refine ⟨⟨⟨hsa, hsa_mem_HSSubgroup⟩, 1, ?_⟩⟩
  intro h
  exact hsa_ne_one' (by simpa using congrArg Subtype.val h)

/-- The Higman-Sims group `HS` is simple. -/
theorem simple_HS : IsSimpleGroup HS :=
  { toNontrivial := nontrivial_HS
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end HSSimplicity
end Sporadic

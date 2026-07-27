/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.G24.Cardinality
import FiniteSimpleGroups.Sporadic.G24.ChainWords315
import Mathlib.GroupTheory.Sylow

/-!
# Simplicity of `G2(4)`

The McLaughlin playbook adapted to the 416-point graph: a nontrivial
normal subgroup moves some point, conjugation by edge and non-edge
witnesses makes it transitive, and the orbit-stabilizer theorem splits
`|N| = 416 * |N ∩ Stab|`.  The intersection with the point stabilizer
is normal there; since the stabilizer is the simple group `J2`, the
intersection is trivial or everything.  The trivial (regular) case
dies on a Sylow-13 count against the suborbit sizes `{100, 315, 415}`,
and the full case forces `N = ⊤` by cardinality.
-/

namespace Sporadic
namespace G24Simplicity

open Equiv G24Graph G24Words G24Descent

theorem perm_apply_inv_self (f : Equiv.Perm (Fin 416)) (x : Fin 416) :
    f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Equiv.Perm (Fin 416)) (x : Fin 416) :
    f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-- Package a word as a subgroup element. -/
def wordEl (w : Word) : G24T :=
  ⟨Word.eval w, G24Cardinality.eval_mem w⟩

/-! ## Membership bridges for the word point lists -/

set_option maxHeartbeats 25600000 in
-- Level-1 points are exactly the neighbour segment.
set_option maxRecDepth 400000 in
theorem mem_levelOneWordPts_iff :
    ∀ x : Fin 416, x ∈ G24Chain.levelOneWordPts ↔ x.val < 100 := by
  decide +kernel

set_option maxHeartbeats 25600000 in
-- The neighbour row of infinity is the first segment.
set_option maxRecDepth 400000 in
theorem mem_nbrs_inf_iff :
    ∀ x : Fin 416, x ∈ nbrs (415 : Fin 416) ↔ x.val < 100 := by
  decide +kernel

/-! ## Diameter-two witnesses at the base point -/

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate.
set_option maxRecDepth 400000 in
private theorem common_nbr_415_0 :
    ∀ x : Fin 416, 0 ≤ x.val → x.val < 104 →
      x ∉ nbrs (415 : Fin 416) → x ≠ 415 →
      ∃ w : Fin 416, w ∈ nbrs (415 : Fin 416) ∧ w ∈ nbrs x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate.
set_option maxRecDepth 400000 in
private theorem common_nbr_415_1 :
    ∀ x : Fin 416, 104 ≤ x.val → x.val < 208 →
      x ∉ nbrs (415 : Fin 416) → x ≠ 415 →
      ∃ w : Fin 416, w ∈ nbrs (415 : Fin 416) ∧ w ∈ nbrs x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate.
set_option maxRecDepth 400000 in
private theorem common_nbr_415_2 :
    ∀ x : Fin 416, 208 ≤ x.val → x.val < 312 →
      x ∉ nbrs (415 : Fin 416) → x ≠ 415 →
      ∃ w : Fin 416, w ∈ nbrs (415 : Fin 416) ∧ w ∈ nbrs x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate.
set_option maxRecDepth 400000 in
private theorem common_nbr_415_3 :
    ∀ x : Fin 416, 312 ≤ x.val → x.val < 416 →
      x ∉ nbrs (415 : Fin 416) → x ≠ 415 →
      ∃ w : Fin 416, w ∈ nbrs (415 : Fin 416) ∧ w ∈ nbrs x := by
  decide +kernel

theorem common_nbr_415 :
    ∀ x : Fin 416, x ∉ nbrs (415 : Fin 416) → x ≠ 415 →
      ∃ w : Fin 416, w ∈ nbrs (415 : Fin 416) ∧ w ∈ nbrs x := by
  intro x hx hx415
  rcases Nat.lt_or_ge x.val 104 with h1 | h1
  · exact common_nbr_415_0 x (by omega) h1 hx hx415
  rcases Nat.lt_or_ge x.val 208 with h2 | h2
  · exact common_nbr_415_1 x h1 h2 hx hx415
  rcases Nat.lt_or_ge x.val 312 with h3 | h3
  · exact common_nbr_415_2 x h2 h3 hx hx415
  exact common_nbr_415_3 x h3 x.isLt hx hx415

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate (non-neighbour side).
set_option maxRecDepth 400000 in
private theorem common_non_nbr_415_0 :
    ∀ x : Fin 416, 0 ≤ x.val → x.val < 104 →
      x ∈ nbrs (415 : Fin 416) →
      ∃ w : Fin 416, w ∉ nbrs (415 : Fin 416) ∧ w ≠ 415 ∧
        w ∉ nbrs x ∧ w ≠ x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate (non-neighbour side).
set_option maxRecDepth 400000 in
private theorem common_non_nbr_415_1 :
    ∀ x : Fin 416, 104 ≤ x.val → x.val < 208 →
      x ∈ nbrs (415 : Fin 416) →
      ∃ w : Fin 416, w ∉ nbrs (415 : Fin 416) ∧ w ≠ 415 ∧
        w ∉ nbrs x ∧ w ≠ x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate (non-neighbour side).
set_option maxRecDepth 400000 in
private theorem common_non_nbr_415_2 :
    ∀ x : Fin 416, 208 ≤ x.val → x.val < 312 →
      x ∈ nbrs (415 : Fin 416) →
      ∃ w : Fin 416, w ∉ nbrs (415 : Fin 416) ∧ w ≠ 415 ∧
        w ∉ nbrs x ∧ w ≠ x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Sharded diameter-two certificate (non-neighbour side).
set_option maxRecDepth 400000 in
private theorem common_non_nbr_415_3 :
    ∀ x : Fin 416, 312 ≤ x.val → x.val < 416 →
      x ∈ nbrs (415 : Fin 416) →
      ∃ w : Fin 416, w ∉ nbrs (415 : Fin 416) ∧ w ≠ 415 ∧
        w ∉ nbrs x ∧ w ≠ x := by
  decide +kernel

theorem common_non_nbr_415 :
    ∀ x : Fin 416, x ∈ nbrs (415 : Fin 416) →
      ∃ w : Fin 416, w ∉ nbrs (415 : Fin 416) ∧ w ≠ 415 ∧
        w ∉ nbrs x ∧ w ≠ x := by
  intro x hx
  rcases Nat.lt_or_ge x.val 104 with h1 | h1
  · exact common_non_nbr_415_0 x (by omega) h1 hx
  rcases Nat.lt_or_ge x.val 208 with h2 | h2
  · exact common_non_nbr_415_1 x h1 h2 hx
  rcases Nat.lt_or_ge x.val 312 with h3 | h3
  · exact common_non_nbr_415_2 x h2 h3 hx
  exact common_non_nbr_415_3 x h3 x.isLt hx

/-! ## Moving the base pairs anywhere -/

/-- Move the base edge `(415, 0)` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin 416) (hxy : y ∈ nbrs x) :
    ∃ g : G24T, g.1 415 = x ∧ g.1 0 = y := by
  set W := wordEl (G24Chain.levelZeroWord x) with hW
  have hW415 : W.1 (415 : Fin 416) = x := G24Chain.levelZeroWord_cert x
  have hWpres : PreservesNbrs W.1 :=
    G24Group.g24_preserves_nbrs W.1 W.2
  have hz : W.1⁻¹ y ∈ nbrs (415 : Fin 416) := by
    have h := (mem_nbrs_map_iff (v := (415 : Fin 416)) (w := W.1⁻¹ y)
      hWpres)
    rw [perm_apply_inv_self, hW415] at h
    exact h.mp hxy
  have hzpts : W.1⁻¹ y ∈ G24Chain.levelOneWordPts :=
    (mem_levelOneWordPts_iff _).mpr ((mem_nbrs_inf_iff _).mp hz)
  set S := wordEl (G24Chain.levelOneWord (W.1⁻¹ y)) with hS
  obtain ⟨hS415, hS0⟩ := G24Chain.levelOneWord_cert (W.1⁻¹ y) hzpts
  refine ⟨W * S, ?_, ?_⟩
  · change (W.1 * S.1) 415 = x
    rw [Equiv.Perm.mul_apply]
    rw [show S.1 (415 : Fin 416) = 415 from hS415, hW415]
  · change (W.1 * S.1) 0 = y
    rw [Equiv.Perm.mul_apply]
    rw [show S.1 (0 : Fin 416) = W.1⁻¹ y from hS0,
      perm_apply_inv_self]

/-- Move the base non-edge `(415, 100)` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin 416)
    (hxy : y ∉ nbrs x) (hyx : y ≠ x) :
    ∃ g : G24T, g.1 415 = x ∧ g.1 100 = y := by
  set W := wordEl (G24Chain.levelZeroWord x) with hW
  have hW415 : W.1 (415 : Fin 416) = x := G24Chain.levelZeroWord_cert x
  have hWpres : PreservesNbrs W.1 :=
    G24Group.g24_preserves_nbrs W.1 W.2
  have hz : W.1⁻¹ y ∉ nbrs (415 : Fin 416) := by
    intro hmem
    have h := (mem_nbrs_map_iff (v := (415 : Fin 416)) (w := W.1⁻¹ y)
      hWpres)
    rw [perm_apply_inv_self, hW415] at h
    exact hxy (h.mpr hmem)
  have hz415 : W.1⁻¹ y ≠ 415 := by
    intro hcon
    apply hyx
    have := congrArg W.1 hcon
    rw [perm_apply_inv_self, hW415] at this
    exact this
  have hzpts : W.1⁻¹ y ∈ G24Chain.level1bWordPts := by
    rw [G24Chain.mem_level1bWordPts _]
    constructor
    · by_contra hlt
      push Not at hlt
      exact hz ((mem_nbrs_inf_iff _).mpr hlt)
    · rcases Nat.lt_or_ge (W.1⁻¹ y).val 415 with h | h
      · exact h
      · exfalso
        apply hz415
        apply Fin.ext
        have := (W.1⁻¹ y).isLt
        omega
  set S := wordEl (G24Chain.level1bWord (W.1⁻¹ y)) with hS
  obtain ⟨hS415, hS100⟩ := G24Chain.level1bWord_cert (W.1⁻¹ y) hzpts
  refine ⟨W * S, ?_, ?_⟩
  · change (W.1 * S.1) 415 = x
    rw [Equiv.Perm.mul_apply]
    rw [show S.1 (415 : Fin 416) = 415 from hS415, hW415]
  · change (W.1 * S.1) 100 = y
    rw [Equiv.Perm.mul_apply]
    rw [show S.1 (100 : Fin 416) = W.1⁻¹ y from hS100,
      perm_apply_inv_self]

/-- Move any ordered edge to any ordered edge. -/
theorem edge_witness (p q u v : Fin 416) (hpq : q ∈ nbrs p)
    (huv : v ∈ nbrs u) :
    ∃ g : G24T, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨gp, hgp415, hgp0⟩ := edge_witness_from_base p q hpq
  obtain ⟨gu, hgu415, hgu0⟩ := edge_witness_from_base u v huv
  refine ⟨gu * gp⁻¹, ?_, ?_⟩
  · change (gu.1 * gp.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ p = 415 by rw [← hgp415, perm_inv_apply_self]]
    exact hgu415
  · change (gu.1 * gp.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ q = 0 by rw [← hgp0, perm_inv_apply_self]]
    exact hgu0

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin 416) (hpq : q ∉ nbrs p)
    (hqp : q ≠ p) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ g : G24T, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨gp, hgp415, hgp100⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨gu, hgu415, hgu100⟩ := nonedge_witness_from_base u v huv hvu
  refine ⟨gu * gp⁻¹, ?_, ?_⟩
  · change (gu.1 * gp.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ p = 415 by rw [← hgp415, perm_inv_apply_self]]
    exact hgu415
  · change (gu.1 * gp.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ q = 100 by rw [← hgp100, perm_inv_apply_self]]
    exact hgu100

/-! ## Normal subgroups reach everything -/

theorem exists_moved_of_ne_bot (N : Subgroup G24T) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 416, n.1 p ≠ p := by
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

theorem normal_edge_witness (N : Subgroup G24T) (hN : N.Normal)
    {n : G24T} (hnN : n ∈ N) {p : Fin 416} (hadj : n.1 p ∈ nbrs p)
    (u v : Fin 416) (huv : v ∈ nbrs u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := edge_witness p (n.1 p) u v hadj huv
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [show g.1⁻¹ u = p from hinv]
  exact hgq

theorem normal_nonedge_witness (N : Subgroup G24T) (hN : N.Normal)
    {n : G24T} (hnN : n ∈ N) {p : Fin 416} (hnadj : n.1 p ∉ nbrs p)
    (hne : n.1 p ≠ p)
    (u v : Fin 416) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := nonedge_witness p (n.1 p) u v hnadj hne huv hvu
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [show g.1⁻¹ u = p from hinv]
  exact hgq

/-- A nontrivial normal subgroup reaches every vertex from 415. -/
theorem normal_inf_witness (N : Subgroup G24T) (hN : N.Normal)
    {n : G24T} (hnN : n ∈ N) {p : Fin 416} (hp : n.1 p ≠ p)
    (x : Fin 416) :
    ∃ m ∈ N, m.1 415 = x := by
  by_cases hx415 : x = 415
  · exact ⟨1, N.one_mem, by simp [hx415]⟩
  by_cases hadj : n.1 p ∈ nbrs p
  · by_cases hxadj : x ∈ nbrs 415
    · exact normal_edge_witness N hN hnN hadj 415 x hxadj
    · obtain ⟨w, hw415, hwx⟩ := common_nbr_415 x hxadj hx415
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_edge_witness N hN hnN hadj 415 w hw415
      obtain ⟨m2, hm2N, hm2⟩ := normal_edge_witness N hN hnN hadj w x
        (mem_nbrs_symm _ _ hwx)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 415 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
  · by_cases hxadj : x ∈ nbrs 415
    · obtain ⟨w, hw415, hw415', hwx, hwxne⟩ := common_non_nbr_415 x hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_nonedge_witness N hN hnN hadj hp 415 w hw415 hw415'
      have hxw : x ∉ nbrs w := fun h => hwx (mem_nbrs_symm _ _ h)
      obtain ⟨m2, hm2N, hm2⟩ :=
        normal_nonedge_witness N hN hnN hadj hp w x hxw (Ne.symm hwxne)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 415 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
    · exact normal_nonedge_witness N hN hnN hadj hp 415 x hxadj hx415

theorem normal_orbit_inf_eq_univ (N : Subgroup G24T) (hN : N.Normal)
    {n : G24T} (hnN : n ∈ N) {p : Fin 416} (hp : n.1 p ≠ p) :
    MulAction.orbit N (415 : Fin 416) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := normal_inf_witness N hN hnN hp x
    exact ⟨⟨m, hmN⟩,
      by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

/-- The stabilizer subgroup of 415 (as a subgroup of `G24T`). -/
abbrev GStabSub : Subgroup G24T :=
  MulAction.stabilizer G24T (415 : Fin 416)

theorem card_normal_eq_416_mul_stab (N : Subgroup G24T)
    (horbit : MulAction.orbit N (415 : Fin 416) = Set.univ) :
    Nat.card N =
      416 * Nat.card (MulAction.stabilizer N (415 : Fin 416)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N
      (415 : Fin 416)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card
    (α := MulAction.stabilizer N (415 : Fin 416))]
  simp

/-- The stabilizer of 415 inside `N` matches `N` viewed inside the
stabilizer subgroup. -/
def stabInNEquiv (N : Subgroup G24T) :
    MulAction.stabilizer N (415 : Fin 416) ≃*
      (N.subgroupOf GStabSub) where
  toFun g :=
    ⟨⟨g.1.1, by
      rw [MulAction.mem_stabilizer_iff]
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

theorem card_stabInN_eq (N : Subgroup G24T) :
    Nat.card (MulAction.stabilizer N (415 : Fin 416)) =
      Nat.card (N.subgroupOf GStabSub) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The regular case is impossible -/

theorem eq_one_of_fixes_inf (N : Subgroup G24T)
    (hb : N.subgroupOf GStabSub = ⊥)
    {m : G24T} (hmN : m ∈ N) (hfix : m.1 415 = 415) : m = 1 := by
  have hmS : m ∈ GStabSub := by
    rw [MulAction.mem_stabilizer_iff]
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
  have hmem : (⟨m, hmS⟩ : GStabSub) ∈ N.subgroupOf GStabSub :=
    Subgroup.mem_subgroupOf.mpr hmN
  rw [hb, Subgroup.mem_bot] at hmem
  exact Subtype.ext_iff.mp hmem

/-- Stabilizer words moving any neighbour to any neighbour. -/
theorem stab_nbr_witness (p q : Fin 416)
    (hp : p ∈ nbrs 415) (hq : q ∈ nbrs 415) :
    ∃ s : G24T, s.1 415 = 415 ∧ s.1 p = q := by
  have hppts : p ∈ G24Chain.levelOneWordPts :=
    (mem_levelOneWordPts_iff _).mpr ((mem_nbrs_inf_iff _).mp hp)
  have hqpts : q ∈ G24Chain.levelOneWordPts :=
    (mem_levelOneWordPts_iff _).mpr ((mem_nbrs_inf_iff _).mp hq)
  set Wp := wordEl (G24Chain.levelOneWord p) with hWp
  set Wq := wordEl (G24Chain.levelOneWord q) with hWq
  obtain ⟨hWp415, hWp0⟩ := G24Chain.levelOneWord_cert p hppts
  obtain ⟨hWq415, hWq0⟩ := G24Chain.levelOneWord_cert q hqpts
  have hWpInv415 : Wp.1⁻¹ (415 : Fin 416) = 415 := by
    conv_lhs => rw [show (415 : Fin 416) = Wp.1 415 from hWp415.symm]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 0 := by
    rw [show p = Wp.1 0 from hWp0.symm, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 415 = 415
    rw [Equiv.Perm.mul_apply, hWpInv415]
    exact hWq415
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp]
    exact hWq0

/-- Stabilizer words moving any non-neighbour to any non-neighbour. -/
theorem stab_far_witness (p q : Fin 416)
    (hp : p ∉ nbrs 415) (hp415 : p ≠ 415)
    (hq : q ∉ nbrs 415) (hq415 : q ≠ 415) :
    ∃ s : G24T, s.1 415 = 415 ∧ s.1 p = q := by
  have hbnd : ∀ r : Fin 416, r ∉ nbrs (415 : Fin 416) → r ≠ 415 →
      r ∈ G24Chain.level1bWordPts := by
    intro r hr hr415
    rw [G24Chain.mem_level1bWordPts _]
    constructor
    · by_contra hlt
      push Not at hlt
      exact hr ((mem_nbrs_inf_iff _).mpr hlt)
    · rcases Nat.lt_or_ge r.val 415 with h | h
      · exact h
      · exfalso
        apply hr415
        apply Fin.ext
        have := r.isLt
        omega
  set Wp := wordEl (G24Chain.level1bWord p) with hWp
  set Wq := wordEl (G24Chain.level1bWord q) with hWq
  obtain ⟨hWp415, hWp100⟩ := G24Chain.level1bWord_cert p (hbnd p hp hp415)
  obtain ⟨hWq415, hWq100⟩ := G24Chain.level1bWord_cert q (hbnd q hq hq415)
  have hWpInv415 : Wp.1⁻¹ (415 : Fin 416) = 415 := by
    conv_lhs => rw [show (415 : Fin 416) = Wp.1 415 from hWp415.symm]
    exact perm_inv_apply_self _ _
  have hWpInvp : Wp.1⁻¹ p = 100 := by
    rw [show p = Wp.1 100 from hWp100.symm, perm_inv_apply_self]
  refine ⟨Wq * Wp⁻¹, ?_, ?_⟩
  · change (Wq.1 * Wp.1⁻¹) 415 = 415
    rw [Equiv.Perm.mul_apply, hWpInv415]
    exact hWq415
  · change (Wq.1 * Wp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply, hWpInvp]
    exact hWq100

theorem orderOf_conj_eq (s x : G24T) :
    orderOf (s * x * s⁻¹) = orderOf x := by
  have h : s * x * s⁻¹ = (MulAut.conj s) x := rfl
  rw [h]
  exact orderOf_injective (MulAut.conj s).toMonoidHom
    (MulAut.conj s).injective x

set_option maxRecDepth 400000 in
set_option maxHeartbeats 51200000 in
-- The 417-point divisor scan and the 416-point suborbit counts need
-- generous elaboration limits.
/--
A regular normal subgroup of order `416` is impossible: the order-13
count would be `100`, `315`, or `415`, but the unique Sylow
13-subgroup (of order `13`) can hold at most `12` order-13 elements.
-/
theorem regular_case_absurd (N : Subgroup G24T) (hN : N.Normal)
    (hb : N.subgroupOf GStabSub = ⊥) (hcard : Nat.card N = 416) :
    False := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hF : Fintype.card N = 416 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨z0, hz0⟩ :=
    exists_prime_orderOf_dvd_card (G := N) 13 (by rw [hF]; norm_num)
  set K := Finset.univ.filter (fun n : N => orderOf n = 13) with hK
  have hz0K : z0 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz0⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : Sylow 13 N, ∀ Q : Sylow 13 N, Q = P0 := by
    have hmod := card_sylow_modEq_one 13 N
    have hmod' : Nat.card (Sylow 13 N) % 13 = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have hdvd : Nat.card (Sylow 13 N) ∣ 416 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 13 N))
      refine (P.card_dvd_index).trans ?_
      exact Dvd.intro_left _ (by rw [P.1.card_mul_index, hcard])
    have hle : Nat.card (Sylow 13 N) ≤ 416 :=
      Nat.le_of_dvd (by norm_num) hdvd
    have hforce : ∀ k < 417, k ∣ 416 → k % 13 = 1 → k = 1 := by decide
    have hn13 : Nat.card (Sylow 13 N) = 1 :=
      hforce _ (Nat.lt_succ_of_le hle) hdvd hmod'
    rw [Nat.card_eq_one_iff_exists] at hn13
    exact hn13
  have hmemP0 : ∀ n : N, orderOf n = 13 → n ∈ P0.1 := by
    intro n hn
    have hz : IsPGroup 13 (Subgroup.zpowers n) := by
      apply IsPGroup.of_card
      rw [Nat.card_zpowers, hn, pow_one]
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    have hQP := hP0 Q
    subst hQP
    exact hQ (Subgroup.mem_zpowers n)
  have hcardP0 : Nat.card P0.1 ≤ 13 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P0.2
    have hdvdP : Nat.card P0.1 ∣ 416 := by
      simpa [Nat.card_eq_fintype_card, hF] using Subgroup.card_subgroup_dvd_card P0.1
    rw [hn] at hdvdP
    have hn1 : n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact absurd ((pow_dvd_pow 13 hgt).trans hdvdP) (by decide)
    calc Nat.card P0.1 = 13 ^ n := hn
      _ ≤ 13 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
      _ = 13 := by norm_num
  have hKcard : K.card ≤ 13 := by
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
      _ ≤ 13 := hcardP0
  -- the vertex map n ↦ n · 415 is injective on N
  have hphi_inj : ∀ n m : N, n.1.1 415 = m.1.1 415 → n = m := by
    intro n m h
    have hmem : (m.1⁻¹ * n.1) ∈ N := N.mul_mem (N.inv_mem m.2) n.2
    have hfix : (m.1⁻¹ * n.1).1 415 = 415 := by
      change (m.1.1⁻¹ * n.1.1) 415 = 415
      rw [Equiv.Perm.mul_apply, h, perm_inv_apply_self]
    have := eq_one_of_fixes_inf N hb hmem hfix
    have hmn : m.1⁻¹ * n.1 = 1 := this
    have : n.1 = m.1 := by
      rw [← one_mul n.1, ← mul_inv_cancel m.1, mul_assoc, hmn, mul_one]
    exact Subtype.ext this
  have hK_moves : ∀ n : N, n ∈ K → n.1.1 415 ≠ 415 := by
    intro n hn h
    have h1 : n.1 = 1 := eq_one_of_fixes_inf N hb n.2 h
    have : orderOf n = 13 := (Finset.mem_filter.mp hn).2
    have hn1 : n = 1 := Subtype.ext h1
    rw [hn1, orderOf_one] at this
    norm_num at this
  have hconj : ∀ (s : G24T), s.1 415 = 415 → ∀ n : N, n ∈ K →
      ∃ m : N, m ∈ K ∧ m.1.1 415 = s.1 (n.1.1 415) := by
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
    · change (s.1 * n.1.1 * s.1⁻¹) 415 = s.1 (n.1.1 415)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      congr 2
      conv_lhs => rw [show (415 : Fin 416) = s.1 415 from hs.symm]
      exact perm_inv_apply_self _ _
  set Kimg := K.image (fun n : N => n.1.1 415) with hKimg
  have hcard_eq : Kimg.card = K.card := by
    rw [hKimg]
    apply Finset.card_image_of_injOn
    intro n _ m _ h
    exact hphi_inj n m h
  have hclose_nbr : ∀ x ∈ Kimg, x ∈ nbrs 415 →
      ∀ y ∈ nbrs 415, y ∈ Kimg := by
    intro x hx hxn y hy
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs415, hsx⟩ := stab_nbr_witness x y hxn hy
    obtain ⟨m, hmK, hm⟩ := hconj s hs415 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hclose_far : ∀ x ∈ Kimg, x ∉ nbrs 415 → x ≠ 415 →
      ∀ y, y ∉ nbrs 415 → y ≠ 415 → y ∈ Kimg := by
    intro x hx hxn hx415 y hy hy415
    obtain ⟨n, hnK, hnx⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs415, hsx⟩ := stab_far_witness x y hxn hx415 hy hy415
    obtain ⟨m, hmK, hm⟩ := hconj s hs415 n hnK
    rw [hKimg]
    apply Finset.mem_image.mpr
    exact ⟨m, hmK, by rw [hm, hnx, hsx]⟩
  have hKimg415 : (415 : Fin 416) ∉ Kimg := by
    intro h
    obtain ⟨n, hnK, hn⟩ := Finset.mem_image.mp h
    exact hK_moves n hnK hn
  have hz0img : z0.1.1 415 ∈ Kimg := by
    rw [hKimg]
    exact Finset.mem_image_of_mem _ hz0K
  by_cases hA : ∃ x ∈ Kimg, x ∈ nbrs 415
  · by_cases hB : ∃ x ∈ Kimg, x ∉ nbrs 415 ∧ x ≠ 415
    · have : Kimg = Finset.univ.erase 415 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          exact Finset.mem_erase.mpr
            ⟨fun h => hKimg415 (h ▸ hy), Finset.mem_univ _⟩
        · intro hy
          have hy415 : y ≠ 415 := (Finset.mem_erase.mp hy).1
          by_cases hyn : y ∈ nbrs 415
          · obtain ⟨x, hx, hxn⟩ := hA
            exact hclose_nbr x hx hxn y hyn
          · obtain ⟨x, hx, hxn, hx415⟩ := hB
            exact hclose_far x hx hxn hx415 y hyn hy415
      rw [this] at hcard_eq
      have : K.card = 415 := by
        rw [← hcard_eq]
        decide
      omega
    · push Not at hB
      have : Kimg = nbrs 415 := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          by_contra hyn
          have hy415 : y ≠ 415 := fun h => hKimg415 (h ▸ hy)
          exact hy415 (hB y hy hyn)
        · intro hy
          obtain ⟨x, hx, hxn⟩ := hA
          exact hclose_nbr x hx hxn y hy
      rw [this] at hcard_eq
      have : K.card = 100 := by
        rw [← hcard_eq]
        decide
      omega
  · push Not at hA
    have hz0n : z0.1.1 415 ∉ nbrs 415 := hA _ hz0img
    have hz0415 : z0.1.1 415 ≠ 415 := hK_moves z0 hz0K
    have : Kimg = (Finset.univ.erase 415) \ nbrs 415 := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        have hy415 : y ≠ 415 := fun h => hKimg415 (h ▸ hy)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy415, Finset.mem_univ _⟩, hA y hy⟩
      · intro hy
        obtain ⟨hy', hyn⟩ := Finset.mem_sdiff.mp hy
        have hy415 : y ≠ 415 := (Finset.mem_erase.mp hy').1
        exact hclose_far _ hz0img hz0n hz0415 y hyn hy415
    rw [this] at hcard_eq
    have : K.card = 315 := by
      rw [← hcard_eq]
      decide
    omega

/-! ## Main theorem -/

theorem normal_eq_bot_or_eq_top (N : Subgroup G24T) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  classical
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N hbot
  have horbit := normal_orbit_inf_eq_univ N hN hnN hp
  have hcardN := card_normal_eq_416_mul_stab N horbit
  rw [card_stabInN_eq] at hcardN
  haveI : IsSimpleGroup GStabSub := G24Descent.isSimpleGroup_GStab
  have hnormal : (N.subgroupOf GStabSub).Normal := hN.subgroupOf GStabSub
  rcases hnormal.eq_bot_or_eq_top with hb | ht
  · exfalso
    have hcard416 : Nat.card N = 416 := by
      rw [hcardN, hb, Subgroup.card_bot]
    exact regular_case_absurd N hN hb hcard416
  · have hcardS : Nat.card (N.subgroupOf GStabSub) = 604800 := by
      rw [ht, Subgroup.card_top]
      exact G24Descent.card_GStab
    have hcard : Nat.card N = Nat.card G24T := by
      rw [hcardN, hcardS, G24Cardinality.card_G24]
    exact Subgroup.eq_top_of_card_eq N hcard

set_option maxHeartbeats 12800000 in
-- The first generator moves a point.
set_option maxRecDepth 400000 in
theorem g24a_moves : ∃ x : Fin 416, G24Perm.g24a x ≠ x := by
  decide +kernel

theorem nontrivial_G24 : Nontrivial G24T := by
  obtain ⟨x, hx⟩ := g24a_moves
  refine ⟨⟨⟨G24Perm.g24a, G24Group.g24a_mem⟩, 1, ?_⟩⟩
  intro h
  apply hx
  have := congrArg (fun g : G24T => g.1 x) h
  simpa using this

/-- The exceptional group `G2(4)` (as generated) is simple. -/
theorem simple_G24 : IsSimpleGroup G24T :=
  { toNontrivial := nontrivial_G24
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }

end G24Simplicity
end Sporadic

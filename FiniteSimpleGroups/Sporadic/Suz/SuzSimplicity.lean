/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.SuzCardinality
import Mathlib.GroupTheory.Sylow

/-!
# Simplicity of `Suz`

The McLaughlin playbook on the 1782-point graph: a nontrivial normal
subgroup moves a point, edge and non-edge witnesses (from the level-0
and stabilizer word systems) make it transitive, and the
orbit-stabilizer theorem splits `|N| = 1782 * |N ∩ Stab|`.  The
stabilizer is the simple `G2(4)` (through the faithful restriction),
so the intersection is trivial or everything.  The regular case of
order `1782 = 2 * 3^4 * 11` dies on a Sylow-11 count against the
suborbit sizes `{416, 1365, 1781}`, and the full case wins by
cardinality.
-/

namespace Sporadic
namespace SuzSimplicity

open Equiv SuzGraph SuzGroup SuzWords SuzDescent

set_option maxRecDepth 400000

theorem perm_apply_inv_self (f : Equiv.Perm (Fin 1782))
    (x : Fin 1782) : f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : Equiv.Perm (Fin 1782))
    (x : Fin 1782) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Neighbour finsets -/

/-- The neighbour set of a vertex. -/
def suzNbrs (v : Fin 1782) : Finset (Fin 1782) :=
  Finset.univ.filter (fun w => suzAdjB v w = true)

theorem mem_suzNbrs {w v : Fin 1782} :
    w ∈ suzNbrs v ↔ suzAdjB v w = true := by
  simp [suzNbrs]

theorem suzNbrs_symm (u v : Fin 1782) (h : u ∈ suzNbrs v) :
    v ∈ suzNbrs u := by
  rw [mem_suzNbrs] at h ⊢
  rw [suzAdjB_symm]
  exact h

/-! ## Word packaging and base facts -/

/-- Package a word as a subgroup element. -/
def wordEl (w : Word) : SuzT :=
  ⟨Word.eval w, SuzCardinality.eval_mem w⟩

theorem not_adj_of_not_mem {x y : Fin 1782}
    (h : y ∉ suzNbrs x) : suzAdjB x y = false := by
  rw [mem_suzNbrs] at h
  cases hb : suzAdjB x y
  · rfl
  · exact absurd hb h

theorem seg416_of_adj_zero {z : Fin 1782}
    (hz : suzAdjB 0 z = true) : 1 ≤ z.val ∧ z.val < 417 := by
  have h := SuzResidual.adj_zero_iff z
  rw [hz] at h
  simpa using h.symm

theorem fam_of_not_adj_zero {z : Fin 1782}
    (hz : suzAdjB 0 z = false) (hz0 : z ≠ 0) : 417 ≤ z.val := by
  have h := SuzResidual.adj_zero_iff z
  rw [hz] at h
  have h' := h.symm
  rw [decide_eq_false_iff_not] at h'
  have hval : z.val ≠ 0 := fun hc => hz0 (Fin.ext hc)
  omega

theorem level0_at (x : Fin 1782) :
    (wordEl (SuzChain.levelZeroWord x)).1 0 = x := by
  have h := SuzChain.levelZeroWord_cert x
  have hx : (⟨x.val + 0, by omega⟩ : Fin 1782) = x :=
    Fin.ext (show x.val + 0 = x.val by omega)
  rw [hx] at h
  exact h

/-! ## Stabilizer words reaching both suborbits -/

/-- Stabilizer words moving any 416-part vertex to any other. -/
theorem stab_seg_witness (p q : Fin 1782)
    (hp : 1 ≤ p.val ∧ p.val < 417) (hq : 1 ≤ q.val ∧ q.val < 417) :
    ∃ s : SuzT, s.1 0 = 0 ∧ s.1 p = q := by
  set Sp := wordEl (SuzChain.stab416Word ⟨p.val - 1, by omega⟩)
  set Sq := wordEl (SuzChain.stab416Word ⟨q.val - 1, by omega⟩)
  obtain ⟨hSp0, hSp1⟩ :=
    SuzChain.stab416Word_cert ⟨p.val - 1, by omega⟩
  obtain ⟨hSq0, hSq1⟩ :=
    SuzChain.stab416Word_cert ⟨q.val - 1, by omega⟩
  have hSp1' : Sp.1 (1 : Fin 1782) = p := by
    have h : Sp.1 (1 : Fin 1782) =
        ⟨(p.val - 1) + 1, by omega⟩ := hSp1
    rw [h]
    exact Fin.ext (show (p.val - 1) + 1 = p.val by omega)
  have hSq1' : Sq.1 (1 : Fin 1782) = q := by
    have h : Sq.1 (1 : Fin 1782) =
        ⟨(q.val - 1) + 1, by omega⟩ := hSq1
    rw [h]
    exact Fin.ext (show (q.val - 1) + 1 = q.val by omega)
  refine ⟨Sq * Sp⁻¹, ?_, ?_⟩
  · show (Sq.1 * Sp.1⁻¹) 0 = 0
    rw [Equiv.Perm.mul_apply]
    rw [show Sp.1⁻¹ (0 : Fin 1782) = 0 by
      conv_lhs => rw [← hSp0]
      exact perm_inv_apply_self _ _]
    exact hSq0
  · show (Sq.1 * Sp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply]
    rw [show Sp.1⁻¹ p = 1 by
      conv_lhs => rw [← hSp1']
      exact perm_inv_apply_self _ _]
    exact hSq1'

/-- Stabilizer words moving any family vertex to any other. -/
theorem stab_fam_witness (p q : Fin 1782)
    (hp : 417 ≤ p.val) (hq : 417 ≤ q.val) :
    ∃ s : SuzT, s.1 0 = 0 ∧ s.1 p = q := by
  have hpl := p.isLt
  have hql := q.isLt
  set Sp := wordEl (SuzChain.stabFamWord ⟨p.val - 417, by omega⟩)
  set Sq := wordEl (SuzChain.stabFamWord ⟨q.val - 417, by omega⟩)
  obtain ⟨hSp0, hSp1⟩ :=
    SuzChain.stabFamWord_cert ⟨p.val - 417, by omega⟩
  obtain ⟨hSq0, hSq1⟩ :=
    SuzChain.stabFamWord_cert ⟨q.val - 417, by omega⟩
  have hSp1' : Sp.1 (417 : Fin 1782) = p := by
    have h : Sp.1 (417 : Fin 1782) =
        ⟨(p.val - 417) + 417, by omega⟩ := hSp1
    rw [h]
    exact Fin.ext (show (p.val - 417) + 417 = p.val by omega)
  have hSq1' : Sq.1 (417 : Fin 1782) = q := by
    have h : Sq.1 (417 : Fin 1782) =
        ⟨(q.val - 417) + 417, by omega⟩ := hSq1
    rw [h]
    exact Fin.ext (show (q.val - 417) + 417 = q.val by omega)
  refine ⟨Sq * Sp⁻¹, ?_, ?_⟩
  · show (Sq.1 * Sp.1⁻¹) 0 = 0
    rw [Equiv.Perm.mul_apply]
    rw [show Sp.1⁻¹ (0 : Fin 1782) = 0 by
      conv_lhs => rw [← hSp0]
      exact perm_inv_apply_self _ _]
    exact hSq0
  · show (Sq.1 * Sp.1⁻¹) p = q
    rw [Equiv.Perm.mul_apply]
    rw [show Sp.1⁻¹ p = 417 by
      conv_lhs => rw [← hSp1']
      exact perm_inv_apply_self _ _]
    exact hSq1'

/-! ## Moving the base pairs anywhere -/

/-- Move the base edge `(0, 1)` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin 1782)
    (hxy : y ∈ suzNbrs x) :
    ∃ g : SuzT, g.1 0 = x ∧ g.1 1 = y := by
  set W := wordEl (SuzChain.levelZeroWord x) with hW
  have hW0 : W.1 (0 : Fin 1782) = x := level0_at x
  have hWpres : PreservesSuz W.1 := suz_preserves W.1 W.2
  have hz : suzAdjB 0 (W.1⁻¹ y) = true := by
    have h := hWpres 0 (W.1⁻¹ y)
    rw [hW0, perm_apply_inv_self] at h
    rw [← h]
    rw [mem_suzNbrs] at hxy
    exact hxy
  have hseg := seg416_of_adj_zero hz
  obtain ⟨s, hs0, hs1⟩ := stab_seg_witness 1 (W.1⁻¹ y)
    ⟨by norm_num, by norm_num⟩ hseg
  refine ⟨W * s, ?_, ?_⟩
  · show (W.1 * s.1) 0 = x
    rw [Equiv.Perm.mul_apply, hs0]
    exact hW0
  · show (W.1 * s.1) 1 = y
    rw [Equiv.Perm.mul_apply, hs1]
    exact perm_apply_inv_self _ _

/-- Move the base non-edge `(0, 417)` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin 1782)
    (hxy : y ∉ suzNbrs x) (hyx : y ≠ x) :
    ∃ g : SuzT, g.1 0 = x ∧ g.1 417 = y := by
  set W := wordEl (SuzChain.levelZeroWord x) with hW
  have hW0 : W.1 (0 : Fin 1782) = x := level0_at x
  have hWpres : PreservesSuz W.1 := suz_preserves W.1 W.2
  have hz : suzAdjB 0 (W.1⁻¹ y) = false := by
    have h := hWpres 0 (W.1⁻¹ y)
    rw [hW0, perm_apply_inv_self] at h
    rw [← h]
    exact not_adj_of_not_mem hxy
  have hz0 : W.1⁻¹ y ≠ 0 := by
    intro hcon
    apply hyx
    have := congrArg W.1 hcon
    rw [perm_apply_inv_self, hW0] at this
    exact this
  have hfam := fam_of_not_adj_zero hz hz0
  obtain ⟨s, hs0, hs1⟩ := stab_fam_witness 417 (W.1⁻¹ y)
    (by norm_num) hfam
  refine ⟨W * s, ?_, ?_⟩
  · show (W.1 * s.1) 0 = x
    rw [Equiv.Perm.mul_apply, hs0]
    exact hW0
  · show (W.1 * s.1) 417 = y
    rw [Equiv.Perm.mul_apply, hs1]
    exact perm_apply_inv_self _ _

/-- Move any ordered edge to any ordered edge. -/
theorem edge_witness (p q u v : Fin 1782) (hpq : q ∈ suzNbrs p)
    (huv : v ∈ suzNbrs u) :
    ∃ g : SuzT, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨gp, hgp0, hgp1⟩ := edge_witness_from_base p q hpq
  obtain ⟨gu, hgu0, hgu1⟩ := edge_witness_from_base u v huv
  refine ⟨gu * gp⁻¹, ?_, ?_⟩
  · show (gu.1 * gp.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ p = 0 by
      conv_lhs => rw [← hgp0]
      exact perm_inv_apply_self _ _]
    exact hgu0
  · show (gu.1 * gp.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ q = 1 by
      conv_lhs => rw [← hgp1]
      exact perm_inv_apply_self _ _]
    exact hgu1

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin 1782) (hpq : q ∉ suzNbrs p)
    (hqp : q ≠ p) (huv : v ∉ suzNbrs u) (hvu : v ≠ u) :
    ∃ g : SuzT, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨gp, hgp0, hgp1⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨gu, hgu0, hgu1⟩ := nonedge_witness_from_base u v huv hvu
  refine ⟨gu * gp⁻¹, ?_, ?_⟩
  · show (gu.1 * gp.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ p = 0 by
      conv_lhs => rw [← hgp0]
      exact perm_inv_apply_self _ _]
    exact hgu0
  · show (gu.1 * gp.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply]
    rw [show gp.1⁻¹ q = 417 by
      conv_lhs => rw [← hgp1]
      exact perm_inv_apply_self _ _]
    exact hgu1

/-! ## Diameter-two witnesses at the base point -/

/-- Boolean form of the diameter-two check. -/
private def commonNbrOkB : Bool :=
  (List.finRange 1782).all fun x =>
    if suzAdjB 0 x = false ∧ x ≠ 0 then
      (List.finRange 1782).any fun w => suzAdjB 0 w && suzAdjB x w
    else true

/-- Boolean form of the co-diameter check. -/
private def commonNonNbrOkB : Bool :=
  (List.finRange 1782).all fun x =>
    if suzAdjB 0 x = true then
      (List.finRange 1782).any fun w =>
        !(suzAdjB 0 w) && !(w == 0) && !(suzAdjB x w) && !(w == x)
    else true

set_option maxHeartbeats 819200000 in
-- Generated boolean certificate.
set_option maxRecDepth 400000 in
private theorem commonNbrOk : commonNbrOkB = true := by
  decide +kernel

set_option maxHeartbeats 819200000 in
-- Generated boolean certificate.
set_option maxRecDepth 400000 in
private theorem commonNonNbrOk : commonNonNbrOkB = true := by
  decide +kernel

private theorem common_nbr_zero :
    ∀ x : Fin 1782, suzAdjB 0 x = false → x ≠ 0 →
      ∃ w : Fin 1782, suzAdjB 0 w = true ∧ suzAdjB x w = true := by
  intro x hx hx0
  have hall := List.all_eq_true.mp commonNbrOk x (List.mem_finRange x)
  have hall' : (if suzAdjB 0 x = false ∧ x ≠ 0 then
      (List.finRange 1782).any fun w => suzAdjB 0 w && suzAdjB x w
    else true) = true := hall
  rw [if_pos ⟨hx, hx0⟩] at hall'
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hall'
  rw [Bool.and_eq_true] at hw
  exact ⟨w, hw.1, hw.2⟩

private theorem common_non_nbr_zero :
    ∀ x : Fin 1782, suzAdjB 0 x = true →
      ∃ w : Fin 1782, suzAdjB 0 w = false ∧ w ≠ 0 ∧
        suzAdjB x w = false ∧ w ≠ x := by
  intro x hx
  have hall := List.all_eq_true.mp commonNonNbrOk x
    (List.mem_finRange x)
  have hall' : (if suzAdjB 0 x = true then
      (List.finRange 1782).any fun w =>
        !(suzAdjB 0 w) && !(w == 0) && !(suzAdjB x w) && !(w == x)
    else true) = true := hall
  rw [if_pos hx] at hall'
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hall'
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · cases hb : suzAdjB 0 w
    · rfl
    · rw [hb] at h1
      exact absurd h1 (by decide)
  · intro hcon
    rw [hcon, beq_self_eq_true] at h2
    exact absurd h2 (by decide)
  · cases hb : suzAdjB x w
    · rfl
    · rw [hb] at h3
      exact absurd h3 (by decide)
  · intro hcon
    rw [hcon, beq_self_eq_true] at h4
    exact absurd h4 (by decide)

/-! ## Normal subgroups reach everything -/

theorem exists_moved_of_ne_bot (N : Subgroup SuzT) (hbot : N ≠ ⊥) :
    ∃ n ∈ N, ∃ p : Fin 1782, n.1 p ≠ p := by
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

theorem normal_edge_witness (N : Subgroup SuzT) (hN : N.Normal)
    {n : SuzT} (hnN : n ∈ N) {p : Fin 1782} (hadj : n.1 p ∈ suzNbrs p)
    (u v : Fin 1782) (huv : v ∈ suzNbrs u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := edge_witness p (n.1 p) u v hadj huv
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [show g.1⁻¹ u = p by
    conv_lhs => rw [← hgp]
    exact perm_inv_apply_self _ _]
  exact hgq

theorem normal_nonedge_witness (N : Subgroup SuzT) (hN : N.Normal)
    {n : SuzT} (hnN : n ∈ N) {p : Fin 1782}
    (hnadj : n.1 p ∉ suzNbrs p) (hne : n.1 p ≠ p)
    (u v : Fin 1782) (huv : v ∉ suzNbrs u) (hvu : v ≠ u) :
    ∃ m ∈ N, m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := nonedge_witness p (n.1 p) u v hnadj hne
    huv hvu
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [show g.1⁻¹ u = p by
    conv_lhs => rw [← hgp]
    exact perm_inv_apply_self _ _]
  exact hgq

/-- A nontrivial normal subgroup reaches every vertex from 0. -/
theorem normal_zero_witness (N : Subgroup SuzT) (hN : N.Normal)
    {n : SuzT} (hnN : n ∈ N) {p : Fin 1782} (hp : n.1 p ≠ p)
    (x : Fin 1782) :
    ∃ m ∈ N, m.1 0 = x := by
  by_cases hx0 : x = 0
  · exact ⟨1, N.one_mem, by simp [hx0]⟩
  by_cases hadj : n.1 p ∈ suzNbrs p
  · by_cases hxadj : x ∈ suzNbrs 0
    · exact normal_edge_witness N hN hnN hadj 0 x hxadj
    · obtain ⟨w, hw0, hwx⟩ := common_nbr_zero x
        (not_adj_of_not_mem hxadj) hx0
      have hw0' : w ∈ suzNbrs 0 := mem_suzNbrs.mpr hw0
      have hwx' : w ∈ suzNbrs x := mem_suzNbrs.mpr hwx
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_edge_witness N hN hnN hadj 0 w hw0'
      obtain ⟨m2, hm2N, hm2⟩ := normal_edge_witness N hN hnN hadj w x
        (suzNbrs_symm _ _ hwx')
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 0 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
  · by_cases hxadj : x ∈ suzNbrs 0
    · obtain ⟨w, hw0, hw0', hwx, hwxne⟩ := common_non_nbr_zero x
        (mem_suzNbrs.mp hxadj)
      have hwmem : w ∉ suzNbrs 0 := by
        rw [mem_suzNbrs, hw0]
        simp
      have hxw : w ∉ suzNbrs x := by
        rw [mem_suzNbrs, hwx]
        simp
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_nonedge_witness N hN hnN hadj hp 0 w hwmem hw0'
      have hwx2 : x ∉ suzNbrs w := fun h =>
        hxw (suzNbrs_symm _ _ h)
      obtain ⟨m2, hm2N, hm2⟩ :=
        normal_nonedge_witness N hN hnN hadj hp w x hwx2
          (Ne.symm hwxne)
      refine ⟨m2 * m1, N.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 0 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
    · exact normal_nonedge_witness N hN hnN hadj hp 0 x hxadj hx0

theorem normal_orbit_zero_eq_univ (N : Subgroup SuzT) (hN : N.Normal)
    {n : SuzT} (hnN : n ∈ N) {p : Fin 1782} (hp : n.1 p ≠ p) :
    MulAction.orbit N (0 : Fin 1782) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨m, hmN, hmx⟩ := normal_zero_witness N hN hnN hp x
    exact ⟨⟨m, hmN⟩,
      by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hmx⟩

/-! ## Orbit-stabilizer for the normal subgroup -/

/-- The stabilizer subgroup of 0 (as a subgroup of `SuzT`). -/
abbrev SStabSub : Subgroup SuzT :=
  MulAction.stabilizer SuzT (0 : Fin 1782)

theorem card_normal_eq_1782_mul_stab (N : Subgroup SuzT)
    (horbit : MulAction.orbit N (0 : Fin 1782) = Set.univ) :
    Nat.card N =
      1782 * Nat.card (MulAction.stabilizer N (0 : Fin 1782)) := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group N
      (0 : Fin 1782)]
  rw [Set.fintypeCard_eq_ncard, horbit, Set.ncard_univ]
  rw [← Nat.card_eq_fintype_card
    (α := MulAction.stabilizer N (0 : Fin 1782))]
  simp

/-- The stabilizer of 0 inside `N` matches `N` viewed inside the
stabilizer subgroup. -/
def stabInNEquiv (N : Subgroup SuzT) :
    MulAction.stabilizer N (0 : Fin 1782) ≃*
      (N.subgroupOf SStabSub) where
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

theorem card_stabInN_eq (N : Subgroup SuzT) :
    Nat.card (MulAction.stabilizer N (0 : Fin 1782)) =
      Nat.card (N.subgroupOf SStabSub) :=
  Nat.card_congr (stabInNEquiv N).toEquiv

/-! ## The stabilizer is simple -/

theorem SImage_eq_G24 : G24Group.G24Subgroup = SImage := by
  classical
  apply Subgroup.eq_of_le_of_card_ge G24_le_S
  rw [card_S, G24Cardinality.card_G24]

/-- The stabilizer of 0 is isomorphic to the verified `G2(4)`. -/
noncomputable def sstabEquivG24 : SStab ≃* G24Group.G24Subgroup :=
  (MonoidHom.ofInjective sRestrHom_injective).trans
    (MulEquiv.subgroupCongr SImage_eq_G24.symm)

theorem isSimpleGroup_SStab : IsSimpleGroup SStab := by
  haveI := Sporadic.simple_G24
  exact sstabEquivG24.isSimpleGroup

end SuzSimplicity
end Sporadic

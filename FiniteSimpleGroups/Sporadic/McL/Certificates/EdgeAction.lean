/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.Algebra.BigOperators.Fin
import FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeCounts
import FiniteSimpleGroups.Sporadic.McL.Certificates.SignPowFour

/-!
# The edge action and its sign

`McL` acts on the 15400 edges of the McLaughlin graph.  The sign of
this action is a homomorphism `McL →* ℤˣ` which is trivial on the five
generators (they have order 3, and an odd-order element has even sign
in every action), hence trivial on all of `McL`.  The two outer
completions `outerComp0`, `outerComp1` of the base have order 4 and act
on the edges with 105 two-cycles and 3780 four-cycles — an odd
permutation, computed from the kernel-checked moved-edge counts through
the cycle-type formula of `SignPowFour`.  This separates the outer
completions from the group and closes the final-stabilizer bound.
-/

namespace Sporadic
namespace McLCertificates
namespace EdgeParity

open Graph

-- The subtype/row bijections unify through 112-entry row lists, which
-- needs more elaborator recursion depth than the default.
set_option maxRecDepth 400000

/-- An edge of the McLaughlin graph: an ordered pair `(u, v)` with
`u < v` adjacent. -/
abbrev EdgeT : Type :=
  {e : Fin 275 × Fin 275 // IsEdge e}

instance : Fintype EdgeT :=
  Subtype.fintype _

/-- The sorted pair. -/
def sortPair (u v : Fin 275) : Fin 275 × Fin 275 :=
  if u.val < v.val then (u, v) else (v, u)

/-- The underlying unordered pair of an ordered pair. -/
def pairSet (e : Fin 275 × Fin 275) : Finset (Fin 275) :=
  {e.1, e.2}

theorem pairSet_sortPair (u v : Fin 275) :
    pairSet (sortPair u v) = ({u, v} : Finset (Fin 275)) := by
  unfold sortPair pairSet
  by_cases hlt : u.val < v.val
  · rw [if_pos hlt]
  · rw [if_neg hlt]
    exact Finset.pair_comm v u

theorem sortPair_lt (u v : Fin 275) (h : u ≠ v) :
    (sortPair u v).1.val < (sortPair u v).2.val := by
  unfold sortPair
  by_cases hlt : u.val < v.val
  · rw [if_pos hlt]
    exact hlt
  · rw [if_neg hlt]
    have hne : u.val ≠ v.val := fun hh => h (Fin.ext hh)
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun hh => hne hh.symm)

/-- Two edges with the same unordered pair coincide. -/
theorem edge_ext {e f : EdgeT} (h : pairSet e.1 = pairSet f.1) : e = f := by
  obtain ⟨⟨a, b⟩, hab, hadj⟩ := e
  obtain ⟨⟨c, d⟩, hcd, hcadj⟩ := f
  simp only [pairSet] at h
  apply Subtype.ext
  have h1 : a ∈ ({c, d} : Finset (Fin 275)) := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  have h2 : b ∈ ({c, d} : Finset (Fin 275)) := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hab' : a.val < b.val := hab
  have hcd' : c.val < d.val := hcd
  have hkey : a = c ∧ b = d := by
    rcases h1 with h1e | h1e <;> rcases h2 with h2e | h2e
    · exact absurd (congrArg Fin.val (h1e.trans h2e.symm)) (by omega)
    · exact ⟨h1e, h2e⟩
    · exact absurd (congrArg Fin.val h1e)
        (by
          have hb := congrArg Fin.val h2e
          omega)
    · exact absurd (congrArg Fin.val (h1e.trans h2e.symm)) (by omega)
  show (a, b) = (c, d)
  rw [hkey.1, hkey.2]

/-- The image action on edges (for a member of the group). -/
def edgeSmul (m : McL) (e : EdgeT) : EdgeT :=
  ⟨sortPair (m.1 e.1.1) (m.1 e.1.2), by
    have hne : m.1 e.1.1 ≠ m.1 e.1.2 := by
      intro hcon
      have := m.1.injective hcon
      have hlt : e.1.1.val < e.1.2.val := e.2.1
      rw [this] at hlt
      omega
    have hadj : m.1 e.1.2 ∈ nbrs (m.1 e.1.1) :=
      mem_nbrs_map m.1 (McL_preserves_nbrs m) rfl e.2.2
    refine ⟨sortPair_lt _ _ hne, ?_⟩
    unfold sortPair
    by_cases hlt : (m.1 e.1.1).val < (m.1 e.1.2).val
    · rw [if_pos hlt]
      exact hadj
    · rw [if_neg hlt]
      exact mem_nbrs_symm _ _ hadj⟩

theorem pairSet_edgeSmul (m : McL) (e : EdgeT) :
    pairSet (edgeSmul m e).1 = (pairSet e.1).image m.1 := by
  unfold edgeSmul
  rw [pairSet_sortPair]
  unfold pairSet
  rw [Finset.image_insert, Finset.image_singleton]

instance instMulActionEdge : MulAction McL EdgeT where
  smul := edgeSmul
  one_smul e := by
    apply edge_ext
    show pairSet (edgeSmul 1 e).1 = pairSet e.1
    rw [pairSet_edgeSmul]
    have : ((1 : McL) : Perm275) = 1 := rfl
    rw [this]
    simp
  mul_smul g h e := by
    apply edge_ext
    show pairSet (edgeSmul (g * h) e).1 =
      pairSet (edgeSmul g (edgeSmul h e)).1
    rw [pairSet_edgeSmul, pairSet_edgeSmul, pairSet_edgeSmul,
      Finset.image_image]
    congr 1

theorem smul_def (m : McL) (e : EdgeT) : m • e = edgeSmul m e :=
  rfl

/-- Fixity of the edge action matches the counting predicate. -/
theorem smul_eq_self_iff (m : McL) (e : EdgeT) :
    m • e = e ↔ EdgeFixed m.1 e.1 := by
  constructor
  · intro h
    have hp : pairSet (edgeSmul m e).1 = pairSet e.1 := by
      rw [← smul_def, h]
    rw [pairSet_edgeSmul] at hp
    have h1 : m.1 e.1.1 ∈ pairSet e.1 := by
      rw [← hp]
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    have h2 : m.1 e.1.2 ∈ pairSet e.1 := by
      rw [← hp]
      exact Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    unfold pairSet at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    unfold EdgeFixed
    have hne : e.1.1 ≠ e.1.2 := by
      intro hcon
      have := congrArg Fin.val hcon
      have hlt : e.1.1.val < e.1.2.val := e.2.1
      omega
    rcases h1 with ha | ha
    · rcases h2 with hb | hb
      · exact absurd (m.1.injective (ha.trans hb.symm)) hne
      · exact Or.inl ⟨ha, hb⟩
    · rcases h2 with hb | hb
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (m.1.injective (ha.trans hb.symm)) hne
  · intro h
    apply edge_ext
    show pairSet (edgeSmul m e).1 = pairSet e.1
    rw [pairSet_edgeSmul]
    unfold pairSet
    rw [Finset.image_insert, Finset.image_singleton]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      exact Finset.pair_comm _ _

/-- The permutation representation on the edges. -/
noncomputable def edgeHom : McL →* Equiv.Perm EdgeT :=
  MulAction.toPermHom McL EdgeT

/-- The edge-sign character. -/
noncomputable def signEdge : McL →* ℤˣ := by
  classical
  exact Equiv.Perm.sign.comp edgeHom

/-! ## Triviality on the group -/

theorem signEdge_of_cube {m : McL} (h : m ^ 3 = 1) : signEdge m = 1 := by
  have h3 : (signEdge m) ^ 3 = 1 := by
    rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (signEdge m) with h1 | h1
  · exact h1
  · rw [h1] at h3
    exact absurd h3 (by decide)

theorem mem_cube_eq_one {x : Perm275} (hx : x ∈ McLSubgroup)
    (hcube : x ^ 3 = 1) : (⟨x, hx⟩ : McL) ^ 3 = 1 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact hcube

/-- The edge-sign character is trivial on `McL`. -/
theorem signEdge_eq_one (g : McL) : signEdge g = 1 := by
  obtain ⟨gp, hg⟩ := g
  have key : ∀ x, x ∈ McLSubgroup →
      ∀ hm : x ∈ McLSubgroup, signEdge ⟨x, hm⟩ = 1 := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun y _ => ∀ hm : y ∈ McLSubgroup, signEdge ⟨y, hm⟩ = 1)
      ?_ ?_ ?_ ?_ hx
    · intro y hy hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact signEdge_of_cube (mem_cube_eq_one hm mcla_cube)
      · exact signEdge_of_cube (mem_cube_eq_one hm mclb_cube)
      · exact signEdge_of_cube (mem_cube_eq_one hm mclc_cube)
      · exact signEdge_of_cube (mem_cube_eq_one hm mcld_cube)
      · exact signEdge_of_cube (mem_cube_eq_one hm mcle_cube)
    · intro hm
      have h1 : (⟨1, hm⟩ : McL) = 1 := rfl
      rw [h1, map_one]
    · intro y z hyc hzc ihy ihz hm
      have h1 : (⟨y * z, hm⟩ : McL) = ⟨y, hyc⟩ * ⟨z, hzc⟩ := rfl
      rw [h1, map_mul, ihy hyc, ihz hzc, one_mul]
    · intro y hyc ihy hm
      have h1 : (⟨y⁻¹, hm⟩ : McL) = (⟨y, hyc⟩ : McL)⁻¹ := rfl
      rw [h1, map_inv, ihy hyc, inv_one]
  exact key gp hg hg

/-! ## The support of the edge action, via the counting certificates -/

private theorem movedCount_eq_plain (π : Perm275) :
    movedCount π 0 275 =
      ((List.finRange 275).map (fun u => rowMoved π u)).sum := by
  unfold movedCount
  exact congrArg List.sum
    (List.map_congr_left (fun u _ => if_pos ⟨Nat.zero_le _, u.isLt⟩))

/-- The fiber of the moved-edge set over its base vertex `u` matches the
row-filter count of `rowMoved`. -/
private theorem fiber_card_eq_rowMoved (m : McL) (u : Fin 275) :
    ((Finset.univ.filter (fun e : EdgeT => m • e ≠ e)).filter
      (fun e => e.1.1 = u)).card = rowMoved m.1 u := by
  have hnd : ((nbrsRow u).filter (fun w =>
      u.val < w.val ∧ ¬ EdgeFixed m.1 (u, w))).Nodup :=
    (nbrsRow_nodup u).filter _
  have key : ((Finset.univ.filter (fun e : EdgeT => m • e ≠ e)).filter
        (fun e => e.1.1 = u)).card =
      (⟨(↑((nbrsRow u).filter (fun w =>
          u.val < w.val ∧ ¬ EdgeFixed m.1 (u, w))) : Multiset (Fin 275)),
        Multiset.coe_nodup.mpr hnd⟩ : Finset (Fin 275)).card := by
    refine Finset.card_bij' (fun e _ => e.1.2)
      (fun v hv => ⟨(u, v), ?_⟩) ?_ ?_ ?_ ?_
    · -- the pulled-back pair is an edge
      simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_filter,
        decide_eq_true_eq] at hv
      exact ⟨hv.2.1, mem_nbrs_iff.mpr hv.1⟩
    · -- forward: second endpoint lands in the filtered row
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨hmoved, hfst⟩ := he
      subst hfst
      simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨mem_nbrs_iff.mp e.2.2, e.2.1, ?_⟩
      intro hfix
      exact hmoved ((smul_eq_self_iff m e).mpr hfix)
    · -- backward: the pulled-back edge is moved and based at `u`
      intro v hv
      simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_filter,
        decide_eq_true_eq] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      intro hcon
      exact hv.2.2 ((smul_eq_self_iff m _).mp hcon)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      apply Subtype.ext
      show (u, e.1.2) = e.1
      rw [← he.2]
    · intro v _
      rfl
  unfold rowMoved
  exact key

set_option maxHeartbeats 3200000 in
-- Elaboration-only cost: the fiberwise-count instance arguments unify
-- through the `EdgeT` subtype fintype.
theorem support_card_eq_movedCount (m : McL) :
    (edgeHom m).support.card = movedCount m.1 0 275 := by
  have hsupp : (edgeHom m).support =
      Finset.univ.filter (fun e : EdgeT => m • e ≠ e) := by
    ext e
    simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h
      simpa [edgeHom, MulAction.toPermHom_apply] using h
    · intro h
      simpa [edgeHom, MulAction.toPermHom_apply] using h
  have hfib := @Finset.card_eq_sum_card_fiberwise EdgeT (Fin 275) _
    (fun e => e.1.1) (Finset.univ.filter (fun e : EdgeT => m • e ≠ e))
    Finset.univ (fun e _ => Finset.mem_univ _)
  rw [hsupp, movedCount_eq_plain, ← Fin.sum_univ_def, hfib]
  exact Finset.sum_congr rfl (fun u _ => fiber_card_eq_rowMoved m u)

/-! ## The outer completions act oddly on the edges -/

theorem outer0_pow_four : outerComp0 ^ 4 = 1 := by
  have h2 : outerComp0 ^ 2 = tailPerm1 := by
    rw [pow_two]
    exact outerComp0_sq
  have h4 : outerComp0 ^ 4 = outerComp0 ^ 2 * outerComp0 ^ 2 := by
    rw [← pow_add]
  rw [h4, h2]
  exact tailPerm1_sq

theorem signEdge_of_eq_outer0 (m : McL) (hm : m.1 = outerComp0) :
    signEdge m = -1 := by
  have hm4 : m ^ 4 = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hm]
    exact outer0_pow_four
  have hphi4 : (edgeHom m) ^ 4 = 1 := by
    rw [← map_pow, hm4, map_one]
  have hs : (edgeHom m).support.card = 15330 := by
    rw [support_card_eq_movedCount, hm]
    exact movedOuter_total
  have hs2 : ((edgeHom m) ^ 2).support.card = 15120 := by
    have hsq : (edgeHom m) ^ 2 = edgeHom (m ^ 2) := by
      rw [map_pow]
    have hmsq : (m ^ 2).1 = tailPerm1 := by
      rw [SubmonoidClass.coe_pow, hm, pow_two]
      exact outerComp0_sq
    rw [hsq, support_card_eq_movedCount, hmsq]
    exact movedTail_total
  have hsign := SignPowFour.sign_eq_neg_one (edgeHom m) hphi4
    15330 15120 hs hs2
    (fun a b h1 h2 => by
      have hb : b = 3780 := by omega
      have ha : a = 105 := by omega
      subst hb ha
      exact ⟨1942, by norm_num⟩)
  show Equiv.Perm.sign (edgeHom m) = -1
  exact hsign

/-- No member of `McL` is the first outer completion. -/
theorem mem_ne_outer0 (m : McL) : m.1 ≠ outerComp0 := by
  intro hm
  have h1 := signEdge_eq_one m
  have h2 := signEdge_of_eq_outer0 m hm
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- No member of `McL` is the second outer completion. -/
theorem mem_ne_outer1 (m : McL) : m.1 ≠ outerComp1 := by
  intro hm
  have hminv : (m⁻¹).1 = outerComp0 := by
    have : (m⁻¹).1 = m.1⁻¹ := rfl
    rw [this, hm, outerComp1_eq_inv, inv_inv]
  have h1 := signEdge_eq_one m⁻¹
  have h2 := signEdge_of_eq_outer0 m⁻¹ hminv
  rw [h1] at h2
  exact absurd h2 (by decide)

end EdgeParity
end McLCertificates
end Sporadic

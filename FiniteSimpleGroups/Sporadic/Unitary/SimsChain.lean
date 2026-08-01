/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M
context, high reasoning).
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Group
import Mathlib.Data.List.GetD

/-!
# The Sims verification step for stabilizer chains

The generic engine behind the certified base-and-strong-generator
chains of the unitary tower: if a transversal `T` over an orbit finset
`O` carries every Schreier element `(T (s • z))⁻¹ * s * T z` of a
generating set `S` into a subgroup `K`, then every element `g` of
`closure S` keeps `O` invariant and satisfies
`(T (g • z))⁻¹ * g * T z ∈ K`.  A member fixing the base point `b`
(with `T b = 1`) therefore lies in `K` — Schreier's lemma in exactly
the shape the kernel certificates provide.

The invariant composes along the left action:

  `(T ((x*y) • z))⁻¹ * (x*y) * T z
     = [(T (x • y • z))⁻¹ * x * T (y • z)] * [(T (y • z))⁻¹ * y * T z]`,

and inverse invariance of the orbit is *derived* from forward
invariance by finiteness (the image of an injective self-map of a
finset of equal cardinality is the finset), so only forward
certificates are needed.
-/

namespace Sporadic
namespace SimsChain

variable {G : Type*} [Group G] {α : Type*} [MulAction G α]

/-- Forward invariance of a finset under an injective action element
gives inverse invariance, by cardinality. -/
theorem inv_mapsTo {g : G} {O : Finset α}
    (h : ∀ z ∈ O, g • z ∈ O) :
    ∀ z ∈ O, g⁻¹ • z ∈ O := by
  classical
  have hsub : O.image (fun z => g • z) ⊆ O := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact h z hz
  have hcard : O.card ≤ (O.image (fun z => g • z)).card := by
    rw [Finset.card_image_of_injective O (MulAction.injective g)]
  have himg : O.image (fun z => g • z) = O :=
    Finset.eq_of_subset_of_card_le hsub hcard
  intro z hz
  rw [← himg] at hz
  obtain ⟨w, hw, hgw⟩ := Finset.mem_image.mp hz
  have : g⁻¹ • (g • w) = w := by
    simp [smul_smul]
  rw [← hgw, this]
  exact hw

/-- The Schreier invariant: `g` keeps `O` invariant and the
transversal-corrected conjugates land in `K`. -/
def Carries (O : Finset α) (T : α → G) (K : Subgroup G) (g : G) :
    Prop :=
  ∀ z ∈ O, g • z ∈ O ∧ (T (g • z))⁻¹ * g * T z ∈ K

theorem carries_one (O : Finset α) (T : α → G) (K : Subgroup G) :
    Carries O T K 1 := by
  intro z hz
  refine ⟨by simpa using hz, ?_⟩
  simp [K.one_mem]

theorem carries_mul {O : Finset α} {T : α → G} {K : Subgroup G}
    {x y : G}
    (hx : Carries O T K x) (hy : Carries O T K y) :
    Carries O T K (x * y) := by
  intro z hz
  obtain ⟨hyO, hyK⟩ := hy z hz
  obtain ⟨hxO, hxK⟩ := hx (y • z) hyO
  constructor
  · simpa [mul_smul] using hxO
  · have hmem := K.mul_mem hxK hyK
    have hprod : (T (x • y • z))⁻¹ * x * T (y • z) *
        ((T (y • z))⁻¹ * y * T z) =
        (T (x • y • z))⁻¹ * (x * y) * T z := by
      group
    rw [hprod] at hmem
    simpa [mul_smul] using hmem

theorem carries_inv {O : Finset α} {T : α → G} {K : Subgroup G}
    {x : G} (hx : Carries O T K x) :
    Carries O T K x⁻¹ := by
  intro z hz
  have hxinvO : x⁻¹ • z ∈ O :=
    inv_mapsTo (fun w hw => (hx w hw).1) z hz
  obtain ⟨_, hxK⟩ := hx (x⁻¹ • z) hxinvO
  have hz' : x • x⁻¹ • z = z := by
    simp [smul_smul]
  refine ⟨hxinvO, ?_⟩
  have hmem := K.inv_mem hxK
  rw [hz'] at hmem
  have hshape : ((T z)⁻¹ * x * T (x⁻¹ • z))⁻¹ =
      (T (x⁻¹ • z))⁻¹ * x⁻¹ * T z := by
    group
  rwa [hshape] at hmem

/-- The Sims verification step: forward orbit closure plus Schreier
certificates for the generators propagate to the whole closure. -/
theorem carries_of_closure {S : Set G} {O : Finset α} {T : α → G}
    {K : Subgroup G}
    (hO : ∀ s ∈ S, ∀ z ∈ O, s • z ∈ O)
    (hSch : ∀ s ∈ S, ∀ z ∈ O, (T (s • z))⁻¹ * s * T z ∈ K) :
    ∀ g ∈ Subgroup.closure S, Carries O T K g := by
  intro g hg
  refine Subgroup.closure_induction
    (p := fun x _ => Carries O T K x) ?_ ?_ ?_ ?_ hg
  · intro s hs z hz
    exact ⟨hO s hs z hz, hSch s hs z hz⟩
  · exact carries_one O T K
  · intro x y _ _ hx hy
    exact carries_mul hx hy
  · intro x _ hx
    exact carries_inv hx

/-- A closure member fixing the base point lies in `K`, provided the
transversal is trivial at the base. -/
theorem mem_of_fixes_base {S : Set G} {O : Finset α} {T : α → G}
    {K : Subgroup G} {b : α}
    (hO : ∀ s ∈ S, ∀ z ∈ O, s • z ∈ O)
    (hSch : ∀ s ∈ S, ∀ z ∈ O, (T (s • z))⁻¹ * s * T z ∈ K)
    (hbO : b ∈ O) (hTb : T b = 1)
    {g : G} (hg : g ∈ Subgroup.closure S) (hfix : g • b = b) :
    g ∈ K := by
  obtain ⟨_, hK⟩ := carries_of_closure hO hSch g hg b hbO
  rw [hfix, hTb] at hK
  simpa using hK

/-- Closure members keep the orbit finset invariant (the first
component of the invariant, packaged). -/
theorem smul_mem_orbitSet {S : Set G} {O : Finset α} {T : α → G}
    {K : Subgroup G}
    (hO : ∀ s ∈ S, ∀ z ∈ O, s • z ∈ O)
    (hSch : ∀ s ∈ S, ∀ z ∈ O, (T (s • z))⁻¹ * s * T z ∈ K)
    {g : G} (hg : g ∈ Subgroup.closure S) {z : α} (hz : z ∈ O) :
    g • z ∈ O :=
  (carries_of_closure hO hSch g hg z hz).1

/-! ## Boolean permutation-equality checks and fold membership -/

/-- Boolean pointwise-equality check for permutations of `Fin n`
(constant-memory kernel evaluation). -/
def permEqB (n : ℕ) (f g : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun x => f x == g x

theorem permEqB_sound {n : ℕ} {f g : Equiv.Perm (Fin n)}
    (h : permEqB n f g = true) : f = g := by
  apply Equiv.ext
  intro x
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  exact eq_of_beq hx

/-- A left-fold of subgroup members starting from a member stays in
the subgroup (the fold applies each list element on the left, matching
path-transversal products). -/
theorem foldl_mul_mem {G : Type*} [Group G] (K : Subgroup G) :
    ∀ (l : List G), (∀ g ∈ l, g ∈ K) → ∀ init ∈ K,
      l.foldl (fun p g => g * p) init ∈ K := by
  intro l
  induction l with
  | nil =>
      intro _ init hinit
      simpa using hinit
  | cons a rest ih =>
      intro h init hinit
      have ha : a ∈ K := h a (by simp)
      have hrest : ∀ g ∈ rest, g ∈ K := fun g hg =>
        h g (List.mem_cons_of_mem a hg)
      simpa using ih hrest (a * init) (K.mul_mem ha hinit)

/-- Fold of table-indexed subgroup members: the `getD`-driven variant
used by path transversals. -/
theorem foldl_getD_mem {G : Type*} [Group G] (K : Subgroup G)
    (gens : List G) (hg : ∀ g ∈ gens, g ∈ K) :
    ∀ (idx : List ℕ) (init : G), init ∈ K →
      idx.foldl (fun p i => gens.getD i 1 * p) init ∈ K := by
  intro idx
  induction idx with
  | nil =>
      intro init hinit
      simpa using hinit
  | cons a rest ih =>
      intro init hinit
      have ha : gens.getD a 1 ∈ K := by
        by_cases h : a < gens.length
        · rw [List.getD_eq_getElem gens 1 h]
          exact hg _ (List.getElem_mem h)
        · rw [List.getD_eq_default gens 1 (Nat.le_of_not_lt h)]
          exact K.one_mem
      simpa using ih (gens.getD a 1 * init) (K.mul_mem ha hinit)

/-! ## Range-sharded Boolean row certificates -/

/-- Boolean check of a row predicate over a range of row indices. -/
def rowOkB (n : ℕ) (P : Fin n → Bool) (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun u => if h : u < n then P ⟨u, h⟩ else true

/-- A range-sharded Boolean certificate yields the row property. -/
theorem rowOkB_sound {n : ℕ} {P : Fin n → Bool} :
    ∀ (len lo : ℕ), rowOkB n P lo len = true →
      ∀ u : Fin n, lo ≤ u.val → u.val < lo + len → P u = true := by
  intro len
  induction len with
  | zero =>
      intro lo _ u hlo hhi
      exact absurd hhi (by omega)
  | succ m ih =>
      intro lo hOk u hlo hhi
      rw [rowOkB, List.range'_succ, List.all_cons,
        Bool.and_eq_true] at hOk
      obtain ⟨hhead, htail⟩ := hOk
      by_cases hu : u.val = lo
      · have hlt : lo < n := hu ▸ u.isLt
        rw [dif_pos hlt] at hhead
        have hueq : (⟨lo, hlt⟩ : Fin n) = u := Fin.ext hu.symm
        rwa [hueq] at hhead
      · exact ih (lo + 1) htail u (by omega) (by omega)

/-- Applying a left-fold product of permutations equals folding the
applications: the bridge from transversal words to table folds. -/
theorem foldl_perm_apply {α : Type*} (gens : List (Equiv.Perm α)) :
    ∀ (idx : List ℕ) (p : Equiv.Perm α) (x : α),
      (idx.foldl (fun q i => gens.getD i 1 * q) p) x =
        idx.foldl (fun y i => (gens.getD i 1) y) (p x) := by
  intro idx
  induction idx with
  | nil =>
      intro p x
      rfl
  | cons a rest ih =>
      intro p x
      rw [List.foldl_cons, List.foldl_cons, ih]
      rfl

/-- A path fold and the reversed fold with inverse tables cancel: this is
what makes a path transversal a permutation with no stored table. -/
theorem foldl_table_inv {α : Type*} (f g : ℕ → α → α)
    (h : ∀ i y, g i (f i y) = y) :
    ∀ (idx : List ℕ) (x : α),
      idx.reverse.foldl (fun y i => g i y) (idx.foldl (fun y i => f i y) x)
        = x := by
  intro idx
  induction idx with
  | nil => intro x; simp
  | cons a rest ih =>
      intro x
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [ih (f a x), h a x]

/-- The mirror statement, for the other composition order. -/
theorem foldl_table_inv' {α : Type*} (f g : ℕ → α → α)
    (h : ∀ i y, f i (g i y) = y) :
    ∀ (idx : List ℕ) (x : α),
      idx.foldl (fun y i => f i y) (idx.reverse.foldl (fun y i => g i y) x)
        = x := by
  intro idx
  induction idx with
  | nil => intro x; simp
  | cons a rest ih =>
      intro x
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [h a]
      exact ih x

end SimsChain
end Sporadic

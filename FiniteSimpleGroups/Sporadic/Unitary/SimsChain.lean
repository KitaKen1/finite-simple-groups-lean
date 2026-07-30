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

end SimsChain
end Sporadic

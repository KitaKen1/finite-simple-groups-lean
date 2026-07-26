/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support

/-!
# The sign of a permutation with `σ ^ 4 = 1`

A permutation with `σ ^ 4 = 1` is a product of disjoint 2-cycles and
4-cycles; if there are `a` of the former and `b` of the latter, then

* `σ.support.card = 2 a + 4 b`,
* `(σ ^ 2).support.card = 4 b` (the 2-cycles die, the 4-cycles square
  to fixed-point-free involutions on their supports), and
* `sign σ = (-1) ^ (a + b)`.

The lemma is stated existentially, so a caller with kernel-checked
support counts recovers `a` and `b` by arithmetic and concludes the
sign.  This is the engine of the McL edge-parity certificate: the
outer completions of the McLaughlin graph have order 4, and their
induced edge permutations have odd `a + b`.
-/

namespace Sporadic
namespace SignPowFour

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
theorem disjoint_mul_eq_one {σ τ : Perm α} (hd : Perm.Disjoint σ τ)
    (h : σ * τ = 1) : σ = 1 ∧ τ = 1 := by
  have hτ : τ = σ⁻¹ := eq_inv_of_mul_eq_one_right h
  have hdis : _root_.Disjoint σ.support τ.support :=
    Equiv.Perm.disjoint_iff_disjoint_support.mp hd
  rw [hτ, Equiv.Perm.support_inv] at hdis
  have hsupp : σ.support = ∅ := by
    have hbot := _root_.Disjoint.eq_bot_of_self hdis
    simpa using hbot
  have hσ : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hsupp
  refine ⟨hσ, ?_⟩
  rw [hτ, hσ, inv_one]

/-- The core existential form: a permutation with fourth power one has
`a` 2-cycles and `b` 4-cycles, with the stated support counts and
sign. -/
theorem exists_counts (σ : Perm α) (h : σ ^ 4 = 1) :
    ∃ a b : ℕ,
      σ.support.card = 2 * a + 4 * b ∧
      (σ ^ 2).support.card = 4 * b ∧
      Equiv.Perm.sign σ = (-1) ^ (a + b) := by
  revert h
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
      intro _
      exact ⟨0, 0, by simp, by simp, by simp⟩
  | base_cycles σ hσ =>
      intro h
      -- a single cycle with σ ^ 4 = 1: length 2 or 4
      have horder : orderOf σ = σ.support.card := hσ.orderOf
      have hdvd : orderOf σ ∣ 4 := orderOf_dvd_of_pow_eq_one h
      have hge : 2 ≤ σ.support.card := hσ.two_le_card_support
      have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have hge' : 2 ≤ orderOf σ := by omega
      have hcases : σ.support.card = 2 ∨ σ.support.card = 4 := by
        have h234 : orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
          omega
        rcases h234 with h3 | h3 | h3
        · exact Or.inl (by omega)
        · exfalso
          rw [h3] at hdvd
          norm_num at hdvd
        · exact Or.inr (by omega)
      rcases hcases with h2 | h4
      · -- a transposition: a = 1, b = 0
        refine ⟨1, 0, by omega, ?_, ?_⟩
        · have hord : orderOf σ = 2 := by rw [horder, h2]
          have : σ ^ 2 = 1 := by
            rw [← hord]
            exact pow_orderOf_eq_one σ
          rw [this]
          simp
        · rw [hσ.sign, h2]
          decide
      · -- a 4-cycle: a = 0, b = 1
        have hord : orderOf σ = 4 := by rw [horder, h4]
        have hne : σ ^ 2 ≠ 1 := by
          intro hcon
          have := orderOf_dvd_of_pow_eq_one hcon
          rw [hord] at this
          norm_num at this
        have hsub : (σ ^ 2).support ⊆ σ.support := Perm.support_pow_le σ 2
        have hall : σ.support ⊆ (σ ^ 2).support := by
          intro x hx
          rw [Equiv.Perm.mem_support] at hx ⊢
          intro hcon
          exact hne ((hσ.pow_eq_one_iff' hx).mpr hcon)
        have hsupp2 : (σ ^ 2).support = σ.support :=
          le_antisymm hsub hall
        refine ⟨0, 1, by omega, by rw [hsupp2]; omega, ?_⟩
        rw [hσ.sign, h4]
        decide
  | induction_disjoint σ τ hd hc ihσ ihτ =>
      intro h
      -- (σ * τ) ^ 4 = σ ^ 4 * τ ^ 4 by commutation
      have hcomm : Commute σ τ := hd.commute
      have hpow : (σ * τ) ^ 4 = σ ^ 4 * τ ^ 4 := hcomm.mul_pow 4
      have hd4 : Perm.Disjoint (σ ^ 4) (τ ^ 4) := hd.pow_disjoint_pow 4 4
      have hboth : σ ^ 4 = 1 ∧ τ ^ 4 = 1 := by
        apply disjoint_mul_eq_one hd4
        rw [← hpow, h]
      obtain ⟨a₁, b₁, hs₁, hq₁, hg₁⟩ := ihσ hboth.1
      obtain ⟨a₂, b₂, hs₂, hq₂, hg₂⟩ := ihτ hboth.2
      refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_, ?_⟩
      · rw [hd.card_support_mul, hs₁, hs₂]
        ring
      · have hd2 : Perm.Disjoint (σ ^ 2) (τ ^ 2) := hd.pow_disjoint_pow 2 2
        have hpow2 : (σ * τ) ^ 2 = σ ^ 2 * τ ^ 2 := hcomm.mul_pow 2
        rw [hpow2, hd2.card_support_mul, hq₁, hq₂]
        ring
      · rw [map_mul, hg₁, hg₂, ← pow_add]
        congr 1
        ring

/-- The numeric consequence used by the edge-parity certificate: if the
support counts of `σ` and `σ ^ 2` are `s` and `s₂` with
`2 * s - s₂ ≡ 4 (mod 8)`, the sign is `-1`.  Stated with explicit
witnesses to keep the arithmetic in `omega`. -/
theorem sign_eq_neg_one (σ : Perm α) (h : σ ^ 4 = 1)
    (s s₂ : ℕ) (hs : σ.support.card = s) (hs₂ : (σ ^ 2).support.card = s₂)
    (hodd : ∀ a b : ℕ, s = 2 * a + 4 * b → s₂ = 4 * b → Odd (a + b)) :
    Equiv.Perm.sign σ = -1 := by
  obtain ⟨a, b, ha, hb, hsign⟩ := exists_counts σ h
  rw [hsign]
  have : Odd (a + b) := hodd a b (by omega) (by omega)
  exact Odd.neg_one_pow this

end SignPowFour
end Sporadic

/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Suz.SuzSign

/-!
# The Suzuki residual: the 416-part determines everything

A graph automorphism fixing 0 and every vertex of the 416-part is the
identity: each family vertex is the unique vertex whose neighbourhood
meets the 416-part in its 96-point union, and the low 417 bits of the
family masks are strictly increasing (the family is mask-sorted), so
they are pairwise distinct.
-/

namespace Sporadic
namespace SuzResidual

open SuzGraph

set_option maxRecDepth 400000

/-- The low bits `0..416` of a mask. -/
def lowPart (m : Nat) : Nat :=
  m % (2 ^ 417)

set_option maxHeartbeats 51200000 in
-- The neighbourhood of 0 is exactly the 416-part.
set_option maxRecDepth 400000 in
theorem adj_zero_iff :
    ∀ v : Fin 1782, suzAdjB 0 v = decide (1 ≤ v.val ∧ v.val < 417) := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- The low parts of the family masks are strictly increasing.
set_option maxRecDepth 400000 in
theorem famLow_lt :
    ∀ j : Fin 1364,
      lowPart (suzMask ⟨417 + j.val, by omega⟩) <
        lowPart (suzMask ⟨417 + j.val + 1, by omega⟩) := by
  decide +kernel

/-- Low-part of a family mask, as a function of the family index. -/
private def famLow (j : Fin 1365) : Nat :=
  lowPart (suzMask ⟨417 + j.val, by omega⟩)

private theorem famLow_strictMono : StrictMono famLow := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h := famLow_lt i
  have hc : (Fin.castSucc i) = (⟨i.val, by omega⟩ : Fin 1365) := rfl
  have hs : i.succ = (⟨i.val + 1, by omega⟩ : Fin 1365) := rfl
  rw [famLow, famLow, hc, hs]
  exact h

/-- Two vertices of the family part with the same adjacencies into
`0..416` are equal. -/
theorem fam_ext {v w : Fin 1782} (hv : 417 ≤ v.val) (hw : 417 ≤ w.val)
    (h : ∀ u : Fin 1782, u.val < 417 → suzAdjB v u = suzAdjB w u) :
    v = w := by
  have hlow : lowPart (suzMask v) = lowPart (suzMask w) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [lowPart, lowPart, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow]
    by_cases hi : i < 417
    · have hu := h ⟨i, by omega⟩ hi
      rw [show (suzMask v).testBit i = suzAdjB v ⟨i, by omega⟩ from rfl,
        show (suzMask w).testBit i = suzAdjB w ⟨i, by omega⟩ from rfl,
        hu]
    · simp [hi]
  have hvj : v = ⟨417 + (v.val - 417), by have := v.isLt; omega⟩ :=
    Fin.ext (show v.val = 417 + (v.val - 417) by omega)
  have hwj : w = ⟨417 + (w.val - 417), by have := w.isLt; omega⟩ :=
    Fin.ext (show w.val = 417 + (w.val - 417) by omega)
  have hj : famLow ⟨v.val - 417, by omega⟩ =
      famLow ⟨w.val - 417, by omega⟩ := by
    rw [famLow, famLow]
    have hv' : (⟨417 + (v.val - 417), by have := v.isLt; omega⟩ : Fin 1782) = v :=
      hvj.symm
    have hw' : (⟨417 + (w.val - 417), by have := w.isLt; omega⟩ : Fin 1782) = w :=
      hwj.symm
    rw [hv', hw', hlow]
  have := famLow_strictMono.injective hj
  have hval : v.val - 417 = w.val - 417 := congrArg Fin.val this
  apply Fin.ext
  omega

/-- An automorphism fixing 0 and the whole 416-part is the identity. -/
theorem fixed_low_unique (π : Equiv.Perm (Fin 1782))
    (hpres : PreservesSuz π) (h0 : π 0 = 0)
    (hlow : ∀ v : Fin 1782, 1 ≤ v.val → v.val < 417 → π v = v) :
    π = 1 := by
  have hfix : ∀ v : Fin 1782, v.val < 417 → π v = v := by
    intro v hv
    rcases Nat.eq_zero_or_pos v.val with hz | hp
    · have hv0 : v = 0 := Fin.ext hz
      rw [hv0]
      exact h0
    · exact hlow v hp hv
  apply Equiv.ext
  intro v
  show π v = (1 : Equiv.Perm (Fin 1782)) v
  rcases Nat.lt_or_ge v.val 417 with hv | hv
  · rw [hfix v hv]
    rfl
  · -- family vertex: π v is also in the family part with the same
    -- low adjacencies
    have hπv : 417 ≤ (π v).val := by
      by_contra hcon
      push Not at hcon
      have hfixπ : π (π v) = π v := hfix (π v) hcon
      have := π.injective hfixπ
      omega
    have hsame : ∀ u : Fin 1782, u.val < 417 →
        suzAdjB (π v) u = suzAdjB v u := by
      intro u hu
      have hfu : π u = u := hfix u hu
      calc suzAdjB (π v) u = suzAdjB (π v) (π u) := by rw [hfu]
        _ = suzAdjB v u := by
            rw [suzAdjB_symm (π v) (π u), hpres u v,
              suzAdjB_symm u v]
    have := fam_ext hπv hv hsame
    rw [this]
    rfl

end SuzResidual
end Sporadic

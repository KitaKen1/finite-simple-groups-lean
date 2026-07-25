/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.GeneratedSubgroup

/-!
# Words in the J2 generators

This file defines the small, auditable word language that certificates use.
A certificate may contain words over `a`, `a⁻¹`, `b`, `b⁻¹`, `c`, `c⁻¹`,
`d`, and `d⁻¹`; Lean evaluates those words in `Equiv.Perm (Fin 100)` and
proves that their values belong to the generated subgroup.
-/

namespace Sporadic
namespace J2Certificates

/-- Generator alphabet for the four-generator presentation. -/
inductive Gen where
  | a
  | aInv
  | b
  | bInv
  | c
  | cInv
  | d
  | dInv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-100 permutation. -/
def toPerm : Gen → Perm100
  | a => j2a
  | aInv => j2a⁻¹
  | b => j2b
  | bInv => j2b⁻¹
  | c => j2c
  | cInv => j2c⁻¹
  | d => j2d
  | dInv => j2d⁻¹

/-- Each generator letter evaluates to an element of the generated subgroup. -/
theorem toPerm_mem_J2Subgroup (g : Gen) : g.toPerm ∈ J2Subgroup := by
  cases g <;>
    simp [toPerm, j2a_mem_J2Subgroup, j2b_mem_J2Subgroup,
      j2c_mem_J2Subgroup, j2d_mem_J2Subgroup]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm100
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm100) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `J2Subgroup`. -/
theorem eval_mem_J2Subgroup : ∀ w : Word, eval w ∈ J2Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact J2Subgroup.mul_mem (eval_mem_J2Subgroup rest)
        (Gen.toPerm_mem_J2Subgroup g)

/-- Interpret a word as an element of the generated group `J2`. -/
def toJ2 (w : Word) : J2 :=
  ⟨eval w, eval_mem_J2Subgroup w⟩

@[simp]
theorem toJ2_toPerm (w : Word) : (toJ2 w).1 = eval w :=
  rfl

end Word

end J2Certificates
end Sporadic

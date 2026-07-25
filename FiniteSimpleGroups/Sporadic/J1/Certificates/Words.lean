/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.GeneratedSubgroup

/-!
# Words in the J1 generators

This file defines the small, auditable word language that certificates use.
A certificate may contain words over `a`, `a⁻¹`, `b`, `b⁻¹`, `c`, and
`c⁻¹`; Lean evaluates those words in `Equiv.Perm (Fin 266)` and proves
that their values belong to the generated subgroup.
-/

namespace Sporadic
namespace J1Certificates

/-- Generator alphabet for the three-generator presentation. -/
inductive Gen where
  | a
  | aInv
  | b
  | bInv
  | c
  | cInv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-266 permutation. -/
def toPerm : Gen → Perm266
  | a => j1a
  | aInv => j1a⁻¹
  | b => j1b
  | bInv => j1b⁻¹
  | c => j1c
  | cInv => j1c⁻¹

/-- Each generator letter evaluates to an element of the generated subgroup. -/
theorem toPerm_mem_J1Subgroup (g : Gen) : g.toPerm ∈ J1Subgroup := by
  cases g <;>
    simp [toPerm, j1a_mem_J1Subgroup, j1b_mem_J1Subgroup, j1c_mem_J1Subgroup]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm266
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm266) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `J1Subgroup`. -/
theorem eval_mem_J1Subgroup : ∀ w : Word, eval w ∈ J1Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact J1Subgroup.mul_mem (eval_mem_J1Subgroup rest)
        (Gen.toPerm_mem_J1Subgroup g)

/-- Interpret a word as an element of the generated group `J1`. -/
def toJ1 (w : Word) : J1 :=
  ⟨eval w, eval_mem_J1Subgroup w⟩

@[simp]
theorem toJ1_toPerm (w : Word) : (toJ1 w).1 = eval w :=
  rfl

end Word

end J1Certificates
end Sporadic

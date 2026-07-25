/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J1.L211.Basic

/-!
# Words in the L211 generators

A four-letter alphabet: the generators are unipotents of order 11, so
inverse letters are needed.
-/

namespace Sporadic
namespace L211

/-- Generator alphabet for the two-unipotent presentation. -/
inductive Gen where
  | e1
  | e1Inv
  | e2
  | e2Inv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-12 permutation. -/
def toPerm : Gen → Perm12
  | e1 => l211e1
  | e1Inv => l211e1⁻¹
  | e2 => l211e2
  | e2Inv => l211e2⁻¹

/-- Each generator letter evaluates to an element of the generated subgroup. -/
theorem toPerm_mem_L211Subgroup (g : Gen) : g.toPerm ∈ L211Subgroup := by
  cases g <;> simp [toPerm, l211e1_mem, l211e2_mem]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm12
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm12) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `L211Subgroup`. -/
theorem eval_mem_L211Subgroup : ∀ w : Word, eval w ∈ L211Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact L211Subgroup.mul_mem (eval_mem_L211Subgroup rest)
        (Gen.toPerm_mem_L211Subgroup g)

/-- Interpret a word as an element of the generated group. -/
def toL211 (w : Word) : L211Subgroup :=
  ⟨eval w, eval_mem_L211Subgroup w⟩

@[simp]
theorem toL211_toPerm (w : Word) : (toL211 w).1 = eval w :=
  rfl

end Word

end L211
end Sporadic

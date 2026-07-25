/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.J2.U33.Basic

/-!
# Words in the U33 generators

A six-letter alphabet: the generators are transvections of order 3, so
inverse letters are needed (unlike the involution generators of `L34`).
-/

namespace Sporadic
namespace U33

/-- Generator alphabet for the three-transvection presentation. -/
inductive Gen where
  | e1
  | e1Inv
  | e2
  | e2Inv
  | e3
  | e3Inv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-28 permutation. -/
def toPerm : Gen → Perm28
  | e1 => u33e1
  | e1Inv => u33e1⁻¹
  | e2 => u33e2
  | e2Inv => u33e2⁻¹
  | e3 => u33e3
  | e3Inv => u33e3⁻¹

/-- Each generator letter evaluates to an element of the generated subgroup. -/
theorem toPerm_mem_U33Subgroup (g : Gen) : g.toPerm ∈ U33Subgroup := by
  cases g <;> simp [toPerm, u33e1_mem, u33e2_mem, u33e3_mem]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm28
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm28) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `U33Subgroup`. -/
theorem eval_mem_U33Subgroup : ∀ w : Word, eval w ∈ U33Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact U33Subgroup.mul_mem (eval_mem_U33Subgroup rest)
        (Gen.toPerm_mem_U33Subgroup g)

/-- Interpret a word as an element of the generated group. -/
def toU33 (w : Word) : U33Subgroup :=
  ⟨eval w, eval_mem_U33Subgroup w⟩

@[simp]
theorem toU33_toPerm (w : Word) : (toU33 w).1 = eval w :=
  rfl

end Word

end U33
end Sporadic

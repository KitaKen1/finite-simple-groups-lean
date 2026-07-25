/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.HS.GeneratedSubgroup

/-!
# Words in the HS generators

This file defines the small, auditable word language that certificates use.
A certificate may contain words over `a`, `a⁻¹`, `b`, `b⁻¹`, `c`, and `c⁻¹`;
Lean evaluates those words in `Equiv.Perm (Fin 100)` and proves that their
values belong to the generated subgroup.
-/

namespace Sporadic
namespace HSCertificates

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

/-- Interpret a generator letter as a degree-100 permutation. -/
def toPerm : Gen → Perm100
  | a => hsa
  | aInv => hsa⁻¹
  | b => hsb
  | bInv => hsb⁻¹
  | c => hsc
  | cInv => hsc⁻¹

/-- Each generator letter evaluates to an element of the generated subgroup. -/
theorem toPerm_mem_HSSubgroup (g : Gen) : g.toPerm ∈ HSSubgroup := by
  cases g <;>
    simp [toPerm, hsa_mem_HSSubgroup, hsb_mem_HSSubgroup, hsc_mem_HSSubgroup]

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

/-- A word always evaluates to an element of `HSSubgroup`. -/
theorem eval_mem_HSSubgroup : ∀ w : Word, eval w ∈ HSSubgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact HSSubgroup.mul_mem (eval_mem_HSSubgroup rest)
        (Gen.toPerm_mem_HSSubgroup g)

/-- Interpret a word as an element of the generated group `HS`. -/
def toHS (w : Word) : HS :=
  ⟨eval w, eval_mem_HSSubgroup w⟩

@[simp]
theorem toHS_toPerm (w : Word) : (toHS w).1 = eval w :=
  rfl

end Word

end HSCertificates
end Sporadic

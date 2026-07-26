/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.U43.Basic

/-!
# Words in the U43 generators

An eight-letter alphabet: the four generators are transvections of
order 3, so inverse letters are needed.  Four generators are necessary
for `U4(3)` (three transvections always fix the radical of the span of
their centres), which is why this alphabet is larger than the six-letter
`U33` one.
-/

namespace Sporadic
namespace U43

/-- Generator alphabet for the four-transvection presentation. -/
inductive Gen where
  | e1
  | e1Inv
  | e2
  | e2Inv
  | e3
  | e3Inv
  | e4
  | e4Inv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-112 permutation. -/
def toPerm : Gen → Perm112
  | e1 => u43e1
  | e1Inv => u43e1⁻¹
  | e2 => u43e2
  | e2Inv => u43e2⁻¹
  | e3 => u43e3
  | e3Inv => u43e3⁻¹
  | e4 => u43e4
  | e4Inv => u43e4⁻¹

/-- Each generator letter evaluates to an element of the generated
subgroup. -/
theorem toPerm_mem_U43Subgroup (g : Gen) : g.toPerm ∈ U43Subgroup := by
  cases g <;>
    simp [toPerm, u43e1_mem, u43e2_mem, u43e3_mem, u43e4_mem]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm112
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm112) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `U43Subgroup`. -/
theorem eval_mem_U43Subgroup : ∀ w : Word, eval w ∈ U43Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact U43Subgroup.mul_mem (eval_mem_U43Subgroup rest)
        (Gen.toPerm_mem_U43Subgroup g)

/-- Interpret a word as an element of the generated group. -/
def toU43 (w : Word) : U43Subgroup :=
  ⟨eval w, eval_mem_U43Subgroup w⟩

@[simp]
theorem toU43_toPerm (w : Word) : (toU43 w).1 = eval w :=
  rfl

end Word

end U43
end Sporadic

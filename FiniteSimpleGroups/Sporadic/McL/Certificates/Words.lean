/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.McL.GeneratedSubgroup

/-!
# Words in the McL generators

A ten-letter alphabet over the five order-3 generators `a`–`e` (with
inverse letters): `a`–`d` are the lifted `U43` generators fixing `*`,
and `e` is the order-3 mover.
-/

namespace Sporadic
namespace McLCertificates

/-- Generator alphabet for the five-generator presentation. -/
inductive Gen where
  | a
  | aInv
  | b
  | bInv
  | c
  | cInv
  | d
  | dInv
  | e
  | eInv
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a degree-275 permutation. -/
def toPerm : Gen → Perm275
  | a => mcla
  | aInv => mcla⁻¹
  | b => mclb
  | bInv => mclb⁻¹
  | c => mclc
  | cInv => mclc⁻¹
  | d => mcld
  | dInv => mcld⁻¹
  | e => mcle
  | eInv => mcle⁻¹

/-- Each generator letter evaluates to an element of the generated
subgroup. -/
theorem toPerm_mem_McLSubgroup (g : Gen) : g.toPerm ∈ McLSubgroup := by
  cases g <;>
    simp [toPerm, mcla_mem, mclb_mem, mclc_mem, mcld_mem, mcle_mem]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → Perm275
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Perm275) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates to an element of `McLSubgroup`. -/
theorem eval_mem_McLSubgroup : ∀ w : Word, eval w ∈ McLSubgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact McLSubgroup.mul_mem (eval_mem_McLSubgroup rest)
        (Gen.toPerm_mem_McLSubgroup g)

/-- Interpret a word as an element of the generated group `McL`. -/
def toMcL (w : Word) : McL :=
  ⟨eval w, eval_mem_McLSubgroup w⟩

@[simp]
theorem toMcL_toPerm (w : Word) : (toMcL w).1 = eval w :=
  rfl

end Word

end McLCertificates
end Sporadic

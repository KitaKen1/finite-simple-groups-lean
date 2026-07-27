#!/usr/bin/env python3
"""Part 2 of the G2(4) generator: graph assembly and the word layer.

Emits `Graph.lean` (per-generator neighbour-map preservation assembled
from the 104 shards, cardinalities, symmetry, and the transport
lemmas) and `Words.lean` (the ten-letter alphabet with evaluation).
"""

NG = 416
GEN_NAMES = ["g24a", "g24b", "g24c", "g24d", "g24e"]


def range_dispatch(ranges, tail_fmt, var="v"):
    """rcases dispatch over ranges; tail_fmt formats the exact-term with
    {i} (shard index), {var}, and {bound} (the in-range hypothesis)."""
    steps = []
    for i, (lo, hi) in enumerate(ranges[:-1]):
        term = tail_fmt.format(i=i, var=var, bound="h")
        steps.append(f"  rcases Nat.lt_or_ge {var}.val {hi} with h | h\n"
                     f"  · exact {term}")
    term = tail_fmt.format(i=len(ranges) - 1, var=var,
                           bound=f"{var}.isLt")
    steps.append(f"  exact {term}")
    return "\n".join(steps)


def gen_graph_assembly(g24dir, header, ranges, last_shard):
    have_blocks = {}
    for nm in GEN_NAMES:
        have_blocks[nm] = "\n".join(
            f"  have h{i} := Shards.{nm}_maps_{lo:03d}_{hi:03d}"
            for i, (lo, hi) in enumerate(ranges))
    card_haves = "\n".join(
        f"  have h{i} := Shards.nbrs_card_{lo:03d}_{hi:03d}"
        for i, (lo, hi) in enumerate(ranges))
    symm_haves = "\n".join(
        f"  have h{i} := Shards.nbrs_symm_{lo:03d}_{hi:03d}"
        for i, (lo, hi) in enumerate(ranges))

    gen_sections = []
    for nm in GEN_NAMES:
        maps_dispatch = range_dispatch(
            ranges, "h{i} {var} (by omega) {bound}")
        gen_sections.append(f"""
private theorem {nm}_maps_nbrs :
    ∀ v : Fin 416, ∀ w ∈ nbrsRow v,
      G24Perm.{nm} w ∈ nbrsRow (G24Perm.{nm} v) := by
  intro v
{have_blocks[nm]}
{maps_dispatch}

/-- The sharded membership certificates and the cardinality counts give
the neighbour-map certificate for `{nm}`. -/
theorem {nm}_preserves_nbrs : PreservesNbrs G24Perm.{nm} := by
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact mem_nbrs_iff.mpr ({nm}_maps_nbrs v u (mem_nbrs_iff.mp hu))
  · rw [Finset.card_image_of_injective _ G24Perm.{nm}.injective,
      nbrs_card_all v, nbrs_card_all (G24Perm.{nm} v)]
""")

    card_dispatch = range_dispatch(ranges, "h{i} {var} (by omega) {bound}")
    symm_dispatch = range_dispatch(
        ranges, "h{i} {var} (by omega) {bound} u hrow")
    text = f"""{header}import {last_shard}

/-!
# Graph assembly for the 416-point layer

Per-generator neighbour-map preservation, cardinalities, symmetry, and
the transport lemmas used by the chain and residual certificates.
-/

namespace Sporadic
namespace G24Graph

set_option maxRecDepth 400000

theorem nbrsRow_length_all :
    ∀ v : Fin 416, (nbrsRow v).length = 100 := by
  intro v
{card_haves}
{card_dispatch}

theorem nbrs_card_all : ∀ v : Fin 416, (nbrs v).card = 100 := by
  intro v
  show ((⟨↑(nbrsRow v), _⟩ : Finset (Fin 416))).card = 100
  rw [Finset.card_mk, Multiset.coe_card]
  exact nbrsRow_length_all v

theorem mem_nbrs_symm : ∀ u v : Fin 416, u ∈ nbrs v → v ∈ nbrs u := by
  intro u v huv
{symm_haves}
  have hrow := mem_nbrs_iff.mp huv
  apply mem_nbrs_iff.mpr
{symm_dispatch}
{"".join(gen_sections)}
/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : Equiv.Perm (Fin 416)) (hpres : PreservesNbrs π)
    {{u u' v : Fin 416}} (hu : π u = u') (hv : v ∈ nbrs u) :
    π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : Equiv.Perm (Fin 416))
    (hpres : PreservesNbrs π)
    {{u u' v : Fin 416}} (hu : π u = u') (hv : v ∉ nbrs u) :
    π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-- Distinct points have distinct images. -/
theorem ne_of_value (π : Equiv.Perm (Fin 416)) {{u w e : Fin 416}}
    (hu : π u = e) (hne : w ≠ u) : π w ≠ e := fun h =>
  hne (π.injective (h.trans hu.symm))

end G24Graph
end Sporadic
"""
    (g24dir / "Graph.lean").write_text(text)


def gen_words(g24dir, header):
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.Graph

/-!
# Words over the five G2(4) generators
-/

namespace Sporadic
namespace G24Words

open G24Perm

/-- Generator alphabet. -/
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

/-- A certificate word. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a letter as a degree-416 permutation. -/
def toPerm : Gen → Equiv.Perm (Fin 416)
  | a => g24a
  | aInv => g24a⁻¹
  | b => g24b
  | bInv => g24b⁻¹
  | c => g24c
  | cInv => g24c⁻¹
  | d => g24d
  | dInv => g24d⁻¹
  | e => g24e
  | eInv => g24e⁻¹

end Gen

namespace Word

/-- Evaluate a word (first letter acts first). -/
def eval : Word → Equiv.Perm (Fin 416)
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : Equiv.Perm (Fin 416)) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

end Word

end G24Words
end Sporadic
"""
    (g24dir / "Words.lean").write_text(text)

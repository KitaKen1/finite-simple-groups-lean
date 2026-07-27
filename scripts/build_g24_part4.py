#!/usr/bin/env python3
"""Part 4 of the G2(4) generator: subgroup, pins, and the J2 bridge.

Emits:
  * `GeneratedSubgroup.lean` -- the closure of the five generators and
    closure-level neighbour preservation;
  * `Pins.lean` -- the level pin sets (constraint sets bounding each
    chain orbit) with kernel-checked membership rules;
  * `Bridge.lean` -- the below-100 stability of infinity-fixing
    members, the restriction values of the four lifts (equal to the
    verified J2 generators), and the kernel-triviality residual
    (fixing infinity and the 100 Hall-Janko vertices forces the
    identity).
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

NG = 416
BASE = [415, 0, 1, 2, 3, 6, 12]
GEN_NAMES = ["g24a", "g24b", "g24c", "g24d", "g24e"]


def gen_generated_subgroup(g24dir, header):
    mems = "\n".join(
        f"""theorem {nm}_mem : G24Perm.{nm} ∈ G24Subgroup :=
  Subgroup.subset_closure (by simp)""" for nm in GEN_NAMES)
    pres_cases = "\n".join(
        f"    · exact {nm}_preserves_nbrs" for nm in GEN_NAMES)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.Residual
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The G2(4) subgroup and closure-level preservation
-/

namespace Sporadic
namespace G24Group

open G24Perm G24Graph

/-- The G2(4) subgroup of the 416-point symmetric group. -/
def G24Subgroup : Subgroup (Equiv.Perm (Fin 416)) :=
  Subgroup.closure {{g24a, g24b, g24c, g24d, g24e}}

{mems}

theorem preservesNbrs_one : PreservesNbrs (1 : Equiv.Perm (Fin 416)) := by
  intro v
  simp

theorem preservesNbrs_mul {{g h : Equiv.Perm (Fin 416)}}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have himg : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [himg, hh v, hg (h v)]
  rfl

theorem preservesNbrs_inv {{g : Equiv.Perm (Fin 416)}}
    (hg : PreservesNbrs g) : PreservesNbrs g⁻¹ := by
  intro v
  have h := hg (g⁻¹ v)
  have hv : g (g⁻¹ v) = v := Equiv.Perm.eq_inv_iff_eq.mp rfl
  rw [hv] at h
  rw [← h, Finset.image_image]
  have hcomp : (⇑g⁻¹ ∘ ⇑g) = id := by
    funext x
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
  rw [hcomp, Finset.image_id]

/-- Every member preserves the neighbour map. -/
theorem g24_preserves_nbrs :
    ∀ g ∈ G24Subgroup, PreservesNbrs g := by
  intro g hg
  refine Subgroup.closure_induction
    (p := fun y _ => PreservesNbrs y) ?_ ?_ ?_ ?_ hg
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
{pres_cases}
  · exact preservesNbrs_one
  · intro a b _ _ ha hb
    exact preservesNbrs_mul ha hb
  · intro a _ ha
    exact preservesNbrs_inv ha

end G24Group
end Sporadic
"""
    (g24dir / "GeneratedSubgroup.lean").write_text(text)


def compute_pin_rules(gadj, base):
    """For levels 2..6: the candidate set for the next base point given
    the fixed prefix, described by adjacency constraints, and checked
    to have the expected size."""
    rules = []
    for li in range(1, len(base)):
        v = base[li]
        prefix = base[:li]
        mems = [u for u in prefix if v in gadj[u]]
        notmems = [u for u in prefix if v not in gadj[u]]
        cands = set(range(NG))
        for u in mems:
            cands &= gadj[u]
        for u in notmems:
            cands -= gadj[u] | {u}
        rules.append((li, v, mems, notmems, sorted(cands)))
    return rules


def gen_pins(g24dir, header, rules):
    sections = []
    for (li, v, mems, notmems, cands) in rules:
        toks = ", ".join(str(x) for x in cands)
        hyps = []
        for u in mems:
            hyps.append(f"w ∈ nbrsRow ({u} : Fin 416)")
        for u in notmems:
            hyps.append(f"w ∉ nbrsRow ({u} : Fin 416)")
            hyps.append(f"w ≠ ({u} : Fin 416)")
        hyp_txt = " ∧\n       ".join(hyps)
        sections.append(f"""
set_option maxHeartbeats 409600000 in
-- Level-{li} pin: the adjacency profile of the prefix bounds the
-- candidates; kernel-checked over all 416 vertices.
set_option maxRecDepth 400000 in
/-- Level-{li} candidate list (size {len(cands)}). -/
def pinList{li} : List (Fin 416) :=
  [{toks}]

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 400000 in
theorem pin{li}_mem :
    ∀ w : Fin 416,
      ({hyp_txt}) →
      w ∈ pinList{li} := by
  decide +kernel
""")
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.GeneratedSubgroup

/-!
# Pin sets for the chain levels

Candidate lists for each base point of the chain given the adjacency
profile of the fixed prefix.
-/

namespace Sporadic
namespace G24Pins

open G24Graph

set_option Elab.async false
{"".join(sections)}
end G24Pins
end Sporadic
"""
    (g24dir / "Pins.lean").write_text(text)


def gen_bridge(g24dir, header, named, j2gens, nbrs_sets):
    import build_mcl
    build_mcl.NV = NG

    # below-100 stability: nbrs(415) is exactly {0..99}
    below_cert = """set_option maxHeartbeats 25600000 in
-- The neighbour row of infinity is the initial segment.
set_option maxRecDepth 400000 in
theorem nbrsRow_inf :
    ∀ w : Fin 416, w ∈ nbrsRow (415 : Fin 416) ↔ w.val < 100 := by
  decide +kernel
"""

    # restriction values: the four lifts act on 0..99 as the J2 gens
    restr_certs = []
    for nm, j2nm in zip(["g24a", "g24b", "g24c", "g24d"],
                        ["j2a", "j2b", "j2c", "j2d"]):
        restr_certs.append(f"""set_option maxHeartbeats 25600000 in
-- The lift acts on the Hall-Janko part as the verified generator.
set_option maxRecDepth 400000 in
theorem {nm}_restr :
    ∀ v : Fin 100,
      (G24Perm.{nm} ⟨v.val, by omega⟩ : Fin 416).val =
        (Sporadic.{j2nm} v).val := by
  decide +kernel
""")

    # kernel residual: fixing infinity and all of 0..99 forces identity
    img0 = {415: 415}
    for v in range(100):
        img0[v] = v
    steps, img = build_mcl.forced_steps_partial(nbrs_sets, img0)
    assert len(img) == NG and all(img[v] == v for v in range(NG)), \
        "kernel residual propagation incomplete"
    lemmas = []
    proof = []
    hname = {415: ("h415", "415")}
    for v in range(100):
        hname[v] = (f"(hbelow ⟨{v}, by decide⟩ (by decide))", str(v))
    k = 0
    for (v, target, mems, notmems, excl) in steps:
        k += 1
        hyps, args = [], []
        for u in mems:
            hyps.append(f"w ∈ nbrs {hname[u][1]}")
            args.append(f"(mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in notmems:
            hyps.append(f"w ∉ nbrs {hname[u][1]}")
            args.append(
                f"(not_mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in excl:
            hyps.append(f"w ≠ {hname[u][1]}")
            args.append(f"(ne_of_value π {hname[u][0]} (by decide))")
        stmt = build_mcl.wrap_chain(
            hyps, " →", "    ∀ w : Fin 416,", "      ",
            tail=f" → w = {target} := by")
        lemmas.append(f"private theorem kerQ_{k} :\n{stmt}\n"
                      "  decide +kernel\n")
        body = build_mcl.wrap_chain(args, "", f"  kerQ_{k} _", "    ")
        proof.append(f"  have hv{v} : π {v} = {target} :=\n{body}")
        hname[v] = (f"hv{v}", str(target))
    leaf = ["  apply Equiv.ext", "  intro x", "  fin_cases x"]
    for x in range(NG):
        if x < 100:
            leaf.append(f"  · exact hbelow ⟨{x}, by decide⟩ (by decide)")
        elif x == 415:
            leaf.append("  · exact h415")
        else:
            leaf.append(f"  · exact {hname[x][0]}")
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.Pins
import FiniteSimpleGroups.Sporadic.J2.Permutations

/-!
# The bridge to the verified J2 layer

Members fixing `415` stabilize the Hall-Janko segment; the four lifted
generators restrict to the verified J2 generators; and fixing infinity
together with the whole segment forces the identity (the kernel
residual for the restriction homomorphism).
-/

namespace Sporadic
namespace G24Bridge

open G24Graph

set_option Elab.async false

{below_cert}
{"".join(restr_certs)}
{chr(10).join(lemmas)}
set_option maxHeartbeats 819200000 in
-- Forced propagation with 416 case checks; elaboration-heavy.
/-- Fixing infinity and the Hall-Janko segment forces the identity. -/
theorem fixed_segment_unique (π : Equiv.Perm (Fin 416))
    (hpres : PreservesNbrs π) (h415 : π 415 = 415)
    (hbelow : ∀ v : Fin 416, v.val < 100 → π v = v) :
    π = 1 := by
{chr(10).join(proof)}
{chr(10).join(leaf)}

end G24Bridge
end Sporadic
"""
    (g24dir / "Bridge.lean").write_text(text)
    return len(lemmas)

#!/usr/bin/env python3
"""Construct HS (Higman-Sims) certificates on top of the repo's M22.

The Higman-Sims graph on 100 vertices is built from the repo's own Steiner
system S(3,6,22):

  vertices 0..21  : the 22 points,
  vertices 22..98 : the 77 hexads (repo order),
  vertex   99     : the extra vertex *.

  * ~ every point;  point p ~ hexad B iff p in B;  hexads B ~ B' iff disjoint.

This is the strongly regular graph srg(100, 22, 0, 6); its automorphism
group is HS:2 with HS of order 44352000 = 100 * |M22|.

Pipeline:
  1. Build the graph, check the srg parameters and both diameters.
  2. The two M22 generators induce automorphisms h1, h2 fixing * (acting on
     points as on Fin 22 and on hexad-vertices by the block action).
  3. Find a graph automorphism h3 moving * (randomized backtracking), and
     the base-fixing outer involution tau (needed for the final-stabilizer
     parity branch); record their cycle types and signs.
  4. Verify the order bounds exactly as Lean will: the orbit of * under
     <h1,h2,h3> is everything (lower bound 100 * |M22|), and forced
     propagation from the base 99,0,1,2,5,3 pins any adjacency-preserving
     permutation to {id, tau} (upper bound 2 * 44352000, cut to 44352000
     by the parity certificate sign(tau) = -1 if tau is odd).
  5. Emit certificate data for Lean (phase 2).

Only the *data* is trusted from this script; Lean re-verifies every claim by
kernel-checked `decide` proofs.
"""

import itertools
import random
import re
from math import comb
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
M22DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M22"
HSDIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "HS"

N = 100
STAR = 99


# ---------------------------------------------------------------------------
# Permutation helpers
# ---------------------------------------------------------------------------

def pmul(p, q):
    return tuple(p[q[x]] for x in range(len(p)))


def pinv(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def pid(n):
    return tuple(range(n))


def from_cycles(cycles, n):
    p = list(range(n))
    for cyc in cycles:
        for i, x in enumerate(cyc):
            p[x] = cyc[(i + 1) % len(cyc)]
    return tuple(p)


def cycles_of(p):
    n = len(p)
    seen = [False] * n
    out = []
    for i in range(n):
        if not seen[i]:
            cyc = []
            j = i
            while not seen[j]:
                seen[j] = True
                cyc.append(j)
                j = p[j]
            if len(cyc) > 1:
                out.append(cyc)
    return out


def sign_of(p):
    return (-1) ** sum(len(c) - 1 for c in cycles_of(p))


# ---------------------------------------------------------------------------
# Step 1: the Higman-Sims graph from the repo's S(3,6,22)
# ---------------------------------------------------------------------------

def parse_hexads():
    text = (M22DIR / "Certificates" / "SteinerSystem.lean").read_text()
    m = re.search(r"def wittBlockList : List Block :=\s*\[(.*?)\]\s*/--",
                  text, re.S)
    blocks = []
    for bm in re.finditer(r"\(\{([0-9,\s]+)\}", m.group(1)):
        pts = tuple(sorted(int(t) for t in bm.group(1).split(",")))
        assert len(pts) == 6
        blocks.append(pts)
    assert len(blocks) == 77
    return blocks


def parse_m22_generators():
    text = (M22DIR / "Permutations.lean").read_text()

    def parse_def(name):
        m = re.search(rf"def {name} : Perm22 :=\n(.*?)\n\n", text, re.S)
        return [[int(t) for t in cm.group(1).split(",")]
                for cm in re.finditer(r"\(\[([0-9,\s]+)\]", m.group(1))]

    return parse_def("m22a"), parse_def("m22b")


def build_graph(hexads):
    nbrs = [set() for _ in range(N)]

    def add(u, v):
        nbrs[u].add(v)
        nbrs[v].add(u)

    for p in range(22):
        add(STAR, p)
    for i, B in enumerate(hexads):
        for p in B:
            add(p, 22 + i)
    for i, B in enumerate(hexads):
        for j in range(i + 1, 77):
            if not set(B) & set(hexads[j]):
                add(22 + i, 22 + j)

    # srg(100, 22, 0, 6)
    assert all(len(nbrs[v]) == 22 for v in range(N))
    for u in range(N):
        for v in range(u + 1, N):
            c = len(nbrs[u] & nbrs[v])
            if v in nbrs[u]:
                assert c == 0, (u, v, c)  # triangle-free
            else:
                assert c == 6, (u, v, c)
    print("srg(100, 22, 0, 6) verified (triangle-free, mu = 6)")

    # diameter 2 for the graph is the mu = 6 line above; check the
    # complement analogue: adjacent vertices have a common non-neighbor
    for u in range(N):
        for v in nbrs[u]:
            if u < v:
                assert any(w != u and w != v and w not in nbrs[u]
                           and w not in nbrs[v] for w in range(N))
    print("complement common-non-neighbor property verified")
    return [frozenset(s) for s in nbrs]


# ---------------------------------------------------------------------------
# Step 2: the induced M22 generators
# ---------------------------------------------------------------------------

def induce(perm22, hexads):
    """Extend a hexad-preserving degree-22 permutation to the 100 vertices."""
    index = {tuple(sorted(B)): i for i, B in enumerate(hexads)}
    p = list(range(N))
    for x in range(22):
        p[x] = perm22[x]
    for i, B in enumerate(hexads):
        img = tuple(sorted(perm22[x] for x in B))
        p[22 + i] = 22 + index[img]
    return tuple(p)


# ---------------------------------------------------------------------------
# Step 3: graph automorphisms by randomized backtracking
# ---------------------------------------------------------------------------

def find_automorphism(nbrs, rng, prescribed=None, forbid_identity=False):
    n = len(nbrs)
    img = [-1] * n
    used = [False] * n
    if prescribed:
        for k, v in prescribed.items():
            img[k] = v
            used[v] = True

    def consistent(x):
        for y in range(n):
            if img[y] >= 0 and y != x:
                if (y in nbrs[x]) != (img[y] in nbrs[img[x]]):
                    return False
        return True

    # order: prescribed first, then by number of already-mapped neighbors
    def dfs(count):
        if count == n:
            if forbid_identity and all(img[i] == i for i in range(n)):
                return False
            return True
        # most-constrained unmapped vertex
        best, bestc = -1, -1
        for x in range(n):
            if img[x] < 0:
                c = sum(1 for y in nbrs[x] if img[y] >= 0)
                if c > bestc:
                    best, bestc = x, c
        x = best
        vals = [v for v in range(n) if not used[v]]
        rng.shuffle(vals)
        for v in vals:
            img[x] = v
            used[v] = True
            if consistent(x) and dfs(count + 1):
                return True
            img[x] = -1
            used[v] = False
        return False

    if dfs(sum(1 for i in img if i >= 0)):
        return tuple(img)
    return None


# ---------------------------------------------------------------------------
# Step 4: forced propagation on the graph
# ---------------------------------------------------------------------------

def propagate(nbrs, base, images=None):
    """Constraint-propagate a partial automorphism fixing `base`.

    Returns the list of forced full images (1 or 2 completions expected:
    the identity and possibly the base-fixing outer involution).
    """
    n = len(nbrs)

    def complete(img):
        # candidates for each unknown vertex
        img = dict(img)
        while len(img) < n:
            progress = False
            best_v, best_cands = None, None
            for v in range(n):
                if v in img:
                    continue
                cands = set(range(n)) - set(img.values())
                for u, iu in img.items():
                    if v in nbrs[u]:
                        cands &= nbrs[iu]
                    else:
                        cands -= nbrs[iu] | {iu}
                if len(cands) == 0:
                    return []
                if len(cands) == 1:
                    img[v] = cands.pop()
                    progress = True
                    break
                if best_cands is None or len(cands) < len(best_cands):
                    best_v, best_cands = v, cands
            if not progress:
                out = []
                for c in best_cands:
                    img2 = dict(img)
                    img2[best_v] = c
                    out.extend(complete(img2))
                return out
        return [tuple(img[v] for v in range(n))]

    start = {v: v for v in base}
    if images:
        start.update(images)
    return complete(start)


# ---------------------------------------------------------------------------
# forced propagation with recorded certificates
# ---------------------------------------------------------------------------

def forced_steps(nbrs, images):
    """Propagate a partial map to a full one, recording per-step certificates.

    images: dict v -> image for the initially known vertices.
    Each emitted step is (v, target, mems, notmems, excl) where
      mems    : known u with v ~ u        (=> pi v in nbrs (images[u]))
      notmems : known u with v !~ u, v!=u (=> pi v not in nbrs (images[u]))
      excl    : known u                    (=> pi v != images[u])
    and the decide lemma
      forall w, w in nbrs u1' -> ... -> w not in nbrs u2' -> ... -> w != e ->
        [w = d1 or ... or] w = target
    holds over Fin 100 (overflow exclusions beyond the six-hypothesis decide
    budget go into the disjunction, resolved by the caller).
    """
    n = len(nbrs)
    img = dict(images)
    steps = []
    while len(img) < n:
        progress = False
        for v in range(n):
            if v in img:
                continue
            known = list(img)
            # full candidate set under all constraints
            cands = set(range(n))
            for u in known:
                if v in nbrs[u]:
                    cands &= nbrs[img[u]]
                else:
                    cands -= nbrs[img[u]] | {img[u]}
            if len(cands) != 1:
                continue
            target = next(iter(cands))
            # greedy minimal certificate within the six-hypothesis budget
            mems, notmems = [], []
            cur = set(range(n))
            used = set()
            ok = False
            while True:
                # the emitted Lean hypotheses are weaker than the internal
                # reduction: a "not" hypothesis only removes nbrs[img[u]],
                # not img[u] itself (injectivity is separate), so recompute
                # the candidate set with the emitted semantics before
                # deciding which explicit exclusions are needed
                lean_cur = set(range(n))
                for u in mems:
                    lean_cur &= nbrs[img[u]]
                for u in notmems:
                    lean_cur -= nbrs[img[u]]
                excl = [u for u in known
                        if img[u] in lean_cur and img[u] != target]
                leftover = [c for c in lean_cur if c != target
                            and c not in {img[u] for u in excl}]
                if not leftover and len(mems) + len(notmems) + len(excl) <= 6:
                    ok = True
                    break
                best, bestu, bestkind = None, None, None
                for u in known:
                    if u in used:
                        continue
                    if v in nbrs[u]:
                        red = cur & nbrs[img[u]]
                        kind = "mem"
                    else:
                        red = cur - (nbrs[img[u]] | {img[u]})
                        kind = "not"
                    if len(red) < len(cur) and (best is None
                                                or len(red) < len(best)):
                        best, bestu, bestkind = red, u, kind
                if best is None or len(mems) + len(notmems) >= 5:
                    break
                cur = best
                used.add(bestu)
                (mems if bestkind == "mem" else notmems).append(bestu)
            if not ok:
                continue  # not certifiable within budget; try another vertex
            steps.append((v, target, mems, notmems, excl))
            img[v] = target
            progress = True
            break
        assert progress, (len(img), "propagation stuck")
    return steps, img


# ---------------------------------------------------------------------------
# Lean code generation
# ---------------------------------------------------------------------------

HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_hs.py`.
-/
"""


def finset_lit(pts):
    return "({" + ", ".join(str(x) for x in sorted(pts)) + "} : Finset (Fin 100))"


def wrap_chain(tokens, sep, first_indent, cont_indent, tail="", width=96):
    lines = []
    cur = first_indent
    for i, tok in enumerate(tokens):
        piece = tok + (sep if i < len(tokens) - 1 else tail)
        if cur.strip() and len(cur) + len(piece) + 1 > width:
            lines.append(cur.rstrip())
            cur = cont_indent + piece
        else:
            cur += ("" if not cur.strip() else " ") + piece
    lines.append(cur.rstrip())
    return "\n".join(lines)


def perm_to_formperm(p, indent="    "):
    """Render a permutation as a product of List.formPerm cycles."""
    cycs = cycles_of(p)
    parts = []
    for cyc in cycs:
        parts.append("List.formPerm ([" + ", ".join(str(x) for x in cyc)
                     + "] : List (Fin 100))")
    if not parts:
        return indent + "1"
    return (" *\n" + indent).join(parts)


def gen_permutations(h1, h2, h3):
    def formperms(p):
        parts = []
        for cyc in cycles_of(p):
            toks = [str(x) for x in cyc]
            line = "    List.formPerm ([" + ", ".join(toks) + "] : List (Fin 100))"
            if len(line) > 96:
                line = wrap_chain(toks, ",", "    List.formPerm ([", "      ",
                                  tail="] : List (Fin 100))", width=92)
            parts.append(line)
        return " *\n".join(parts).lstrip()

    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import FiniteSimpleGroups.Sporadic.HS.Basic

/-!
# Explicit degree-100 permutations

The first two generators are the `M22` generators acting on the 100
vertices of the Higman-Sims graph: on the 22 points `0,…,21` as on
`Fin 22`, on the hexad vertices `22+i` by the block action, fixing the
vertex `* = 99`.  The third generator is an (even) automorphism of the
graph moving `*`, found by `scripts/build_hs.py`.  They are input data for
certificates, not trusted mathematical facts: Lean re-verifies the
neighbour-map and order certificates.
-/

namespace Sporadic

open Equiv Equiv.Perm

/-- The first generator: `m22a` on the 100 vertices (order 5, fixes `*`). -/
def hsa : Perm100 :=
  {formperms(h1)}

/-- The second generator: `m22b` on the 100 vertices (order 8, fixes `*`). -/
def hsb : Perm100 :=
  {formperms(h2)}

/-- The third generator: an even automorphism of the graph moving `*`. -/
def hsc : Perm100 :=
  {formperms(h3)}

/-- Milestone sanity check: `hsa` is an equivalence, hence a permutation. -/
theorem hsa_bijective : Function.Bijective hsa :=
  hsa.bijective

/-- Milestone sanity check: `hsb` is an equivalence, hence a permutation. -/
theorem hsb_bijective : Function.Bijective hsb :=
  hsb.bijective

/-- Milestone sanity check: `hsc` is an equivalence, hence a permutation. -/
theorem hsc_bijective : Function.Bijective hsc :=
  hsc.bijective

end Sporadic
"""
    (HSDIR / "Permutations.lean").write_text(text)


def nbr_lit(pts):
    toks = [str(x) for x in sorted(pts)]
    s = "    ({" + ", ".join(toks) + "} : Finset (Fin 100))"
    if len(s) <= 98:
        return s
    return wrap_chain(toks, ",", "    ({", "      ",
                      tail="} : Finset (Fin 100))", width=94)


def gen_graph(nbrs, tau):
    lines = [HEADER]
    lines.append("import FiniteSimpleGroups.Sporadic.HS.GeneratedSubgroup\n")
    lines.append("""/-!
# The Higman-Sims graph certificate workspace

The neighbour table below is the Higman-Sims graph built on the repo's
`S(3,6,22)`: vertices `0..21` are the points, `22+i` is the `i`-th hexad of
the `M22` block list, and `99` is the extra vertex `*`; `*` is adjacent to
every point, a point is adjacent to the hexads containing it, and two
hexads are adjacent iff they are disjoint.  This is the strongly regular
graph `srg(100, 22, 0, 6)` and its automorphism group is `HS:2`.

The data is generated by `scripts/build_hs.py`; it is not trusted: Lean
checks the finite claims recorded here, including the neighbour-map
certificates for all three generators.
-/

namespace Sporadic
namespace HSCertificates
namespace Graph

set_option maxRecDepth 40000 in
/-- The neighbour list of each vertex (proof-free `getD` indexing). -/
def nbrsList : List (Finset (Fin 100)) :=
  [""")
    body = ",\n".join(nbr_lit(nbrs[v]) for v in range(N))
    lines.append(body)
    lines.append("""  ]

set_option maxRecDepth 400000 in
theorem nbrsList_length : nbrsList.length = 100 := by
  decide

/-- The neighbours of a vertex. -/
def nbrs (v : Fin 100) : Finset (Fin 100) :=
  nbrsList.getD v.1 ∅

/-- A permutation maps neighbour sets to neighbour sets. -/
def PreservesNbrs (g : Perm100) : Prop :=
  ∀ v : Fin 100, (nbrs v).image g = nbrs (g v)
""")
    for nm, pretty in (("hsa", "hsa"), ("hsb", "hsb"), ("hsc", "hsc")):
        lines.append(f"""
set_option maxHeartbeats 12800000 in
-- The 100-vertex neighbour-map certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Lean verifies the neighbour-map certificate for `{pretty}`. -/
theorem {nm}_preserves_nbrs : PreservesNbrs {nm} := by
  intro v
  revert v
  decide +kernel
""")
    lines.append("""
theorem PreservesNbrs.one : PreservesNbrs (1 : Perm100) := by
  intro v
  simp

theorem PreservesNbrs.mul {g h : Perm100}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs.inv {g : Perm100}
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

/-- Every element of the generated subgroup preserves the neighbour map. -/
theorem HS_preserves_nbrs (g : HS) : PreservesNbrs g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesNbrs x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hsa_preserves_nbrs
      · exact hsb_preserves_nbrs
      · exact hsc_preserves_nbrs)
    PreservesNbrs.one
    (fun x y _ _ hx hy => PreservesNbrs.mul hx hy)
    (fun x _ hx => PreservesNbrs.inv hx)
    g.2

/-! ## Transport lemmas for propagation -/

/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : Perm100) (hpres : PreservesNbrs π)
    {u u' v : Fin 100} (hu : π u = u') (hv : v ∈ nbrs u) : π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : Perm100) (hpres : PreservesNbrs π)
    {u u' v : Fin 100} (hu : π u = u') (hv : v ∉ nbrs u) : π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-- Distinct points have distinct images. -/
theorem ne_of_value (π : Perm100) {u w e : Fin 100}
    (hu : π u = e) (hne : w ≠ u) : π w ≠ e := fun h =>
  hne (π.injective (h.trans hu.symm))

/-! ## Structural pins used by the stabilizer chain -/

set_option maxRecDepth 400000 in
/-- The neighbours of `*` are exactly the 22 points. -/
theorem nbrs_star : nbrs 99 = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21} : Finset (Fin 100)) := by
  decide

set_option maxHeartbeats 1600000 in
-- The 100-vertex uniqueness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The only vertices adjacent to all of `0`, `1`, `2` are `*` and the
`B0`-vertex `22`. -/
theorem common_nbrs_012 :
    ∀ w : Fin 100, 0 ∈ nbrs w → 1 ∈ nbrs w → 2 ∈ nbrs w →
      w = 22 ∨ w = 99 := by
  decide

set_option maxHeartbeats 1600000 in
-- The 100-vertex pin certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- A point outside the block `B0` (16 possibilities). -/
theorem pin_outside_B0 :
    ∀ w : Fin 100, w ∈ nbrs 99 → w ∉ nbrs 22 →
      w ∈ ({5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} :
        Finset (Fin 100)) := by
  decide

set_option maxHeartbeats 1600000 in
-- The 100-vertex pin certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- A point of `B0` other than the fixed `0,1,2` is `3`, `4`, or `21`. -/
theorem pin_inside_B0 :
    ∀ w : Fin 100, w ∈ nbrs 99 → w ∈ nbrs 22 → w ≠ 0 → w ≠ 1 → w ≠ 2 →
      w ∈ ({3, 4, 21} : Finset (Fin 100)) := by
  decide

set_option maxRecDepth 400000 in
/-- Adjacency is symmetric (in the direction the chain needs). -/
theorem mem_nbrs_symm :
    ∀ u v : Fin 100, u ∈ nbrs v → v ∈ nbrs u := by
  decide +kernel

set_option maxHeartbeats 25600000 in
-- The 100x100 diameter-two certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Any two distinct non-adjacent vertices have a common neighbour. -/
theorem common_nbr_exists :
    ∀ u v : Fin 100, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 100, w ∈ nbrs u ∧ w ∈ nbrs v := by
  decide +kernel

set_option maxHeartbeats 25600000 in
-- The 100x100 complement certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Any two adjacent vertices have a common non-neighbour distinct from both. -/
theorem common_non_nbr_exists :
    ∀ u v : Fin 100, v ∈ nbrs u →
      ∃ w : Fin 100, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v := by
  decide +kernel

end Graph
end HSCertificates
end Sporadic
""")
    (HSDIR / "Certificates" / "Graph.lean").write_text("\n".join(lines))


def parse_m22_word_tables():
    text = (M22DIR / "Certificates" / "StabilizerChain.lean").read_text()
    tables = {}
    for name in ["orbitZeroWord", "zeroStabilizerWord", "zeroOneStabilizerWord",
                 "levelFourWord", "levelFiveWord"]:
        m = re.search(
            rf"def {name} \(x : Fin 22\) : Word :=\n  match x\.val with\n(.*?)\n\n",
            text, re.S)
        entries = []
        for line in m.group(1).splitlines():
            lm = re.match(r"\s*\| (\d+) => \[(.*)\]", line)
            if lm:
                entries.append((int(lm.group(1)), lm.group(2)))
        tables[name] = entries
    return tables


def gen_stabilizer_chain(l1_words, hex_words, tables):
    def fmt_word(word):
        return "[" + ", ".join(f"Gen.{l}" for l in word) + "]"

    def table_body(entries, wrap=True):
        out = []
        for (v, w) in entries:
            line = f"  | {v} => [{w}]"
            if len(line) <= 100:
                out.append(line)
            else:
                toks = [t.strip() for t in w.split(",")]
                out.append(wrap_chain(toks, ",", f"  | {v} => [", "      ",
                                      tail="]"))
        out.append("  | _ => []")
        return "\n".join(out)

    l1 = [(x, ", ".join(f"Gen.{l}" for l in w))
          for x, w in sorted(l1_words.items()) if x != STAR]
    hexes = [(x, ", ".join(f"Gen.{l}" for l in w))
             for x, w in sorted(hex_words.items()) if x != 22]

    level_specs = [
        ("levelTwoWord", table_body(tables["orbitZeroWord"]),
         ["x ∈ nbrs 99"], "0", ["99"]),
        ("levelThreeWord", table_body(tables["zeroStabilizerWord"]),
         ["x ∈ nbrs 99", "x ≠ 0"], "1", ["99", "0"]),
        ("levelFourWord", table_body(tables["zeroOneStabilizerWord"]),
         ["x ∈ nbrs 99", "x ≠ 0", "x ≠ 1"], "2", ["99", "0", "1"]),
        ("levelFiveWord", table_body(tables["levelFourWord"]),
         ["x ∈ nbrs 99", "x ∉ nbrs 22"], "5", ["99", "0", "1", "2"]),
        ("levelSixWord", table_body(tables["levelFiveWord"]),
         ["x = 3 ∨ x = 4 ∨ x = 21"], "3", ["99", "0", "1", "2", "5"]),
    ]

    parts = [f"""{HEADER}import FiniteSimpleGroups.Sporadic.HS.Certificates.Words
import FiniteSimpleGroups.Sporadic.HS.Certificates.Graph

/-!
# Stabilizer-chain certificates

Verified data for the cardinality route with base `99(*), 0, 1, 2, 5, 3`
and orbit sizes `100, 22, 21, 20, 16, 3`:

* the orbit of `*` has size `100` (BFS words over all three generators);
* the stabilizer of `*` moves `0` through the 22 points (= the neighbours
  of `*`), and the words are the `M22` first-step words: `hsa`, `hsb` act
  on the points exactly as `m22a`, `m22b`;
* similarly for the next levels, ending with the block pins through the
  `B0`-vertex `22`;
* `hexadWord x` fixes `*` and moves the `B0`-vertex `22` to any hexad
  vertex (used by the rank-3 simplicity argument, together with
  `levelTwoWord` for the point orbit).

No external computation is trusted here until it is represented as data
and checked by Lean.
-/

namespace Sporadic
namespace HSCertificates
namespace StabilizerChain

open Graph

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product : 100 * 22 * 21 * 20 * 16 * 3 = 44352000 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `*` to `x`. -/
def levelOneWord (x : Fin 100) : Word :=
  match x.val with
{table_body(l1)}

/-- Words fixing `*` and sending the `B0`-vertex `22` to any hexad vertex. -/
def hexadWord (x : Fin 100) : Word :=
  match x.val with
{table_body(hexes)}
"""]
    for (name, body, guards, mv, fixed) in level_specs:
        doc_fix = ",".join(fixed)
        parts.append(f"""
/-- Words fixing `{doc_fix}` and moving `{mv}`. -/
def {name} (x : Fin 100) : Word :=
  match x.val with
{body}
""")

    parts.append("""
set_option maxRecDepth 400000 in
/-- The first-step certificate words send `*` to every vertex. -/
theorem levelOneWord_maps_star_all :
    ∀ x : Fin 100, (Word.eval (levelOneWord x)) (99 : Fin 100) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The hexad words fix `*`. -/
theorem hexadWord_fixes_star_all :
    ∀ x : Fin 100, x ∉ nbrs 99 → x ≠ 99 →
      (Word.eval (hexadWord x)) (99 : Fin 100) = 99 := by
  decide

set_option maxRecDepth 400000 in
/-- The hexad words send the `B0`-vertex `22` to the requested vertex. -/
theorem hexadWord_maps_22_all :
    ∀ x : Fin 100, x ∉ nbrs 99 → x ≠ 99 →
      (Word.eval (hexadWord x)) (22 : Fin 100) = x := by
  decide
""")
    for (name, _, guards, mv, fixed) in level_specs:
        gstr = " ".join(f"{g} →" for g in guards)
        binder = f"    ∀ x : Fin 100, {gstr}"
        for pt in fixed:
            parts.append(f"""
set_option maxRecDepth 400000 in
/-- The `{name}` certificate words fix `{pt}`. -/
theorem {name}_fixes_{pt}_all :
{binder}
      (Word.eval ({name} x)) ({pt} : Fin 100) = {pt} := by
  decide
""")
        parts.append(f"""
set_option maxRecDepth 400000 in
/-- The `{name}` certificate words move `{mv}` to the requested vertex. -/
theorem {name}_maps_{mv}_all :
{binder}
      (Word.eval ({name} x)) ({mv} : Fin 100) = x := by
  decide
""")
    parts.append("""
end StabilizerChain
end HSCertificates
end Sporadic
""")
    (HSDIR / "Certificates" / "StabilizerChain.lean").write_text("".join(parts))


def emit_branch(steps, hname, kcount_start, lemmas, proof, hpres="hpres"):
    """Emit forced steps (shared with both branches)."""
    kcount = kcount_start
    for (v, target, mems, notmems, excl) in steps:
        kcount += 1
        hyps = []
        args = []
        for u in mems:
            hyps.append(f"w ∈ nbrs {hname[u][1]}")
            args.append(f"(mem_nbrs_map π {hpres} {hname[u][0]} (by decide))")
        for u in notmems:
            hyps.append(f"w ∉ nbrs {hname[u][1]}")
            args.append(f"(not_mem_nbrs_map π {hpres} {hname[u][0]} (by decide))")
        for u in excl:
            hyps.append(f"w ≠ {hname[u][1]}")
            args.append(f"(ne_of_value π {hname[u][0]} (by decide))")
        assert len(hyps) <= 6, (v, len(hyps))
        stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 100,", "      ",
                          tail=f" → w = {target} := by")
        lemmas.append(f"""private theorem stepP_{kcount} :
{stmt}
  decide
""")
        body = wrap_chain(args, "", f"    stepP_{kcount} _", "      ")
        proof.append(f"  have hv{v} : π {v} = {target} :=\n{body}")
        hname[v] = (f"hv{v}", str(target))
    return kcount


def gen_final_stabilizer(nbrs, tau, base):
    # branch A: identity; branch B: tau
    idA = {v: v for v in base}
    idA[4] = 4
    stepsA, imgA = forced_steps(nbrs, idA)
    assert imgA == {v: v for v in range(N)}
    idB = {v: v for v in base}
    idB[4] = 21
    stepsB, imgB = forced_steps(nbrs, idB)
    assert imgB == {v: tau[v] for v in range(N)}, "branch B is not tau"

    lemmas = []
    kcount = 0

    # branch A lemma
    hnameA = {v: (f"h{v}", str(v)) for v in base}
    hnameA[4] = ("h4", "4")
    proofA = []
    kcount = emit_branch(stepsA, hnameA, kcount, lemmas, proofA)
    casesA = "\n".join(
        f"  · exact {hnameA[x][0]}.trans (by decide)" for x in range(N))

    # branch B lemma
    hnameB = {v: (f"h{v}", str(v)) for v in base}
    hnameB[4] = ("h4", "21")
    proofB = []
    kcount = emit_branch(stepsB, hnameB, kcount, lemmas, proofB)
    casesB = "\n".join(
        f"  · exact {hnameB[x][0]}.trans (by decide)" for x in range(N))

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.HS.Certificates.Graph

/-!
# The final stabilizer certificate

This file proves that an even degree-100 permutation that preserves the
Higman-Sims neighbour map and fixes the six base vertices `99,0,1,2,5,3`
is the identity.

The full automorphism group of the graph is `HS:2`; the pointwise
stabilizer of the base inside it has order two, generated by an odd
involution `tauOuter` (35 transpositions).  The proof therefore splits on
`π 4` (the base fixes pin `π 4 ∈ {{4, 21}}` inside the block `B0`):

* if `π 4 = 4`, forced propagation pins every vertex and `π = 1`;
* if `π 4 = 21`, forced propagation pins `π = tauOuter`, which is odd —
  contradicting evenness.

All propagation steps are Lean-checked `decide` certificates generated by
`scripts/build_hs.py`.
-/

namespace Sporadic
namespace HSCertificates
namespace FinalStabilizer

open Graph

-- The propagation step certificates unfold the 100-entry neighbour table.
set_option maxRecDepth 100000

/-- The outer involution of `Aut = HS:2` fixing the base. -/
def tauOuter : Perm100 :=
  {perm_to_formperm(tau, indent="    ")}

set_option maxRecDepth 400000 in
/-- The outer involution is odd. -/
theorem tauOuter_sign : Equiv.Perm.sign tauOuter = -1 := by
  decide

set_option maxHeartbeats 1600000 in
-- The base-pin certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The base fixes pin `π 4` to `4` or `21`. -/
private theorem pin_four :
    ∀ w : Fin 100, w ∈ nbrs 99 → w ∈ nbrs 22 → w ≠ 0 → w ≠ 1 → w ≠ 2 →
      w = 3 ∨ w = 4 ∨ w = 21 := by
  decide

{chr(10).join(lemmas)}
set_option maxHeartbeats 12800000 in
-- The hundred-step forced propagation is elaboration-heavy.
private theorem eq_one_of_fix_four (π : Perm100) (hpres : PreservesNbrs π)
    (h99 : π 99 = 99) (h0 : π 0 = 0) (h1 : π 1 = 1) (h2 : π 2 = 2)
    (h5 : π 5 = 5) (h3 : π 3 = 3) (h4 : π 4 = 4) : π = 1 := by
{chr(10).join(proofA)}
  apply Equiv.ext
  intro x
  fin_cases x
{casesA}

set_option maxHeartbeats 12800000 in
-- The hundred-step forced propagation is elaboration-heavy.
private theorem eq_tau_of_swap_four (π : Perm100) (hpres : PreservesNbrs π)
    (h99 : π 99 = 99) (h0 : π 0 = 0) (h1 : π 1 = 1) (h2 : π 2 = 2)
    (h5 : π 5 = 5) (h3 : π 3 = 3) (h4 : π 4 = 21) : π = tauOuter := by
{chr(10).join(proofB)}
  apply Equiv.ext
  intro x
  fin_cases x
{casesB}

set_option maxHeartbeats 3200000 in
-- The base-pin derivation unfolds the neighbour table.
/--
Any even degree-100 permutation that preserves the neighbour map and fixes
`99,0,1,2,5,3` is the identity. This is the ambient final-stabilizer
certificate.
-/
theorem fixed_base_preserves_nbrs_eq_one (π : Perm100)
    (hpres : PreservesNbrs π) (hsign : Equiv.Perm.sign π = 1)
    (h99 : π 99 = 99) (h0 : π 0 = 0) (h1 : π 1 = 1) (h2 : π 2 = 2)
    (h5 : π 5 = 5) (h3 : π 3 = 3) : π = 1 := by
  have hb0 : π 22 = 22 := by
    have m0 : π 22 ∈ nbrs 0 := mem_nbrs_map π hpres h0 (by decide)
    have m1 : π 22 ∈ nbrs 1 := mem_nbrs_map π hpres h1 (by decide)
    have m2 : π 22 ∈ nbrs 2 := mem_nbrs_map π hpres h2 (by decide)
    have hor := common_nbrs_012 (π 22) (mem_nbrs_symm _ _ m0)
      (mem_nbrs_symm _ _ m1) (mem_nbrs_symm _ _ m2)
    rcases hor with h | h
    · exact h
    · exact absurd h (ne_of_value π h99 (by decide))
  have hmem99 : π 4 ∈ nbrs 99 := mem_nbrs_map π hpres h99 (by decide)
  have hmem22 : π 4 ∈ nbrs 22 := mem_nbrs_map π hpres hb0 (by decide)
  have h4or := pin_four (π 4) hmem99 hmem22
    (ne_of_value π h0 (by decide)) (ne_of_value π h1 (by decide))
    (ne_of_value π h2 (by decide))
  rcases h4or with h4 | h4 | h4
  · exact absurd h4 (ne_of_value π h3 (by decide))
  · exact eq_one_of_fix_four π hpres h99 h0 h1 h2 h5 h3 h4
  · exfalso
    have htau := eq_tau_of_swap_four π hpres h99 h0 h1 h2 h5 h3 h4
    rw [htau, tauOuter_sign] at hsign
    exact absurd hsign (by decide)

end FinalStabilizer
end HSCertificates
end Sporadic
"""
    (HSDIR / "Certificates" / "FinalStabilizer.lean").write_text(text)
    return len(lemmas)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    rng = random.Random(20260709)

    hexads = parse_hexads()
    ca, cb = parse_m22_generators()
    m22a = from_cycles(ca, 22)
    m22b = from_cycles(cb, 22)

    nbrs = build_graph(hexads)

    h1 = induce(m22a, hexads)
    h2 = induce(m22b, hexads)
    for g, nm in ((h1, "h1"), (h2, "h2")):
        assert g[STAR] == STAR
        for u in range(N):
            assert {g[v] for v in nbrs[u]} == set(nbrs[g[u]]), nm
    print("induced M22 generators are graph automorphisms fixing *")
    print("h1 cycle type:", sorted((len(c) for c in cycles_of(h1)),
                                   reverse=True), "sign:", sign_of(h1))
    print("h2 cycle type:", sorted((len(c) for c in cycles_of(h2)),
                                   reverse=True), "sign:", sign_of(h2))

    # h3: an automorphism moving *
    h3 = None
    for _ in range(200):
        pre = {STAR: rng.randrange(99)}
        g = find_automorphism(nbrs, rng, prescribed=pre)
        if g is not None:
            h3 = g
            break
    assert h3 is not None, "no automorphism moving * found"
    for u in range(N):
        assert {h3[v] for v in nbrs[u]} == set(nbrs[h3[u]])
    print("h3 found: sign", sign_of(h3), "cycle type",
          sorted((len(c) for c in cycles_of(h3)), reverse=True))

    # orbit of * under <h1,h2,h3>
    orbit = {STAR}
    frontier = [STAR]
    while frontier:
        x = frontier.pop()
        for g in (h1, h2, h3, pinv(h3)):
            if g[x] not in orbit:
                orbit.add(g[x])
                frontier.append(g[x])
    assert orbit == set(range(N))
    print("orbit of * under <h1,h2,h3> is all 100 vertices"
          " => |G| >= 100 * 443520 = 44352000")

    # propagation from the 6-point base
    base = [STAR, 0, 1, 2, 5, 3]
    completions = propagate(nbrs, base)
    assert len(completions) == 2 and pid(N) in completions
    tau = next(c for c in completions if c != pid(N))
    assert sign_of(tau) == -1, "tau even: the parity kill would fail!"
    assert pmul(tau, tau) == pid(N)
    print("base-fixing completions = {id, tau}, tau odd (2^35): parity kill OK")

    # replace h3 by an even generator moving * (h3 itself may be odd, i.e.
    # in HS:2 \ HS; multiplying by the odd tau lands back in HS)
    if sign_of(h3) == -1:
        h3 = pmul(h3, tau)
    assert sign_of(h3) == 1 and h3[STAR] != STAR
    for u in range(N):
        assert {h3[v] for v in nbrs[u]} == set(nbrs[h3[u]])
    orbit = {STAR}
    frontier = [STAR]
    while frontier:
        x = frontier.pop()
        for g in (h1, h2, h3, pinv(h3)):
            if g[x] not in orbit:
                orbit.add(g[x])
                frontier.append(g[x])
    assert orbit == set(range(N))
    print("even h3 fixed: sign", sign_of(h3), "cycle type",
          sorted((len(c) for c in cycles_of(h3)), reverse=True))

    # ------------------------------------------------------------------
    # graph facts the Lean side will decide
    # ------------------------------------------------------------------
    assert set(nbrs[STAR]) == set(range(22))
    common012 = [w for w in range(N)
                 if all(p in nbrs[w] for p in (0, 1, 2))]
    assert common012 == [22, STAR], common012  # vertex 22 = hexad B0
    pts_outside_B0 = sorted(set(range(22)) - set(nbrs[22]))
    assert pts_outside_B0 == list(range(5, 21)), pts_outside_B0
    pts_inside_B0 = sorted(set(range(22)) & set(nbrs[22]) - {0, 1, 2})
    assert pts_inside_B0 == [3, 4, 21]
    assert tau[4] == 21 and all(tau[b] == b for b in base)
    print("B0-vertex pins verified: outside = {5..20}, inside \\ base = {3,4,21}")

    # ------------------------------------------------------------------
    # word tables
    # ------------------------------------------------------------------
    letters = {"a": h1, "aInv": pinv(h1), "b": h2, "bInv": pinv(h2),
               "c": h3, "cInv": pinv(h3)}

    def bfs_words(start, lset):
        words = {start: []}
        frontier = [start]
        while frontier:
            nxt = []
            for x in frontier:
                for lname in lset:
                    y = letters[lname][x]
                    if y not in words:
                        words[y] = words[x] + [lname]
                        nxt.append(y)
            frontier = nxt
        return words

    l1_words = bfs_words(STAR, ["a", "aInv", "b", "bInv", "c", "cInv"])
    assert sorted(l1_words) == list(range(N))
    print("level-1 words: max length",
          max(len(w) for w in l1_words.values()))

    hex_words = bfs_words(22, ["a", "aInv", "b", "bInv"])
    hex_words = {k: v for k, v in hex_words.items() if 22 <= k <= 98}
    assert sorted(hex_words) == list(range(22, 99))
    print("hexad-vertex words (fixing *): max length",
          max(len(w) for w in hex_words.values()))

    # verify tables in the eval convention (head applied first)
    for x, w in l1_words.items():
        p = pid(N)
        for lname in w:
            p = pmul(letters[lname], p)
        assert p[STAR] == x
    for x, w in hex_words.items():
        p = pid(N)
        for lname in w:
            p = pmul(letters[lname], p)
        assert p[22] == x and p[STAR] == STAR

    # ------------------------------------------------------------------
    # emit Lean files
    # ------------------------------------------------------------------
    (HSDIR / "Certificates").mkdir(parents=True, exist_ok=True)
    gen_permutations(h1, h2, h3)
    gen_graph(nbrs, tau)
    gen_stabilizer_chain(l1_words, hex_words, parse_m22_word_tables())
    nlem = gen_final_stabilizer(nbrs, tau, base)
    print(f"wrote generated Lean certificate files ({nlem} propagation"
          f" lemmas) under", HSDIR)


if __name__ == "__main__":
    main()

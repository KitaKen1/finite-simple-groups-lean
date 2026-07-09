#!/usr/bin/env python3
"""Construct M24 certificates from first principles, on top of the repo's M23.

Pipeline (mirroring scripts/build_m23.py one degree higher):
  1. Parse the 253 heptads of S(4,7,23) and the generators m23a, m23b, m23c
     from the M23 Lean sources (points 0..22).
  2. Extend the design to S(5,8,24) on points 0..23 (new point 23): the
     parity-extended heptad indicators span the extended binary Golay code
     [24,12,8]; its 759 weight-8 words are the octads.  The Steiner property
     (every 5-subset of a 24-set in exactly one block) is checked
     exhaustively.
  3. Find a design automorphism moving 23 by randomized backtracking (the
     fourth generator m24d).
  4. Verify the order bounds exactly as Lean will: the orbit of 23 under the
     four generators is everything (lower bound 24 * |M23|), and forced
     propagation from the 7-point base 23,22,0,1,2,5,3 pins the design
     stabilizer (upper bound 24*23*22*21*20*16*3 = 244823040).
  5. Emit certificate data for Lean:
     - the 759 octads in canonical order (253 extended heptads, then 506),
     - block-index permutation lists for the eight letters a..d, inverses,
     - the level-1 orbit table (BFS words over c, d sending 23 to x),
     - the level-2 table (powers of the 23-cycle c sending 22 to x),
     - a forced-propagation proof for the final stabilizer.

Only the *data* is trusted from this script; Lean re-verifies every claim by
kernel-checked `decide` proofs.
"""

import itertools
import random
import re
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
M22DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M22"
M23DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M23"
M24DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M24"

N = 24  # degree of M24
NEW = 23  # the added point


# ---------------------------------------------------------------------------
# Permutation helpers (a permutation is a tuple p with p[i] = image of i)
# ---------------------------------------------------------------------------

def pmul(p, q):
    """Product p*q in the Equiv.Perm convention: (p*q)(x) = p(q(x))."""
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


# ---------------------------------------------------------------------------
# Step 1: parse the M23 data from the Lean sources
# ---------------------------------------------------------------------------

def parse_heptads():
    text = (M23DIR / "Certificates" / "SteinerSystem.lean").read_text()
    m = re.search(r"def heptadList : List Block :=\s*\[(.*?)\n  \]", text, re.S)
    blocks = []
    for bm in re.finditer(r"\(\{([0-9,\s]+)\}", m.group(1)):
        pts = tuple(sorted(int(t) for t in bm.group(1).split(",")))
        assert len(pts) == 7
        blocks.append(pts)
    assert len(blocks) == 253, len(blocks)
    return blocks


def parse_m23_generators():
    text = (M23DIR / "Permutations.lean").read_text()

    def parse_def(name):
        m = re.search(rf"def {name} : Perm23 :=\n(.*?)\n\n", text, re.S)
        cycles = [[int(t) for t in cm.group(1).split(",")]
                  for cm in re.finditer(r"\(\[([0-9,\s]+)\]", m.group(1))]
        return cycles

    return parse_def("m23a"), parse_def("m23b"), parse_def("m23c")


def parse_m22_word_tables():
    """The five M22 stabilizer-chain word tables (reused at levels 3-7)."""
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


# ---------------------------------------------------------------------------
# Step 2: extend S(4,7,23) to S(5,8,24) via the extended Golay code
# ---------------------------------------------------------------------------

def extend_design(heptads):
    basis = []

    def reduce(v):
        for w in basis:
            v = min(v, v ^ w)
        return v

    for h in heptads:
        v = (1 << NEW) | sum(1 << x for x in h)  # parity-extended heptad
        v = reduce(v)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    dim = len(basis)
    print("span dimension:", dim)
    assert dim == 12, dim

    words = [0]
    for w in basis:
        words += [x ^ w for x in words]
    assert len(words) == 1 << dim
    octads = sorted(
        tuple(x for x in range(N) if v >> x & 1)
        for v in words if bin(v).count("1") == 8
    )
    assert len(octads) == 759, len(octads)

    ext = {tuple(sorted(h + (NEW,))) for h in heptads}
    assert ext <= set(octads)
    rest = sorted(set(octads) - ext)
    assert len(rest) == 506
    octads = [tuple(sorted(h + (NEW,))) for h in heptads] + rest

    # exhaustive Steiner check: every 5-subset of the 24 points is in
    # exactly one octad
    cover = {}
    for i, b in enumerate(octads):
        for q in itertools.combinations(b, 5):
            assert q not in cover, (q, i, cover[q])
            cover[q] = i
    from math import comb
    assert len(cover) == comb(24, 5) == 759 * 56
    print("S(5,8,24) verified: 759 blocks, every 5-set in exactly one block")
    return octads


# ---------------------------------------------------------------------------
# Step 3: design automorphisms by randomized backtracking
# ---------------------------------------------------------------------------

def find_automorphism(blocks, n, rng, prescribed=None):
    blockset = set(blocks)
    blocks_with = [[] for _ in range(n)]
    for b in blocks:
        for x in b:
            blocks_with[x].append(b)

    img = [-1] * n
    used = [False] * n
    if prescribed:
        for k, v in prescribed.items():
            img[k] = v
            used[v] = True

    def consistent(x):
        for b in blocks_with[x]:
            mapped = [img[y] for y in b if img[y] >= 0]
            if len(mapped) >= 4:
                found = None
                for cand in blocks_with[mapped[0]]:
                    if all(m in cand for m in mapped):
                        found = cand
                        break
                if found is None:
                    return False
        return True

    order = sorted(range(n), key=lambda x: -(img[x] >= 0))

    def dfs(pos):
        if pos == n:
            p = tuple(img)
            for b in blocks:
                if tuple(sorted(p[x] for x in b)) not in blockset:
                    return False
            return True
        x = order[pos]
        if img[x] >= 0:
            return dfs(pos + 1)
        vals = [v for v in range(n) if not used[v]]
        rng.shuffle(vals)
        for v in vals:
            img[x] = v
            used[v] = True
            if consistent(x) and dfs(pos + 1):
                return True
            img[x] = -1
            used[v] = False
        return False

    if dfs(0):
        return tuple(img)
    return None


# ---------------------------------------------------------------------------
# Step 4: forced propagation (final-stabilizer certificate + order bound)
# ---------------------------------------------------------------------------

def propagate(blocks, base, n, pin_threshold):
    """Force pi = id from pi fixing `base` and preserving the blocks.

    A block with >= pin_threshold known point images is pinned (its image is
    the unique block through the images).  Greedy with minimal pinning.
    """
    known = set(base)
    pinned = {}
    steps = []

    def pin(i):
        if i not in pinned:
            kn = tuple(x for x in blocks[i] if x in known)[:pin_threshold]
            assert len(kn) == pin_threshold
            pinned[i] = kn
            steps.append(("pin", i, kn))

    while len(known) < n:
        pinnable = [i for i, blk in enumerate(blocks)
                    if sum(1 for x in blk if x in known) >= pin_threshold]
        best = None
        for v in range(n):
            if v in known:
                continue
            for i in pinnable:
                blk = blocks[i]
                unknown = [x for x in blk if x not in known]
                if unknown == [v]:
                    cost = 0 if i in pinned else 1
                    cand = (cost, "force2",
                            (v, i, tuple(x for x in blk if x != v)))
                    if best is None or cand[0] < best[0]:
                        best = cand
            through_v = [i for i in pinnable if v in blocks[i]]
            for i1, i2 in itertools.combinations(through_v, 2):
                b1, b2 = set(blocks[i1]), set(blocks[i2])
                inter = b1 & b2
                if v not in inter:
                    continue
                others = inter - {v}
                if not others <= known:
                    continue
                cost = ((0 if i1 in pinned else 1)
                        + (0 if i2 in pinned else 1))
                cand = (cost, "force1", (v, i1, i2, tuple(sorted(others))))
                if best is None or cand[0] < best[0]:
                    best = cand
                if best[0] == 0:
                    break
            if best is not None and best[0] == 0:
                break
        if best is None:
            return None
        _, kind, payload = best
        if kind == "force1":
            v, i1, i2, excl = payload
            pin(i1)
            pin(i2)
            steps.append(("force1", v, i1, i2, excl))
        else:
            v, i, excl = payload
            pin(i)
            steps.append(("force2", v, i, excl))
        known.add(payload[0])
    return steps


# ---------------------------------------------------------------------------
# Lean code generation
# ---------------------------------------------------------------------------

HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_m24.py`.
-/
"""


def finset_lit(pts):
    return "({" + ", ".join(str(x) for x in sorted(pts)) + "} : Block)"


def wrap_list(nums, indent="    ", width=94):
    parts = [str(n) for n in nums]
    lines, cur = [], indent + "["
    for i, p in enumerate(parts):
        tok = p + ("," if i < len(parts) - 1 else "]")
        if len(cur) + len(tok) + 1 > width:
            lines.append(cur)
            cur = indent + " " + tok
        else:
            cur += (" " if cur.strip() else "") + tok
    lines.append(cur)
    return "\n".join(lines)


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


def gen_steiner_system(octads, idx_lists):
    lines = [HEADER]
    lines.append("import FiniteSimpleGroups.Sporadic.M24.GeneratedSubgroup\n")
    lines.append("""/-!
# The Steiner system S(5,8,24) certificate workspace

The 759 blocks below are the candidate octads of the large Witt design
`S(5,8,24)`: the 253 sets `heptad ∪ {23}` over the `S(4,7,23)` blocks of
the `M23` layer, followed by the 506 octads avoiding the new point `23`.
The data is generated by `scripts/build_m24.py` from the weight-8 words of
the extended binary Golay code `[24,12,8]` spanned by the parity-extended
heptads; it is not trusted: Lean checks the finite claims recorded here,
including the block-index certificates for all four generators.
-/

namespace Sporadic
namespace M24Certificates
namespace SteinerSystem

/-- A block is a finite set of points in the degree-24 action. -/
abbrev Block : Type :=
  Finset (Fin 24)

set_option maxRecDepth 100000 in
/-- Candidate `S(5,8,24)` blocks, in zero-based notation. -/
def octadList : List Block :=
  [""")
    body = ",\n".join("    " + finset_lit(b) for b in octads)
    lines.append(body)
    lines.append("""  ]

/-- The candidate blocks as a `Finset`. -/
def octads : Finset Block :=
  octadList.toFinset

set_option maxRecDepth 1000000 in
/-- The candidate block list has length 759. -/
theorem octadList_length : octadList.length = 759 := by
  decide

/-- The block with certificate index `i`.  The proof-free `getD` indexing is
deliberate: kernel-checked certificates over all 759 indices reduce with no
quadratic bound-proof terms (unlike `List.get` with a `Fin` index). -/
def octadAt (i : Fin 759) : Block :=
  octadList.getD i.1 ∅

theorem octadAt_eq_getElem (i : Fin 759) :
    octadAt i = octadList[i.1]'(by rw [octadList_length]; exact i.2) := by
  rw [octadAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [octadList_length]; exact i.2)]
  rfl

/-- Every indexed candidate block belongs to `octads`. -/
theorem octadAt_mem (i : Fin 759) : octadAt i ∈ octads := by
  rw [octads, octadAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

/-- Membership in the listed blocks gives membership in the block finset. -/
theorem mem_octads_of_mem_octadList {B : Block} (hB : B ∈ octadList) :
    B ∈ octads := by
  rw [octads]
  exact List.mem_toFinset.mpr hB

/-- Membership in the block finset comes from membership in the listed blocks. -/
theorem mem_octadList_of_mem_octads {B : Block} (hB : B ∈ octads) :
    B ∈ octadList := by
  rw [octads] at hB
  exact List.mem_toFinset.mp hB

/-- Every listed block is an indexed block. -/
theorem mem_octadList_exists_at {B : Block} (hB : B ∈ octadList) :
    ∃ i : Fin 759, B = octadAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hB
  have hn' : n < 759 := by rwa [octadList_length] at hn
  exact ⟨⟨n, hn'⟩, (octadAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- Image of a block under a degree-24 permutation. -/
def blockMap (g : Perm24) (B : Block) : Block :=
  B.image g

@[simp]
theorem blockMap_one (B : Block) : blockMap (1 : Perm24) B = B := by
  ext x
  simp [blockMap]

@[simp]
theorem blockMap_mul (g h : Perm24) (B : Block) :
    blockMap (g * h) B = blockMap g (blockMap h B) := by
  ext x
  simp [blockMap]

@[simp]
theorem blockMap_inv_self (g : Perm24) (B : Block) :
    blockMap g⁻¹ (blockMap g B) = B := by
  ext x
  simp [blockMap]

/-- A permutation preserves the candidate block set. -/
def PreservesOctads (g : Perm24) : Prop :=
  (∀ B ∈ octadList, blockMap g B ∈ octads) ∧
    (∀ B ∈ octadList, blockMap g⁻¹ B ∈ octads)
""")
    names = [("m24a", "a"), ("m24aInv", "aInv"), ("m24b", "b"),
             ("m24bInv", "bInv"), ("m24c", "c"), ("m24cInv", "cInv"),
             ("m24d", "d"), ("m24dInv", "dInv")]
    for (nm, key) in names:
        pretty = nm.replace("Inv", "⁻¹")
        lines.append(f"""
set_option maxRecDepth 100000 in
/-- A block-index permutation certificate for the action of `{pretty}`. -/
def {nm}BlockIndexList : List (Fin 759) :=
{wrap_list(idx_lists[key], indent="  ")}

/-- The block-index map induced by `{pretty}` (proof-free indexing). -/
def {nm}BlockIndex (i : Fin 759) : Fin 759 :=
  {nm}BlockIndexList.getD i.1 0
""")
    for (nm, key) in names:
        perm = nm.replace("Inv", "⁻¹")
        lines.append(f"""
set_option maxHeartbeats 40000000 in
-- The indexed 759-block equality certificate is intentionally checked by computation.
set_option maxRecDepth 4000000 in
/-- Lean verifies the block-index certificate for `{perm}`. -/
theorem {nm}_blockMapAt :
    ∀ i : Fin 759, blockMap {perm} (octadAt i) = octadAt ({nm}BlockIndex i) := by
  decide +kernel
""")
    lines.append("""
/--
If a permutation has a verified block-index certificate, then it sends every
listed block to a listed block.
-/
theorem forall_mem_blockMap_mem_of_blockMapAt (g : Perm24) (index : Fin 759 → Fin 759)
    (h : ∀ i : Fin 759, blockMap g (octadAt i) = octadAt (index i)) :
    ∀ B ∈ octadList, blockMap g B ∈ octads := by
  intro B hB
  obtain ⟨i, rfl⟩ := mem_octadList_exists_at hB
  rw [h i]
  exact octadAt_mem (index i)

/--
A permutation preserves the candidate block set once both it and its inverse
have verified block-index certificates.
-/
theorem PreservesOctads.of_blockMapAt (g : Perm24)
    (index invIndex : Fin 759 → Fin 759)
    (h : ∀ i : Fin 759, blockMap g (octadAt i) = octadAt (index i))
    (hinv : ∀ i : Fin 759, blockMap g⁻¹ (octadAt i) = octadAt (invIndex i)) :
    PreservesOctads g :=
  ⟨forall_mem_blockMap_mem_of_blockMapAt g index h,
    forall_mem_blockMap_mem_of_blockMapAt g⁻¹ invIndex hinv⟩

theorem PreservesOctads.one : PreservesOctads (1 : Perm24) := by
  constructor <;> intro B hB
  · rw [blockMap_one]
    exact mem_octads_of_mem_octadList hB
  · change blockMap (1 : Perm24) B ∈ octads
    rw [blockMap_one]
    exact mem_octads_of_mem_octadList hB

theorem PreservesOctads.mul {g h : Perm24}
    (hg : PreservesOctads g) (hh : PreservesOctads h) :
    PreservesOctads (g * h) := by
  constructor
  · intro B hB
    rw [blockMap_mul]
    have hhB : blockMap h B ∈ octads := hh.1 B hB
    exact hg.1 (blockMap h B) (mem_octadList_of_mem_octads hhB)
  · intro B hB
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, blockMap_mul]
    have hgB : blockMap g⁻¹ B ∈ octads := hg.2 B hB
    exact hh.2 (blockMap g⁻¹ B) (mem_octadList_of_mem_octads hgB)

theorem PreservesOctads.inv {g : Perm24}
    (hg : PreservesOctads g) : PreservesOctads g⁻¹ := by
  constructor
  · exact hg.2
  · exact hg.1

/-- The first generator preserves the candidate block set. -/
theorem m24a_preserves_octads : PreservesOctads m24a :=
  PreservesOctads.of_blockMapAt m24a m24aBlockIndex m24aInvBlockIndex
    m24a_blockMapAt m24aInv_blockMapAt

/-- The second generator preserves the candidate block set. -/
theorem m24b_preserves_octads : PreservesOctads m24b :=
  PreservesOctads.of_blockMapAt m24b m24bBlockIndex m24bInvBlockIndex
    m24b_blockMapAt m24bInv_blockMapAt

/-- The third generator preserves the candidate block set. -/
theorem m24c_preserves_octads : PreservesOctads m24c :=
  PreservesOctads.of_blockMapAt m24c m24cBlockIndex m24cInvBlockIndex
    m24c_blockMapAt m24cInv_blockMapAt

/-- The fourth generator preserves the candidate block set. -/
theorem m24d_preserves_octads : PreservesOctads m24d :=
  PreservesOctads.of_blockMapAt m24d m24dBlockIndex m24dInvBlockIndex
    m24d_blockMapAt m24dInv_blockMapAt

/-- Every element of the generated subgroup preserves the candidate block set. -/
theorem M24_preserves_octads (g : M24) : PreservesOctads g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesOctads x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact m24a_preserves_octads
      · exact m24b_preserves_octads
      · exact m24c_preserves_octads
      · exact m24d_preserves_octads)
    PreservesOctads.one
    (fun x y _ _ hx hy => PreservesOctads.mul hx hy)
    (fun x _ hx => PreservesOctads.inv hx)
    g.2

/-- The block `B0` through the base points `23, 22, 0, 1, 2`. -/
def blockB0 : Block :=
  ({0, 1, 2, 3, 4, 21, 22, 23} : Block)

set_option maxRecDepth 1000000 in
/-- The block at index `0` is `B0`. -/
theorem octadAt_zero : octadAt (0 : Fin 759) = blockB0 := by
  decide

set_option maxHeartbeats 40000000 in
-- The indexed 759-block uniqueness certificate is intentionally checked by computation.
set_option maxRecDepth 4000000 in
/-- `B0` is the unique listed block through `0`, `1`, `2`, `22`, and `23`. -/
theorem unique_block_01_2_22_23 :
    ∀ i : Fin 759, (0 : Fin 24) ∈ octadAt i → (1 : Fin 24) ∈ octadAt i →
      (2 : Fin 24) ∈ octadAt i → (22 : Fin 24) ∈ octadAt i →
      (23 : Fin 24) ∈ octadAt i → i = 0 := by
  decide +kernel

/-- Membership of a point in the image block, given the point's image. -/
theorem mem_blockMap (g : Perm24) {B : Block} {x : Fin 24} (hx : x ∈ B)
    {v : Fin 24} (hv : g x = v) : v ∈ blockMap g B := by
  rw [← hv]
  exact Finset.mem_image_of_mem g hx

/-- Distinct points have distinct images. -/
theorem ne_of_value (g : Perm24) {u w : Fin 24} {e : Fin 24}
    (hu : g u = e) (hne : w ≠ u) : g w ≠ e := fun h =>
  hne (g.injective (h.trans hu.symm))

/--
A block with five known point images maps to the unique indexed block
through the images.
-/
theorem blockMap_eq_of_five (g : Perm24)
    (hpres : ∀ B ∈ octadList, blockMap g B ∈ octads)
    {B B' : Block} {i₀ : Fin 759} (hBat : octadAt i₀ = B)
    {x y z w u : Fin 24}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B) (hu : u ∈ B)
    {ix iy iz iw iu : Fin 24}
    (hgx : g x = ix) (hgy : g y = iy) (hgz : g z = iz) (hgw : g w = iw)
    (hgu : g u = iu)
    {t : Fin 759}
    (huniq : ∀ i : Fin 759, ix ∈ octadAt i → iy ∈ octadAt i →
      iz ∈ octadAt i → iw ∈ octadAt i → iu ∈ octadAt i → i = t)
    (hat : octadAt t = B') :
    blockMap g B = B' := by
  have hBmem : B ∈ octadList :=
    mem_octadList_of_mem_octads (hBat ▸ octadAt_mem i₀)
  obtain ⟨i, hi⟩ := mem_octadList_exists_at
    (mem_octadList_of_mem_octads (hpres B hBmem))
  have h1 : ix ∈ octadAt i := by
    rw [← hi]
    exact mem_blockMap g hx hgx
  have h2 : iy ∈ octadAt i := by
    rw [← hi]
    exact mem_blockMap g hy hgy
  have h3 : iz ∈ octadAt i := by
    rw [← hi]
    exact mem_blockMap g hz hgz
  have h4 : iw ∈ octadAt i := by
    rw [← hi]
    exact mem_blockMap g hw hgw
  have h5 : iu ∈ octadAt i := by
    rw [← hi]
    exact mem_blockMap g hu hgu
  rw [hi, huniq i h1 h2 h3 h4 h5, hat]

/-- A member of a setwise-fixed block stays inside it. -/
theorem mem_of_blockMap_eq (g : Perm24) {B B' : Block}
    (hmap : blockMap g B = B') {w : Fin 24} (hw : w ∈ B) : g w ∈ B' := by
  rw [← hmap]
  exact Finset.mem_image_of_mem g hw

end SteinerSystem
end M24Certificates
end Sporadic
""")
    (M24DIR / "Certificates" / "SteinerSystem.lean").write_text("\n".join(lines))


def gen_stabilizer_chain(l1_words, exp_of, tables):
    def fmt_word(word):
        return "[" + ", ".join(f"Gen.{l}" for l in word) + "]"

    l1 = []
    for x in range(N):
        if x == NEW:
            continue
        l1.append(f"  | {x} => {fmt_word(l1_words[x])}")
    l1.append("  | _ => []")
    l1body = "\n".join(l1)

    def level_two_entry(x):
        k = exp_of[x]
        if k == 0:
            return None
        if k <= 11:
            if k == 1:
                return "[Gen.c]"
            return f"List.replicate {k} Gen.c"
        m = 23 - k
        if m == 1:
            return "[Gen.cInv]"
        return f"List.replicate {m} Gen.cInv"

    l2 = []
    for x in range(23):
        e = level_two_entry(x)
        if e is not None:
            l2.append(f"  | {x} => {e}")
    l2.append("  | _ => []")
    l2body = "\n".join(l2)

    def table_body(entries):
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

    level_specs = [
        # (name, table body, guards, moving point, fixed points)
        ("levelThreeWord", table_body(tables["orbitZeroWord"]),
         ["x ≠ 23", "x ≠ 22"], "0", ["23", "22"]),
        ("levelFourWord", table_body(tables["zeroStabilizerWord"]),
         ["x ≠ 23", "x ≠ 22", "x ≠ 0"], "1", ["23", "22", "0"]),
        ("levelFiveWord", table_body(tables["zeroOneStabilizerWord"]),
         ["x ≠ 23", "x ≠ 22", "x ≠ 0", "x ≠ 1"], "2", ["23", "22", "0", "1"]),
        ("levelSixWord", table_body(tables["levelFourWord"]),
         ["x ∈ blockB0ᶜ"], "5", ["23", "22", "0", "1", "2"]),
        ("levelSevenWord", table_body(tables["levelFiveWord"]),
         ["x = 3 ∨ x = 4 ∨ x = 21"], "3", ["23", "22", "0", "1", "2", "5"]),
    ]

    parts = [f"""{HEADER}import FiniteSimpleGroups.Sporadic.M24.Certificates.Words
import FiniteSimpleGroups.Sporadic.M24.Certificates.SteinerSystem

/-!
# Stabilizer-chain certificates

Verified data for the cardinality route with base `23, 22, 0, 1, 2, 5, 3`:

* the orbit of `23` has size `24` (BFS words over `m24c`, `m24d`);
* the stabilizer of `23` has orbit size `23` on `22` (powers of the
  23-cycle `m24c`);
* the next four levels have orbit sizes `22, 21, 20` and then `16` outside
  the block `B0 = {{0,1,2,3,4,21,22,23}}` (which the stabilizer of
  `23,22,0,1,2` preserves);
* the stabilizer of `23,22,0,1,2,5` moves `3` through the 3 points
  `{{3,4,21}} = B0 \\ {{0,1,2,22,23}}`;
* the stabilizer of `23,22,0,1,2,5,3` is trivial (`FinalStabilizer.lean`).

The words below level 1 are the `M23` stabilizer-chain words reused
verbatim (which below their own first level are the `M22` words): the
generators `m24a`, `m24b`, `m24c` act on `0,…,22` exactly as `m23a`,
`m23b`, `m23c` do and fix the new point `23`.

No external computation is trusted here until it is represented as data and
checked by Lean.
-/

namespace Sporadic
namespace M24Certificates
namespace StabilizerChain

open SteinerSystem

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product : 24 * 23 * 22 * 21 * 20 * 16 * 3 = 244823040 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `23` to `x`. -/
def levelOneWord (x : Fin 24) : Word :=
  match x.val with
{l1body}

/-- Second-step words: fix `23`, send `22` to `x` (powers of `m24c`). -/
def levelTwoWord (x : Fin 24) : Word :=
  match x.val with
{l2body}
"""]
    for (name, body, guards, mv, fixed) in level_specs:
        doc_fix = ",".join(fixed)
        parts.append(f"""
/-- Words fixing `{doc_fix}` and moving `{mv}`. -/
def {name} (x : Fin 24) : Word :=
  match x.val with
{body}
""")

    guard_l1 = []
    parts.append("""
set_option maxRecDepth 400000 in
/-- The first-step certificate words send `23` to every point. -/
theorem levelOneWord_maps_last_all :
    ∀ x : Fin 24, (Word.eval (levelOneWord x)) (23 : Fin 24) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words fix `23`. -/
theorem levelTwoWord_fixes_23_all :
    ∀ x : Fin 24, x ≠ 23 → (Word.eval (levelTwoWord x)) (23 : Fin 24) = 23 := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words send `22` to the requested point. -/
theorem levelTwoWord_maps_22_all :
    ∀ x : Fin 24, x ≠ 23 → (Word.eval (levelTwoWord x)) (22 : Fin 24) = x := by
  decide
""")
    for (name, _, guards, mv, fixed) in level_specs:
        gstr = " ".join(f"{g} →" for g in guards)
        binder = f"    ∀ x : Fin 24, {gstr}"
        for pt in fixed:
            parts.append(f"""
set_option maxRecDepth 400000 in
/-- The `{name}` certificate words fix `{pt}`. -/
theorem {name}_fixes_{pt}_all :
{binder}
      (Word.eval ({name} x)) ({pt} : Fin 24) = {pt} := by
  decide
""")
        parts.append(f"""
set_option maxRecDepth 400000 in
/-- The `{name}` certificate words move `{mv}` to the requested point. -/
theorem {name}_maps_{mv}_all :
{binder}
      (Word.eval ({name} x)) ({mv} : Fin 24) = x := by
  decide
""")
    parts.append("""
end StabilizerChain
end M24Certificates
end Sporadic
""")
    (M24DIR / "Certificates" / "StabilizerChain.lean").write_text("".join(parts))


def gen_final_stabilizer(octads, steps, base):
    hname = {}
    for p in base:
        hname[p] = f"h{p}"
    lemmas = []
    proof = []
    kcount = 0
    for st in steps:
        if st[0] == "pin":
            _, i, kn = st
            lit = finset_lit(octads[i])
            mems = wrap_chain(
                [f"({p} : Fin 24) ∈ octadAt j" for p in kn],
                " →", "    ∀ j : Fin 759,", "      ", tail=" →")
            lemmas.append(f"""set_option maxHeartbeats 40000000 in
-- The indexed uniqueness certificate is intentionally checked by computation.
set_option maxRecDepth 4000000 in
private theorem uniqP_{i} :
{mems}
      j = ({i} : Fin 759) := by
  decide +kernel

set_option maxRecDepth 1000000 in
private theorem atP_{i} :
    octadAt ({i} : Fin 759) = {lit} := by
  decide
""")
            args = " ".join(hname[p] for p in kn)
            head = f"  have hKP_{i} : blockMap π {lit} = {lit} :="
            if len(head) > 100:
                head = (f"  have hKP_{i} : blockMap π {lit}\n"
                        f"      = {lit} :=")
            proof.append(
                head + "\n"
                f"    blockMap_eq_of_five π hpres atP_{i} (by decide) (by decide)"
                f" (by decide) (by decide) (by decide)\n"
                f"      {args} uniqP_{i} atP_{i}")
        else:
            if st[0] == "force1":
                _, v, i1, i2, excl = st
                mem_lits = [finset_lit(octads[i1]), finset_lit(octads[i2])]
                mem_args = [f"(mem_of_blockMap_eq π hKP_{i1} (by decide))",
                            f"(mem_of_blockMap_eq π hKP_{i2} (by decide))"]
            else:
                _, v, i, excl = st
                mem_lits = [finset_lit(octads[i])]
                mem_args = [f"(mem_of_blockMap_eq π hKP_{i} (by decide))"]
            kcount += 1
            max_ne = 6 - len(mem_lits) - 1
            ne_hyps, or_excl = list(excl[:max_ne]), list(excl[max_ne:])
            hyps = [f"w ∈ {lit}" for lit in mem_lits]
            hyps += [f"w ≠ {p}" for p in ne_hyps]
            concl = " ∨ ".join([f"w = {p}" for p in or_excl] + [f"w = {v}"])
            stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 24,", "      ",
                              tail=f" → {concl} := by")
            lemmas.append(f"""private theorem stepP_{kcount} :
{stmt}
  decide
""")
            args = mem_args + [f"(ne_of_value π {hname[p]} (by decide))"
                               for p in ne_hyps]
            if not or_excl:
                body = wrap_chain(args, "", f"    stepP_{kcount} _", "      ")
                proof.append(f"  have hv{v} : π {v} = {v} :=\n{body}")
            else:
                hdef = wrap_chain(args, "",
                                  f"    have h := stepP_{kcount} (π {v})",
                                  "      ")
                expr = "h"
                for idx, p in enumerate(or_excl):
                    step = (f"{expr}.resolve_left\n"
                            f"      (ne_of_value π {hname[p]} (by decide))")
                    expr = f"({step})" if idx < len(or_excl) - 1 else step
                proof.append(
                    f"  have hv{v} : π {v} = {v} := by\n{hdef}\n"
                    f"    exact {expr}")
            hname[v] = f"hv{v}"
    cases = []
    for x in range(N):
        cases.append(f"  · exact {hname[x]}.trans (by decide)")
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.M24.Certificates.SteinerSystem

/-!
# The final stabilizer certificate

This file proves that a degree-24 permutation that preserves the candidate
`S(5,8,24)` block set and fixes the seven base points `23,22,0,1,2,5,3` is
the identity.

As for `M23` (and unlike `M22`), the automorphism group of the design is
the Mathieu group itself, so pure forced block propagation pins every
remaining point with no parity argument: a block with five known point
images maps to the unique block through the images, and each unknown point
is caught either in the intersection of two pinned blocks or as the last
unknown point of a pinned block.

All propagation steps are Lean-checked `decide` certificates generated by
`scripts/build_m24.py`.
-/

namespace Sporadic
namespace M24Certificates
namespace FinalStabilizer

open SteinerSystem

{chr(10).join(lemmas)}
/--
Any degree-24 permutation that preserves the checked blocks and fixes
`23,22,0,1,2,5,3` is the identity. This is the ambient final-stabilizer
certificate.
-/
theorem fixed_base_preserves_octads_eq_one (π : Perm24)
    (hpres : ∀ B ∈ octadList, blockMap π B ∈ octads)
    (h23 : π 23 = 23) (h22 : π 22 = 22) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h2 : π 2 = 2) (h5 : π 5 = 5) (h3 : π 3 = 3) : π = 1 := by
{chr(10).join(proof)}
  apply Equiv.ext
  intro x
  fin_cases x
{chr(10).join(cases)}

end FinalStabilizer
end M24Certificates
end Sporadic
"""
    (M24DIR / "Certificates" / "FinalStabilizer.lean").write_text(text)


# ---------------------------------------------------------------------------
# main construction
# ---------------------------------------------------------------------------

def main():
    rng = random.Random(20260708)

    heptads = parse_heptads()
    ca, cb, cc = parse_m23_generators()
    a = from_cycles(ca, N)  # embedded: act on 0..22, fix 23
    b = from_cycles(cb, N)
    c = from_cycles(cc, N)

    octads = extend_design(heptads)
    blockset = set(octads)

    for g, nm in ((a, "a"), (b, "b"), (c, "c")):
        for bl in octads:
            assert tuple(sorted(g[x] for x in bl)) in blockset, nm
    print("embedded m23 generators preserve the 759 octads")

    # a design automorphism moving 23
    d = None
    for attempt in range(2000):
        pre = {NEW: rng.randrange(23)}
        g = find_automorphism(octads, N, rng, prescribed=pre)
        if g is not None:
            d = g
            break
    assert d is not None, "no automorphism found"
    print("found automorphism d:", cycles_of(d))
    for bl in octads:
        assert tuple(sorted(d[x] for x in bl)) in blockset

    # order bounds, mirroring the Lean argument
    orbit = {NEW}
    frontier = [NEW]
    while frontier:
        x = frontier.pop()
        for g in (a, b, c, d, pinv(d)):
            if g[x] not in orbit:
                orbit.add(g[x])
                frontier.append(g[x])
    assert orbit == set(range(N)), orbit
    print("orbit of 23 under <a,b,c,d> is all 24 points"
          " => |G| >= 24*10200960 = 244823040")

    base = [NEW, 22, 0, 1, 2, 5, 3]
    steps = propagate(octads, base, N, pin_threshold=5)
    assert steps is not None, "propagation stuck; need case split"
    n_pin = sum(1 for s in steps if s[0] == "pin")
    print(f"propagation success: {len(steps)} steps ({n_pin} pinned blocks)"
          " => 7-point stabilizer of the design is trivial"
          " => |Aut| <= 244823040")

    b0 = [i for i, bl in enumerate(octads) if {23, 22, 0, 1, 2} <= set(bl)]
    assert b0 == [0], b0
    assert octads[0] == (0, 1, 2, 3, 4, 21, 22, 23), octads[0]

    # level-1 words: BFS over letters c, cInv, d, dInv from the point 23
    letters = {"c": c, "cInv": pinv(c), "d": d, "dInv": pinv(d)}
    l1_words = {NEW: []}
    frontier = [NEW]
    while frontier:
        nxt = []
        for x in frontier:
            for lname, lp in letters.items():
                y = lp[x]
                if y not in l1_words:
                    l1_words[y] = l1_words[x] + [lname]
                    nxt.append(y)
        frontier = nxt
    assert sorted(l1_words) == list(range(N))
    print("level-1 word lengths:",
          {x: len(w) for x, w in sorted(l1_words.items())})

    # verify the words in the eval convention (head applied first)
    for x, w in l1_words.items():
        p = pid(N)
        for lname in w:
            p = pmul(letters[lname], p)
        assert p[NEW] == x, (x, w)

    # level-2 exponents: c^k(22) = x
    exp_of = {}
    w = pid(N)
    for k in range(23):
        exp_of[w[22]] = k
        w = pmul(w, c)
    assert sorted(exp_of) == list(range(23))

    # block-index lists for the eight letters
    block_index = {tuple(bl): i for i, bl in enumerate(octads)}

    def idx_list(g):
        return [block_index[tuple(sorted(g[x] for x in bl))] for bl in octads]

    idx_lists = {
        "a": idx_list(a), "aInv": idx_list(pinv(a)),
        "b": idx_list(b), "bInv": idx_list(pinv(b)),
        "c": idx_list(c), "cInv": idx_list(pinv(c)),
        "d": idx_list(d), "dInv": idx_list(pinv(d)),
    }
    for key, lst in idx_lists.items():
        assert sorted(lst) == list(range(759)), key
    for i in range(759):
        assert idx_lists["aInv"][idx_lists["a"][i]] == i
        assert idx_lists["bInv"][idx_lists["b"][i]] == i
        assert idx_lists["cInv"][idx_lists["c"][i]] == i
        assert idx_lists["dInv"][idx_lists["d"][i]] == i

    (M24DIR / "Certificates").mkdir(parents=True, exist_ok=True)
    tables = parse_m22_word_tables()
    gen_steiner_system(octads, idx_lists)
    gen_stabilizer_chain(l1_words, exp_of, tables)
    gen_final_stabilizer(octads, steps, base)
    print("wrote generated Lean certificate files under", M24DIR)

    print("m24d cycles (for Permutations.lean):", cycles_of(d))


if __name__ == "__main__":
    main()

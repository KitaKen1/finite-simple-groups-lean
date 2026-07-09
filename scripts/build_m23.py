#!/usr/bin/env python3
"""Construct M23 certificates from first principles, reusing the repo's M22.

Pipeline:
  1. Parse the 77 hexads of S(3,6,22) and the generators m22a, m22b from the
     M22 Lean sources (points 0..21).
  2. Extend the design to S(4,7,23) on points 0..22 (new point 22):
     blocks through 22 are hexad ∪ {22}; the 176 blocks avoiding 22 are the
     7-subsets of {0..21} none of whose 4-subsets lies in a hexad.  The
     Steiner property (every 4-subset of a 23-set in exactly one block) is
     checked exhaustively.
  3. Find a design automorphism that is a 23-cycle by randomized backtracking
     (this will be the third generator m23c).
  4. Verify with a self-contained Schreier-Sims that
     <embed(m22a), embed(m22b), m23c> has order 10200960.
  5. Emit certificate data for Lean:
     - the 253 heptads in canonical order (77 extended hexads, then 176),
     - block-index permutation lists for a, a^-1, b, b^-1, c, c^-1,
     - the level-1 orbit table (powers of c sending 22 to x),
     - a forced-propagation proof that a heptad-preserving permutation
       fixing the base 22,0,1,2,5,3 is the identity,
     - the Sylow-23 certificate data (a*c*a^-1 is not a power of c).

Only the *data* is trusted from this script; Lean re-verifies every claim by
kernel-checked `decide` proofs.
"""

import itertools
import random
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
M22DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M22"

N = 23  # degree of M23
NEW = 22  # the added point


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


def cycle_type(p):
    n = len(p)
    seen = [False] * n
    out = []
    for i in range(n):
        if not seen[i]:
            j, ln = i, 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                ln += 1
            out.append(ln)
    return sorted(out, reverse=True)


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


def order_of(p):
    from math import lcm
    o = 1
    for c in cycle_type(p):
        o = lcm(o, c)
    return o


# ---------------------------------------------------------------------------
# Step 1: parse the M22 data from the Lean sources
# ---------------------------------------------------------------------------

def parse_hexads():
    text = (M22DIR / "Certificates" / "SteinerSystem.lean").read_text()
    m = re.search(r"def wittBlockList : List Block :=\s*\[(.*?)\]\s*/--",
                  text, re.S)
    body = m.group(1)
    blocks = []
    for bm in re.finditer(r"\(\{([0-9,\s]+)\}", body):
        pts = tuple(sorted(int(t) for t in bm.group(1).split(",")))
        assert len(pts) == 6
        blocks.append(pts)
    assert len(blocks) == 77, len(blocks)
    return blocks


def parse_m22_generators():
    text = (M22DIR / "Permutations.lean").read_text()

    def parse_def(name):
        m = re.search(rf"def {name} : Perm22 :=\n(.*?)\n\n", text, re.S)
        cycles = [[int(t) for t in cm.group(1).split(",")]
                  for cm in re.finditer(r"\(\[([0-9,\s]+)\]", m.group(1))]
        return cycles

    return parse_def("m22a"), parse_def("m22b")


# ---------------------------------------------------------------------------
# Step 2: extend S(3,6,22) to S(4,7,23)
# ---------------------------------------------------------------------------

def extend_design(hexads):
    """Extend via the binary code spanned by the extended-hexad indicators.

    The span of the 77 vectors chi(hexad ∪ {22}) in F_2^23 is (a relabeled
    copy of) the perfect binary Golay code [23,12,7]; its 253 weight-7 words
    are the heptads of S(4,7,23).
    """
    basis = []

    def reduce(v):
        for w in basis:
            v = min(v, v ^ w)
        return v

    for h in hexads:
        v = (1 << NEW) | sum(1 << x for x in h)
        v = reduce(v)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    dim = len(basis)
    print("span dimension:", dim)
    assert dim == 11, dim

    # The 77 extended hexads span an index-2 subcode of the Golay code.
    # Complete it: find a 7-set of {0..21} whose every 4-subset avoids the
    # hexads and whose coset keeps the minimum weight at 7.
    covered4 = set()
    for h in hexads:
        for q in itertools.combinations(h, 4):
            covered4.add(q)
    span_words = [0]
    for w in basis:
        span_words += [x ^ w for x in span_words]
    assert len(span_words) == 1 << 11
    completion = None
    for bset in itertools.combinations(range(22), 7):
        if any(q in covered4 for q in itertools.combinations(bset, 4)):
            continue
        v = sum(1 << x for x in bset)
        if reduce(v) == 0:
            continue  # already in the span
        if all(bin(x ^ v).count("1") >= 7 for x in span_words if x ^ v):
            completion = v
            break
    assert completion is not None, "no completion vector found"
    print("completion heptad:",
          [x for x in range(N) if completion >> x & 1])
    basis.append(reduce(completion))
    basis.sort(reverse=True)
    dim = 12

    # enumerate all codewords, keep weight-7 supports
    words = [0]
    for w in basis:
        words += [x ^ w for x in words]
    assert len(words) == 1 << dim
    heptads = sorted(
        tuple(x for x in range(N) if v >> x & 1)
        for v in words if bin(v).count("1") == 7
    )
    assert len(heptads) == 253, len(heptads)

    ext = {tuple(sorted(h + (NEW,))) for h in hexads}
    assert ext <= set(heptads)
    # canonical order: the 77 extended hexads in repo order, then the rest
    rest = sorted(set(heptads) - ext)
    assert len(rest) == 176
    heptads = [tuple(sorted(h + (NEW,))) for h in hexads] + rest

    # exhaustive Steiner check: every 4-subset of the 23 points is in
    # exactly one heptad
    cover = {}
    for i, b in enumerate(heptads):
        for q in itertools.combinations(b, 4):
            assert q not in cover, (q, i, cover[q])
            cover[q] = i
    from math import comb
    assert len(cover) == comb(23, 4) == 253 * 35
    print("S(4,7,23) verified: 253 blocks, every 4-set in exactly one block")
    return heptads


# ---------------------------------------------------------------------------
# Step 3: design automorphisms by randomized backtracking
# ---------------------------------------------------------------------------

def find_automorphism(heptads, rng, prescribed=None):
    """Find a permutation of 0..22 preserving the heptad set.

    prescribed: optional dict {point: image} to force a partial map.
    Returns a tuple permutation or None.
    """
    blockset = set(heptads)
    blocks_with = [[] for _ in range(N)]
    for b in heptads:
        for x in b:
            blocks_with[x].append(b)

    img = [-1] * N
    used = [False] * N
    if prescribed:
        for k, v in prescribed.items():
            img[k] = v
            used[v] = True

    # completion map: for each block, how many points are mapped
    def consistent(x):
        # check all blocks through x with >= 4 mapped points map into a block
        for b in blocks_with[x]:
            mapped = [img[y] for y in b if img[y] >= 0]
            if len(mapped) >= 4:
                # the images of any 4 mapped points determine a unique block;
                # all mapped images must lie in a common block
                q = tuple(sorted(mapped[:4]))
                found = None
                for cand in blocks_with[mapped[0]]:
                    if all(m in cand for m in mapped):
                        found = cand
                        break
                if found is None:
                    return False
        return True

    order = sorted(range(N), key=lambda x: -(img[x] >= 0))

    def dfs(pos):
        if pos == N:
            # full permutation: verify block preservation exactly
            p = tuple(img)
            for b in heptads:
                if tuple(sorted(p[x] for x in b)) not in blockset:
                    return False
            return True
        x = order[pos]
        if img[x] >= 0:
            return dfs(pos + 1)
        vals = [v for v in range(N) if not used[v]]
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
#
# A permutation pi that preserves the 253 heptads and fixes the base points
# 22,0,1,2,5,3 is forced to be the identity by pure block propagation:
#   - a block with >= 4 known point images maps to the unique block through
#     the images ("pinned block");
#   - TYPE-1: if v lies in two pinned blocks whose intersection is
#     {p, q, v} with p, q known (or just {v}), then pi v is forced;
#   - TYPE-2: if a pinned block has 6 known points, the 7th is forced.
# The recorded steps become the Lean proof.  Success of the propagation also
# bounds |Aut(S(4,7,23))| <= 23*22*21*20*16*3 = 10200960 via the chain.
# ---------------------------------------------------------------------------

def propagate(heptads, base):
    """Force pi = id from pi fixing `base` and preserving the heptads.

    Greedy with minimal pinning: each forcing step may pin at most the
    blocks it needs; already-pinned blocks are reused for free.

    Returns the list of proof steps, or None if stuck.
    Steps:
      ("pin", block_index, four_known_points)     -- pin block setwise
      ("force1", v, bidx1, bidx2, excl)           -- two-block step
      ("force2", v, bidx, excl)                   -- six-exclusion step
    """
    known = set(base)
    pinned = {}  # block index -> four known points used to pin it
    steps = []

    def pin(i):
        if i not in pinned:
            kn = tuple(x for x in heptads[i] if x in known)[:4]
            assert len(kn) == 4
            pinned[i] = kn
            steps.append(("pin", i, kn))

    while len(known) < N:
        pinnable = [i for i, blk in enumerate(heptads)
                    if sum(1 for x in blk if x in known) >= 4]
        best = None  # (cost, kind, payload)
        for v in range(N):
            if v in known:
                continue
            # TYPE-2 candidates: pinnable block with exactly one unknown = v
            for i in pinnable:
                blk = heptads[i]
                unknown = [x for x in blk if x not in known]
                if unknown == [v]:
                    cost = 0 if i in pinned else 1
                    cand = (cost, "force2", (v, i,
                            tuple(x for x in blk if x != v)))
                    if best is None or cand[0] < best[0]:
                        best = cand
            # TYPE-1 candidates: two pinnable blocks meeting in known+{v}
            through_v = [i for i in pinnable if v in heptads[i]]
            for i1, i2 in itertools.combinations(through_v, 2):
                b1, b2 = set(heptads[i1]), set(heptads[i2])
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
high reasoning).  Certificate data generated by `scripts/build_m23.py`.
-/
"""

M23DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "M23"


def finset_lit(pts):
    return "({" + ", ".join(str(x) for x in sorted(pts)) + "} : Block)"


def wrap_list(nums, indent="    ", width=94):
    """Format a long list of numerals over several lines."""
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


def parse_m22_word_tables():
    """Extract the five stabilizer-chain word tables from the M22 sources."""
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


def gen_steiner_system(heptads, idx_lists):
    lines = [HEADER]
    lines.append("import FiniteSimpleGroups.Sporadic.M23.GeneratedSubgroup\n")
    lines.append("""/-!
# The Steiner system S(4,7,23) certificate workspace

The 253 blocks below are the candidate heptads of the Witt design
`S(4,7,23)`: the 77 sets `hexad ∪ {22}` over the `S(3,6,22)` blocks of the
`M22` layer, followed by the 176 heptads avoiding the new point `22`.  The
data is generated by `scripts/build_m23.py` from the weight-7 words of the
binary Golay code `[23,12,7]` spanned by the extended hexads; it is not
trusted: Lean checks the finite claims recorded here, including the
block-index certificates for all three generators.
-/

namespace Sporadic
namespace M23Certificates
namespace SteinerSystem

/-- A block is a finite set of points in the degree-23 action. -/
abbrev Block : Type :=
  Finset (Fin 23)

/-- Candidate `S(4,7,23)` blocks, in zero-based notation. -/
def heptadList : List Block :=
  [""")
    body = ",\n".join("    " + finset_lit(b) for b in heptads)
    lines.append(body)
    lines.append("""  ]

/-- The candidate blocks as a `Finset`. -/
def heptads : Finset Block :=
  heptadList.toFinset

set_option maxRecDepth 400000 in
/-- The candidate block list has length 253. -/
theorem heptadList_length : heptadList.length = 253 := by
  decide

/-- The block with certificate index `i`. -/
def heptadAt (i : Fin 253) : Block :=
  heptadList.get ⟨i.1, by rw [heptadList_length]; exact i.2⟩

/-- Every indexed candidate block belongs to `heptads`. -/
theorem heptadAt_mem (i : Fin 253) : heptadAt i ∈ heptads := by
  rw [heptads]
  exact List.mem_toFinset.mpr (List.get_mem heptadList _)

/-- Membership in the listed blocks gives membership in the block finset. -/
theorem mem_heptads_of_mem_heptadList {B : Block} (hB : B ∈ heptadList) :
    B ∈ heptads := by
  rw [heptads]
  exact List.mem_toFinset.mpr hB

/-- Membership in the block finset comes from membership in the listed blocks. -/
theorem mem_heptadList_of_mem_heptads {B : Block} (hB : B ∈ heptads) :
    B ∈ heptadList := by
  rw [heptads] at hB
  exact List.mem_toFinset.mp hB

/-- Any member of `heptadList` is one of the indexed candidate blocks. -/
theorem exists_heptadAt_eq_get (i : Fin heptadList.length) :
    ∃ j : Fin 253, heptadList.get i = heptadAt j := by
  let j : Fin 253 := ⟨i.1, by simpa [heptadList_length] using i.2⟩
  refine ⟨j, ?_⟩
  unfold heptadAt
  congr

/-- Image of a block under a degree-23 permutation. -/
def blockMap (g : Perm23) (B : Block) : Block :=
  B.image g

@[simp]
theorem blockMap_one (B : Block) : blockMap (1 : Perm23) B = B := by
  ext x
  simp [blockMap]

@[simp]
theorem blockMap_mul (g h : Perm23) (B : Block) :
    blockMap (g * h) B = blockMap g (blockMap h B) := by
  ext x
  simp [blockMap]

@[simp]
theorem blockMap_inv_self (g : Perm23) (B : Block) :
    blockMap g⁻¹ (blockMap g B) = B := by
  ext x
  simp [blockMap]

/-- A permutation preserves the candidate block set. -/
def PreservesHeptads (g : Perm23) : Prop :=
  (∀ B ∈ heptadList, blockMap g B ∈ heptads) ∧
    (∀ B ∈ heptadList, blockMap g⁻¹ B ∈ heptads)
""")
    names = [("m23a", "a"), ("m23aInv", "aInv"), ("m23b", "b"),
             ("m23bInv", "bInv"), ("m23c", "c"), ("m23cInv", "cInv")]
    for (nm, key) in names:
        lines.append(f"""
/-- A block-index permutation certificate for the action of `{nm.replace("Inv", "⁻¹")}`. -/
def {nm}BlockIndexList : List (Fin 253) :=
{wrap_list(idx_lists[key], indent="  ")}

set_option maxRecDepth 40000 in
theorem {nm}BlockIndexList_length : {nm}BlockIndexList.length = 253 := by
  decide

/-- The block-index map induced by `{nm.replace("Inv", "⁻¹")}`. -/
def {nm}BlockIndex (i : Fin 253) : Fin 253 :=
  {nm}BlockIndexList.get ⟨i.1, by rw [{nm}BlockIndexList_length]; exact i.2⟩
""")
    for (nm, key) in names:
        perm = {"m23a": "m23a", "m23aInv": "m23a⁻¹", "m23b": "m23b",
                "m23bInv": "m23b⁻¹", "m23c": "m23c", "m23cInv": "m23c⁻¹"}[nm]
        lines.append(f"""
set_option maxHeartbeats 12800000 in
-- The indexed 253-block equality certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Lean verifies the block-index certificate for `{perm}`. -/
theorem {nm}_blockMapAt :
    ∀ i : Fin 253, blockMap {perm} (heptadAt i) = heptadAt ({nm}BlockIndex i) := by
  decide +kernel
""")
    lines.append("""
/--
If a permutation has a verified block-index certificate, then it sends every
listed block to a listed block.
-/
theorem forall_mem_blockMap_mem_of_blockMapAt (g : Perm23) (index : Fin 253 → Fin 253)
    (h : ∀ i : Fin 253, blockMap g (heptadAt i) = heptadAt (index i)) :
    ∀ B ∈ heptadList, blockMap g B ∈ heptads := by
  rw [List.forall_mem_iff_get]
  intro i
  obtain ⟨j, hget⟩ := exists_heptadAt_eq_get i
  rw [hget, h]
  exact heptadAt_mem (index j)

/--
A permutation preserves the candidate block set once both it and its inverse
have verified block-index certificates.
-/
theorem PreservesHeptads.of_blockMapAt (g : Perm23)
    (index invIndex : Fin 253 → Fin 253)
    (h : ∀ i : Fin 253, blockMap g (heptadAt i) = heptadAt (index i))
    (hinv : ∀ i : Fin 253, blockMap g⁻¹ (heptadAt i) = heptadAt (invIndex i)) :
    PreservesHeptads g :=
  ⟨forall_mem_blockMap_mem_of_blockMapAt g index h,
    forall_mem_blockMap_mem_of_blockMapAt g⁻¹ invIndex hinv⟩

theorem PreservesHeptads.one : PreservesHeptads (1 : Perm23) := by
  constructor <;> intro B hB
  · rw [blockMap_one]
    exact mem_heptads_of_mem_heptadList hB
  · change blockMap (1 : Perm23) B ∈ heptads
    rw [blockMap_one]
    exact mem_heptads_of_mem_heptadList hB

theorem PreservesHeptads.mul {g h : Perm23}
    (hg : PreservesHeptads g) (hh : PreservesHeptads h) :
    PreservesHeptads (g * h) := by
  constructor
  · intro B hB
    rw [blockMap_mul]
    have hhB : blockMap h B ∈ heptads := hh.1 B hB
    exact hg.1 (blockMap h B) (mem_heptadList_of_mem_heptads hhB)
  · intro B hB
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, blockMap_mul]
    have hgB : blockMap g⁻¹ B ∈ heptads := hg.2 B hB
    exact hh.2 (blockMap g⁻¹ B) (mem_heptadList_of_mem_heptads hgB)

theorem PreservesHeptads.inv {g : Perm23}
    (hg : PreservesHeptads g) : PreservesHeptads g⁻¹ := by
  constructor
  · exact hg.2
  · exact hg.1

/-- The first generator preserves the candidate block set. -/
theorem m23a_preserves_heptads : PreservesHeptads m23a :=
  PreservesHeptads.of_blockMapAt m23a m23aBlockIndex m23aInvBlockIndex
    m23a_blockMapAt m23aInv_blockMapAt

/-- The second generator preserves the candidate block set. -/
theorem m23b_preserves_heptads : PreservesHeptads m23b :=
  PreservesHeptads.of_blockMapAt m23b m23bBlockIndex m23bInvBlockIndex
    m23b_blockMapAt m23bInv_blockMapAt

/-- The third generator preserves the candidate block set. -/
theorem m23c_preserves_heptads : PreservesHeptads m23c :=
  PreservesHeptads.of_blockMapAt m23c m23cBlockIndex m23cInvBlockIndex
    m23c_blockMapAt m23cInv_blockMapAt

/-- Every element of the generated subgroup preserves the candidate block set. -/
theorem M23_preserves_heptads (g : M23) : PreservesHeptads g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesHeptads x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact m23a_preserves_heptads
      · exact m23b_preserves_heptads
      · exact m23c_preserves_heptads)
    PreservesHeptads.one
    (fun x y _ _ hx hy => PreservesHeptads.mul hx hy)
    (fun x _ hx => PreservesHeptads.inv hx)
    g.2

/-- The block `B0` through the base points `22, 0, 1, 2`. -/
def blockB0 : Block :=
  ({0, 1, 2, 3, 4, 21, 22} : Block)

set_option maxRecDepth 400000 in
/-- The block at index `0` is `B0`. -/
theorem heptadAt_zero : heptadAt (0 : Fin 253) = blockB0 := by
  decide

set_option maxHeartbeats 6400000 in
-- The indexed 253-block uniqueness certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- `B0` is the unique listed block through `0`, `1`, `2`, and `22`, by index. -/
theorem unique_block_01222 :
    ∀ i : Fin 253, (0 : Fin 23) ∈ heptadAt i → (1 : Fin 23) ∈ heptadAt i →
      (2 : Fin 23) ∈ heptadAt i → (22 : Fin 23) ∈ heptadAt i → i = 0 := by
  decide +kernel

/-- Every listed block is an indexed block. -/
theorem mem_heptadList_exists_at {B : Block} (hB : B ∈ heptadList) :
    ∃ i : Fin 253, B = heptadAt i := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hB
  obtain ⟨j, hj⟩ := exists_heptadAt_eq_get n
  exact ⟨j, by rw [← hn, hj]⟩

/-- Membership of a point in the image block, given the point's image. -/
theorem mem_blockMap (g : Perm23) {B : Block} {x : Fin 23} (hx : x ∈ B)
    {v : Fin 23} (hv : g x = v) : v ∈ blockMap g B := by
  rw [← hv]
  exact Finset.mem_image_of_mem g hx

/-- Distinct points have distinct images. -/
theorem ne_of_value (g : Perm23) {u w : Fin 23} {e : Fin 23}
    (hu : g u = e) (hne : w ≠ u) : g w ≠ e := fun h =>
  hne (g.injective (h.trans hu.symm))

/--
A block with four known point images maps to the unique indexed block
through the images.
-/
theorem blockMap_eq_of_four (g : Perm23)
    (hpres : ∀ B ∈ heptadList, blockMap g B ∈ heptads)
    {B B' : Block} {i₀ : Fin 253} (hBat : heptadAt i₀ = B)
    {x y z w : Fin 23} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    {ix iy iz iw : Fin 23}
    (hgx : g x = ix) (hgy : g y = iy) (hgz : g z = iz) (hgw : g w = iw)
    {t : Fin 253}
    (huniq : ∀ i : Fin 253, ix ∈ heptadAt i → iy ∈ heptadAt i →
      iz ∈ heptadAt i → iw ∈ heptadAt i → i = t)
    (hat : heptadAt t = B') :
    blockMap g B = B' := by
  have hBmem : B ∈ heptadList :=
    mem_heptadList_of_mem_heptads (hBat ▸ heptadAt_mem i₀)
  obtain ⟨i, hi⟩ := mem_heptadList_exists_at
    (mem_heptadList_of_mem_heptads (hpres B hBmem))
  have h1 : ix ∈ heptadAt i := by
    rw [← hi]
    exact mem_blockMap g hx hgx
  have h2 : iy ∈ heptadAt i := by
    rw [← hi]
    exact mem_blockMap g hy hgy
  have h3 : iz ∈ heptadAt i := by
    rw [← hi]
    exact mem_blockMap g hz hgz
  have h4 : iw ∈ heptadAt i := by
    rw [← hi]
    exact mem_blockMap g hw hgw
  rw [hi, huniq i h1 h2 h3 h4, hat]

/-- A member of a setwise-fixed block stays inside it. -/
theorem mem_of_blockMap_eq (g : Perm23) {B B' : Block}
    (hmap : blockMap g B = B') {w : Fin 23} (hw : w ∈ B) : g w ∈ B' := by
  rw [← hmap]
  exact Finset.mem_image_of_mem g hw

end SteinerSystem
end M23Certificates
end Sporadic
""")
    (M23DIR / "Certificates" / "SteinerSystem.lean").write_text("\n".join(lines))


def gen_stabilizer_chain(exp_of, tables):
    def level_one_entry(x):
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

    l1 = []
    for x in range(23):
        e = level_one_entry(x)
        if e is not None:
            l1.append(f"  | {x} => {e}")
    l1.append("  | _ => []")
    l1body = "\n".join(l1)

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

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.M23.Certificates.Words
import FiniteSimpleGroups.Sporadic.M23.Certificates.SteinerSystem

/-!
# Stabilizer-chain certificates

Verified data for the cardinality route with base `22, 0, 1, 2, 5, 3`:

* the orbit of `22` has size `23` (powers of the 23-cycle `m23c`);
* the stabilizer of `22` has orbit size `22` on `0`;
* the stabilizer of `22,0` has orbit size `21` on `1`;
* the stabilizer of `22,0,1` has orbit size `20` on `2`;
* the stabilizer of `22,0,1,2` moves `5` through the 16 points outside the
  block `B0 = {{0,1,2,3,4,21,22}}` (which it preserves);
* the stabilizer of `22,0,1,2,5` moves `3` through the 3 points
  `{{3,4,21}} = B0 \\ {{0,1,2,22}}`;
* the stabilizer of `22,0,1,2,5,3` is trivial (`FinalStabilizer.lean`).

The words for the levels below the first are the `M22` stabilizer-chain
words, reused verbatim: the generators `m23a`, `m23b` act on `0,…,21`
exactly as `m22a`, `m22b` do and fix the new point `22`.

No external computation is trusted here until it is represented as data and
checked by Lean.
-/

namespace Sporadic
namespace M23Certificates
namespace StabilizerChain

open SteinerSystem

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product : 23 * 22 * 21 * 20 * 16 * 3 = 10200960 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `22` to `x` (powers of `m23c`). -/
def levelOneWord (x : Fin 23) : Word :=
  match x.val with
{l1body}

/-- Second-step words: fix `22`, send `0` to `x` (the `M22` first-step words). -/
def levelTwoWord (x : Fin 23) : Word :=
  match x.val with
{table_body(tables["orbitZeroWord"])}

/-- Third-step words: fix `22,0`, send `1` to `x` (the `M22` second-step words). -/
def levelThreeWord (x : Fin 23) : Word :=
  match x.val with
{table_body(tables["zeroStabilizerWord"])}

/-- Fourth-step words: fix `22,0,1`, send `2` to `x` (the `M22` third-step words). -/
def levelFourWord (x : Fin 23) : Word :=
  match x.val with
{table_body(tables["zeroOneStabilizerWord"])}

/-- Fifth-step words: fix `22,0,1,2`, send `5` to `x` outside `B0`
(the `M22` fourth-step words). -/
def levelFiveWord (x : Fin 23) : Word :=
  match x.val with
{table_body(tables["levelFourWord"])}

/-- Sixth-step words: fix `22,0,1,2,5`, send `3` to `x` in `B0 \\ {{0,1,2,22}}`
(the `M22` fifth-step words). -/
def levelSixWord (x : Fin 23) : Word :=
  match x.val with
{table_body(tables["levelFiveWord"])}

set_option maxRecDepth 400000 in
/-- The first-step certificate words send `22` to every point. -/
theorem levelOneWord_maps_last_all :
    ∀ x : Fin 23, (Word.eval (levelOneWord x)) (22 : Fin 23) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words fix `22`. -/
theorem levelTwoWord_fixes_last_all :
    ∀ x : Fin 23, x ≠ 22 → (Word.eval (levelTwoWord x)) (22 : Fin 23) = 22 := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words send `0` to the requested point. -/
theorem levelTwoWord_maps_zero_all :
    ∀ x : Fin 23, x ≠ 22 → (Word.eval (levelTwoWord x)) (0 : Fin 23) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `22`. -/
theorem levelThreeWord_fixes_last_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (22 : Fin 23) = 22 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `0`. -/
theorem levelThreeWord_fixes_zero_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (0 : Fin 23) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words send `1` to the requested point. -/
theorem levelThreeWord_maps_one_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (1 : Fin 23) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The fourth-step certificate words fix `22`. -/
theorem levelFourWord_fixes_last_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 → x ≠ 1 →
      (Word.eval (levelFourWord x)) (22 : Fin 23) = 22 := by
  decide

set_option maxRecDepth 400000 in
/-- The fourth-step certificate words fix `0`. -/
theorem levelFourWord_fixes_zero_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 → x ≠ 1 →
      (Word.eval (levelFourWord x)) (0 : Fin 23) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The fourth-step certificate words fix `1`. -/
theorem levelFourWord_fixes_one_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 → x ≠ 1 →
      (Word.eval (levelFourWord x)) (1 : Fin 23) = 1 := by
  decide

set_option maxRecDepth 400000 in
/-- The fourth-step certificate words send `2` to the requested point. -/
theorem levelFourWord_maps_two_all :
    ∀ x : Fin 23, x ≠ 22 → x ≠ 0 → x ≠ 1 →
      (Word.eval (levelFourWord x)) (2 : Fin 23) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The fifth-step certificate words fix `22`. -/
theorem levelFiveWord_fixes_last_all :
    ∀ x : Fin 23, x ∈ blockB0ᶜ →
      (Word.eval (levelFiveWord x)) (22 : Fin 23) = 22 := by
  decide

set_option maxRecDepth 400000 in
/-- The fifth-step certificate words fix `0`. -/
theorem levelFiveWord_fixes_zero_all :
    ∀ x : Fin 23, x ∈ blockB0ᶜ →
      (Word.eval (levelFiveWord x)) (0 : Fin 23) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The fifth-step certificate words fix `1`. -/
theorem levelFiveWord_fixes_one_all :
    ∀ x : Fin 23, x ∈ blockB0ᶜ →
      (Word.eval (levelFiveWord x)) (1 : Fin 23) = 1 := by
  decide

set_option maxRecDepth 400000 in
/-- The fifth-step certificate words fix `2`. -/
theorem levelFiveWord_fixes_two_all :
    ∀ x : Fin 23, x ∈ blockB0ᶜ →
      (Word.eval (levelFiveWord x)) (2 : Fin 23) = 2 := by
  decide

set_option maxRecDepth 400000 in
/-- The fifth-step certificate words send `5` to the requested point. -/
theorem levelFiveWord_maps_five_all :
    ∀ x : Fin 23, x ∈ blockB0ᶜ →
      (Word.eval (levelFiveWord x)) (5 : Fin 23) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words fix `22`. -/
theorem levelSixWord_fixes_last_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (22 : Fin 23) = 22 := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words fix `0`. -/
theorem levelSixWord_fixes_zero_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (0 : Fin 23) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words fix `1`. -/
theorem levelSixWord_fixes_one_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (1 : Fin 23) = 1 := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words fix `2`. -/
theorem levelSixWord_fixes_two_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (2 : Fin 23) = 2 := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words fix `5`. -/
theorem levelSixWord_fixes_five_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (5 : Fin 23) = 5 := by
  decide

set_option maxRecDepth 400000 in
/-- The sixth-step certificate words send `3` to the requested point. -/
theorem levelSixWord_maps_three_all :
    ∀ x : Fin 23, x = 3 ∨ x = 4 ∨ x = 21 →
      (Word.eval (levelSixWord x)) (3 : Fin 23) = x := by
  decide

end StabilizerChain
end M23Certificates
end Sporadic
"""
    (M23DIR / "Certificates" / "StabilizerChain.lean").write_text(text)


def wrap_chain(tokens, sep, first_indent, cont_indent, tail="", width=96):
    """Join tokens with `sep`, wrapping onto continuation lines."""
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


def gen_final_stabilizer(heptads, steps, base):
    """Emit the forced-propagation proof that the base stabilizer is trivial."""
    hname = {}
    for p in base:
        hname[p] = f"h{p}"
    lemmas = []
    proof = []
    forced = []
    kcount = 0
    for st in steps:
        if st[0] == "pin":
            _, i, kn = st
            blk = heptads[i]
            lit = finset_lit(blk)
            mems = wrap_chain(
                [f"({p} : Fin 23) ∈ heptadAt j" for p in kn],
                " →", "    ∀ j : Fin 253,", "      ", tail=" →")
            lemmas.append(f"""set_option maxHeartbeats 6400000 in
-- The indexed uniqueness certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
private theorem uniqP_{i} :
{mems}
      j = ({i} : Fin 253) := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem atP_{i} :
    heptadAt ({i} : Fin 253) = {lit} := by
  decide
""")
            args = " ".join(hname[p] for p in kn)
            head = f"  have hKP_{i} : blockMap π {lit} = {lit} :="
            if len(head) > 100:
                head = (f"  have hKP_{i} : blockMap π {lit}\n"
                        f"      = {lit} :=")
            proof.append(
                head + "\n"
                f"    blockMap_eq_of_four π hpres atP_{i} (by decide) (by decide)"
                f" (by decide) (by decide)\n"
                f"      {args} uniqP_{i} atP_{i}")
        else:
            if st[0] == "force1":
                _, v, i1, i2, excl = st
                mem_lits = [finset_lit(heptads[i1]), finset_lit(heptads[i2])]
                mem_args = [f"(mem_of_blockMap_eq π hKP_{i1} (by decide))",
                            f"(mem_of_blockMap_eq π hKP_{i2} (by decide))"]
            else:
                _, v, i, excl = st
                mem_lits = [finset_lit(heptads[i])]
                mem_args = [f"(mem_of_blockMap_eq π hKP_{i} (by decide))"]
            kcount += 1
            # `decide` can synthesize `Decidable` for at most six nested
            # hypotheses; overflow exclusions move into a disjunction that
            # the caller resolves with `Or.resolve_left`.
            max_ne = 6 - len(mem_lits) - 1
            ne_hyps, or_excl = list(excl[:max_ne]), list(excl[max_ne:])
            hyps = [f"w ∈ {lit}" for lit in mem_lits]
            hyps += [f"w ≠ {p}" for p in ne_hyps]
            concl = " ∨ ".join([f"w = {p}" for p in or_excl] + [f"w = {v}"])
            stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 23,", "      ",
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
            forced.append(v)
    cases = []
    for x in range(N):
        cases.append(f"  · exact {hname[x]}.trans (by decide)")
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.M23.Certificates.SteinerSystem

/-!
# The final stabilizer certificate

This file proves that a degree-23 permutation that preserves the candidate
`S(4,7,23)` block set and fixes the six base points `22,0,1,2,5,3` is the
identity.

Unlike the `M22` case (whose design has the outer automorphism group
`M22:2`), the automorphism group of `S(4,7,23)` is `M23` itself, so pure
forced block propagation pins every remaining point with no parity argument:
a block with four known point images maps to the unique block through the
images, and each unknown point is caught either in the intersection of two
pinned blocks or as the last unknown point of a pinned block.

All propagation steps are Lean-checked `decide` certificates generated by
`scripts/build_m23.py`.
-/

namespace Sporadic
namespace M23Certificates
namespace FinalStabilizer

open SteinerSystem

{chr(10).join(lemmas)}
/--
Any degree-23 permutation that preserves the checked blocks and fixes
`22,0,1,2,5,3` is the identity. This is the ambient final-stabilizer
certificate.
-/
theorem fixed_base_preserves_heptads_eq_one (π : Perm23)
    (hpres : ∀ B ∈ heptadList, blockMap π B ∈ heptads)
    (h22 : π 22 = 22) (h0 : π 0 = 0) (h1 : π 1 = 1) (h2 : π 2 = 2)
    (h5 : π 5 = 5) (h3 : π 3 = 3) : π = 1 := by
{chr(10).join(proof)}
  apply Equiv.ext
  intro x
  fin_cases x
{chr(10).join(cases)}

end FinalStabilizer
end M23Certificates
end Sporadic
"""
    (M23DIR / "Certificates" / "FinalStabilizer.lean").write_text(text)


# ---------------------------------------------------------------------------
# main construction
# ---------------------------------------------------------------------------

def main():
    rng = random.Random(20260708)

    hexads = parse_hexads()
    m22a_cycles, m22b_cycles = parse_m22_generators()
    a = from_cycles(m22a_cycles, N)  # embedded: acts on 0..21, fixes 22
    b = from_cycles(m22b_cycles, N)
    print("m22a cycle type (deg 23):", cycle_type(a))
    print("m22b cycle type (deg 23):", cycle_type(b))

    heptads = extend_design(hexads)
    blockset = set(heptads)

    # embedded generators preserve the heptads (sanity)
    for g, nm in ((a, "a"), (b, "b")):
        for bl in heptads:
            assert tuple(sorted(g[x] for x in bl)) in blockset, nm
    print("embedded m22 generators preserve the 253 heptads")

    # find a 23-cycle automorphism moving 22
    t = None
    for attempt in range(2000):
        pre = {NEW: rng.randrange(22)}
        g = find_automorphism(heptads, rng, prescribed=pre)
        if g is None:
            continue
        # mix with the embedded generators to hunt for a 23-cycle
        pool = [g]
        for _ in range(400):
            w = pid(N)
            for _ in range(rng.randrange(1, 8)):
                w = pmul(w, rng.choice([a, b, g, pinv(g)]))
            if cycle_type(w) == [23]:
                t = w
                break
            pool.append(w)
        if t:
            break
    assert t is not None, "no 23-cycle found"
    print("found 23-cycle automorphism t:", cycles_of(t))

    # t preserves the design
    for bl in heptads:
        assert tuple(sorted(t[x] for x in bl)) in blockset

    # order check, mirroring the Lean argument:
    # lower bound: <a,b> = embedded M22 of order 443520 (Lean-proved) and
    # the orbit of 22 under <a,b,t> is all 23 points;
    # upper bound: G <= Aut(S(4,7,23)) and the stabilizer chain
    # 23*22*21*20*16*3 with trivial final stabilizer (forced propagation).
    orbit = {NEW}
    frontier = [NEW]
    while frontier:
        x = frontier.pop()
        for g in (a, b, t, pinv(t)):
            if g[x] not in orbit:
                orbit.add(g[x])
                frontier.append(g[x])
    assert orbit == set(range(N)), orbit
    print("orbit of 22 under <a,b,t> is all 23 points"
          " => |G| >= 23*443520 = 10200960")

    base = [NEW, 0, 1, 2, 5, 3]
    steps = propagate(heptads, base)
    assert steps is not None, "propagation stuck; need case split"
    n_pin = sum(1 for s in steps if s[0] == "pin")
    print(f"propagation success: {len(steps)} steps ({n_pin} pinned blocks)"
          " => 6-point stabilizer of the design is trivial"
          " => |Aut| <= 10200960")

    # the chain's level-5/6 upper bounds (sanity): the unique heptad through
    # 22,0,1,2 is heptad #0 = {0,1,2,3,4,21,22}
    b0 = [i for i, bl in enumerate(heptads)
          if {22, 0, 1, 2} <= set(bl)]
    assert b0 == [0], b0
    assert heptads[0] == (0, 1, 2, 3, 4, 21, 22), heptads[0]

    # Sylow certificate: a t a^-1 is not a power of t
    conj = pmul(pmul(a, t), pinv(a))
    powers = []
    w = pid(N)
    for k in range(23):
        powers.append(w)
        w = pmul(w, t)
    assert conj not in powers, "a t a^-1 is a power of t (bad luck)"
    print("certificate: a*t*a^-1 is not a power of t")

    # level-1 orbit table: exponent k with t^k(22) = x
    exp_of = {}
    w = pid(N)
    for k in range(23):
        exp_of[w[NEW]] = k
        w = pmul(w, t)
    assert sorted(exp_of) == list(range(23))
    print("level-1 exponents:", [exp_of[x] for x in range(23)])

    # block-index lists for the six letters
    block_index = {tuple(bl): i for i, bl in enumerate(heptads)}

    def idx_list(g):
        return [block_index[tuple(sorted(g[x] for x in bl))] for bl in heptads]

    idx_lists = {
        "a": idx_list(a), "aInv": idx_list(pinv(a)),
        "b": idx_list(b), "bInv": idx_list(pinv(b)),
        "c": idx_list(t), "cInv": idx_list(pinv(t)),
    }

    # sanity: index lists are permutations of 0..252 and consistent
    for key, lst in idx_lists.items():
        assert sorted(lst) == list(range(253)), key
    for i in range(253):
        assert idx_lists["aInv"][idx_lists["a"][i]] == i
        assert idx_lists["bInv"][idx_lists["b"][i]] == i
        assert idx_lists["cInv"][idx_lists["c"][i]] == i

    # emit Lean files
    (M23DIR / "Certificates").mkdir(parents=True, exist_ok=True)
    tables = parse_m22_word_tables()
    gen_steiner_system(heptads, idx_lists)
    gen_stabilizer_chain(exp_of, tables)
    gen_final_stabilizer(heptads, steps, base)
    print("wrote generated Lean certificate files under", M23DIR)

    print("m23c cycle (formPerm order):", cycles_of(t)[0])


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Construct J1 (Janko) certificates on top of PSL(2,11).

The Livingstone graph on 266 vertices is built from the 12-point
projective line of the L211 layer:

  vertices 0..10   : the 11 members of a distinguished L2(11)-orbit of
                     perfect matchings of P^1(F11),
  vertices 11..22  : the 12 points of P^1(F11),
  vertices 23..132 : a distinguished 110-member L2(11)-orbit of hexads
                     (6-subsets of P^1),
  vertices 133..264: a distinguished 132-member L2(11)-orbit of hexads,
  vertex   265     : the extra vertex *.

  * ~ every matching vertex; the remaining adjacencies form an
  L2(11)-invariant distance-regular graph with intersection array
  {11,10,6,1;1,1,5,11} (the Livingstone graph); the script picks the
  first completion in a deterministic search order.  Its automorphism
  group is J1 of order 175560 = 266 * |L2(11)|.

This script is an untrusted certificate generator.  Its output data is
accepted only after Lean has re-verified every required claim by
kernel-checked `decide` proofs.
"""

import itertools
import random
import re
from collections import deque
from pathlib import Path

import build_l211
from build_l211 import pmul, pinv, pid, cycles_of

REPO = Path(__file__).resolve().parent.parent
J1DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "J1"

N = 266
STAR = 265
GRAPH_SHARD_WIDTH = 32
L211_TO_J1_LETTER = {
    "e1": "a",
    "e1Inv": "aInv",
    "e2": "b",
    "e2Inv": "bInv",
}
J1_WORD_LETTERS = {"a", "aInv", "b", "bInv", "c", "cInv"}


def sign_of(p):
    return (-1) ** sum(len(c) - 1 for c in cycles_of(p))


# ---------------------------------------------------------------------------
# Step 1: the object families over P^1(F11)
# ---------------------------------------------------------------------------

def m_img(g, m):
    return tuple(sorted(tuple(sorted((g[x], g[y]))) for (x, y) in m))


def h_img(g, h):
    return tuple(sorted(g[x] for x in h))


def obj_orbit(seed, img, gens):
    o = {seed}
    dq = deque([seed])
    while dq:
        m = dq.popleft()
        for g in gens:
            m2 = img(g, m)
            if m2 not in o:
                o.add(m2)
                dq.append(m2)
    return sorted(o)


def all_matchings(pts):
    if not pts:
        yield ()
        return
    x = pts[0]
    for i in range(1, len(pts)):
        y = pts[i]
        rest = pts[1:i] + pts[i+1:]
        for m in all_matchings(rest):
            yield ((x, y),) + m


def find_families(e1, e2):
    """The 11-orbits of matchings and the 110-/132-orbits of hexads."""
    gens = (e1, e2)
    match11 = []
    seen = set()
    for m in all_matchings(tuple(range(12))):
        mm = tuple(sorted(m))
        if mm in seen:
            continue
        o = obj_orbit(mm, m_img, gens)
        seen.update(o)
        if len(o) == 11:
            match11.append(o)
    assert len(match11) == 2, len(match11)

    hex110, hex132 = [], []
    seenh = set()
    for h in itertools.combinations(range(12), 6):
        if h in seenh:
            continue
        o = obj_orbit(h, h_img, gens)
        seenh.update(o)
        if len(o) == 110:
            hex110.append(o)
        elif len(o) == 132:
            hex132.append(o)
    assert len(hex110) == 3 and len(hex132) == 2, (len(hex110), len(hex132))
    return match11, hex110, hex132


# ---------------------------------------------------------------------------
# Step 2: the Livingstone graph as the first invariant DR completion
# ---------------------------------------------------------------------------

def make_vperm(matchfam, hexA, hexB):
    midx = {m: i for i, m in enumerate(matchfam)}
    hAidx = {h: 23 + i for i, h in enumerate(hexA)}
    hBidx = {h: 133 + i for i, h in enumerate(hexB)}

    def vperm(g):
        p = [0] * N
        for m, i in midx.items():
            p[i] = midx[m_img(g, m)]
        for x in range(12):
            p[11 + x] = 11 + g[x]
        for h, i in hAidx.items():
            p[i] = hAidx[h_img(g, h)]
        for h, i in hBidx.items():
            p[i] = hBidx[h_img(g, h)]
        p[STAR] = STAR
        return tuple(p)
    return vperm, midx, hAidx, hBidx


def pair_orbitals(g1, g2):
    """Orbits of <g1,g2> on unordered pairs of the 265 non-* vertices."""
    orbs = []
    seen = set()
    for u in range(265):
        for v in range(u + 1, 265):
            if (u, v) in seen:
                continue
            orb = {(u, v)}
            dq = deque([(u, v)])
            while dq:
                (x, y) = dq.popleft()
                for g in (g1, g2):
                    c = (g[x], g[y])
                    c = (min(c), max(c))
                    if c not in orb:
                        orb.add(c)
                        dq.append(c)
            orbs.append(sorted(orb))
            seen |= orb
    return orbs


def dr_completions(g1, g2):
    """All invariant 11-regular triangle-free distance-regular completions
    with * adjacent to the 11 matching vertices."""
    import numpy as np
    orbs = pair_orbitals(g1, g2)
    no = len(orbs)
    deg = []
    for o in orbs:
        d = np.zeros(N, dtype=np.int64)
        for (u, v) in o:
            d[u] += 1
            d[v] += 1
        deg.append(d)
    cur0 = np.zeros(N, dtype=np.int64)
    for i in range(11):
        cur0[i] = 1
    cur0[STAR] = 11

    found = []

    def bt(i, chosen, cur):
        if (cur > 11).any():
            return
        if i == no:
            if (cur == 11).all():
                found.append(list(chosen))
            return
        bt(i + 1, chosen, cur)
        bt(i + 1, chosen + [i], cur + deg[i])

    bt(0, [], cur0)

    good = []
    for ch in found:
        nb = [set() for _ in range(N)]
        for i in range(11):
            nb[STAR].add(i)
            nb[i].add(STAR)
        for i in ch:
            for (u, v) in orbs[i]:
                nb[u].add(v)
                nb[v].add(u)
        ok = True
        for v in range(N):
            for w in nb[v]:
                if nb[v] & nb[w]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        if check_dr(nb):
            good.append([frozenset(x) for x in nb])
    return good


def check_dr(nb):
    """Distance-regular with diameter 4 (Livingstone intersection array)."""
    for src in (STAR, 0, 11, 23, 133):
        dist = {src: 0}
        dq = deque([src])
        while dq:
            x = dq.popleft()
            for y in nb[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    dq.append(y)
        if len(dist) != N or max(dist.values()) != 4:
            return False
        binfo = {}
        for v in range(N):
            dv = dist[v]
            c = sum(1 for w in nb[v] if dist[w] == dv - 1)
            aa = sum(1 for w in nb[v] if dist[w] == dv)
            bb = sum(1 for w in nb[v] if dist[w] == dv + 1)
            binfo.setdefault(dv, set()).add((c, aa, bb))
        for ss in binfo.values():
            if len(ss) != 1:
                return False
    return True


# ---------------------------------------------------------------------------
# Step 3: an automorphism moving *, by forced propagation
# ---------------------------------------------------------------------------

def bfs_distances(nbrs, src):
    dist = {src: 0}
    dq = deque([src])
    while dq:
        x = dq.popleft()
        for y in nbrs[x]:
            if y not in dist:
                dist[y] = dist[x] + 1
                dq.append(y)
    return dist


def distance_relations(nbrs):
    """The distance-2 and distance-4 relations of the (distance-regular)
    graph; used to make the forced propagation shallow."""
    nbrs2 = [set() for _ in range(N)]
    nbrs4 = [set() for _ in range(N)]
    for v in range(N):
        dist = bfs_distances(nbrs, v)
        assert len(dist) == N and max(dist.values()) == 4
        for w, d0 in dist.items():
            if d0 == 2:
                nbrs2[v].add(w)
            elif d0 == 4:
                nbrs4[v].add(w)
    return ([frozenset(s) for s in nbrs2], [frozenset(s) for s in nbrs4])


def propagate_all(rels, prescribed, limit=None):
    """All completions preserving every relation in `rels` (the first is
    the graph adjacency, used for the final automorphism check)."""
    nbrs = rels[0]
    results = []
    FULL = frozenset(range(N))

    def update(cands, img, u, iu):
        for v in list(cands):
            c = cands[v]
            for R in rels:
                if v in R[u]:
                    c = c & R[iu]
                else:
                    c = c - R[iu]
            c = c - {iu}
            if not c:
                return None
            cands[v] = c
        return cands

    def extend(img, cands):
        if limit is not None and len(results) >= limit:
            return
        while len(img) < N:
            best_v = None
            for v in range(N):
                if v in img:
                    continue
                c = cands[v]
                if len(c) == 0:
                    return
                if len(c) == 1:
                    best_v = v
                    break
                if best_v is None or len(c) < len(cands[best_v]):
                    best_v = v
            c = cands[best_v]
            if len(c) == 1:
                t = next(iter(c))
                img = dict(img)
                img[best_v] = t
                del cands[best_v]
                cands = update(dict(cands), img, best_v, t)
                if cands is None:
                    return
            else:
                for t in sorted(c):
                    img2 = dict(img)
                    img2[best_v] = t
                    c2 = dict(cands)
                    del c2[best_v]
                    c2 = update(c2, img2, best_v, t)
                    if c2 is not None:
                        extend(img2, c2)
                return
        p = tuple(img[v] for v in range(N))
        for u in range(N):
            if {p[v] for v in nbrs[u]} != set(nbrs[p[u]]):
                return
        results.append(p)

    img0 = dict(prescribed)
    cands0 = {v: set(FULL) - set(img0.values())
              for v in range(N) if v not in img0}
    for u in img0:
        for v in list(cands0):
            c = cands0[v]
            for R in rels:
                if v in R[u]:
                    c = c & R[img0[u]]
                else:
                    c = c - R[img0[u]]
            c = c - {img0[u]}
            cands0[v] = c
    extend(img0, cands0)
    return results


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    data = build_l211.main()
    e1, e2 = data["e1"], data["e2"]
    all_words12 = data["all_words"]

    match11, hex110s, hex132s = find_families(e1, e2)
    print("families:", len(match11), "matching 11-orbits,",
          len(hex110s), "hexad 110-orbits,", len(hex132s), "hexad 132-orbits")

    # deterministic search over the family combinations
    graph = None
    for mi, mf in enumerate(match11):
        for ai, hA in enumerate(hex110s):
            for bi, hB in enumerate(hex132s):
                print(f"  combo ({mi},{ai},{bi}): searching...", flush=True)
                vperm, midx, hAidx, hBidx = make_vperm(mf, hA, hB)
                g1, g2 = vperm(e1), vperm(e2)
                comps = dr_completions(g1, g2)
                print(f"  combo ({mi},{ai},{bi}): completions =", len(comps),
                      flush=True)
                if comps:
                    graph = comps[0]
                    matchfam, hexA, hexB = mf, hA, hB
                    break
            if graph:
                break
        if graph:
            break
    assert graph is not None, "no invariant Livingstone completion found"
    nbrs = graph
    vperm, midx, hAidx, hBidx = make_vperm(matchfam, hexA, hexB)
    g1, g2 = vperm(e1), vperm(e2)
    print("Livingstone completion chosen (first in deterministic order)")

    # the induced generators preserve the graph
    for g in (g1, g2):
        for u in range(N):
            assert {g[v] for v in nbrs[u]} == set(nbrs[g[u]])

    # distance relations (used to keep the propagation certificates small)
    nbrs2, nbrs4 = distance_relations(nbrs)
    rels = [nbrs, nbrs2, nbrs4]
    print("distance relations built: D2 degree 110, D4 degree 12")

    # an automorphism moving *: prescribe *(265) -> 0 and propagate
    comps = propagate_all(rels, {STAR: 0}, limit=1)
    assert comps, "no automorphism moving * found"
    j1c = comps[0]
    for u in range(N):
        assert {j1c[v] for v in nbrs[u]} == set(nbrs[j1c[u]])
    print("j1c found (moves * to 0); sign:", sign_of(j1c),
          " signs of a,b:", sign_of(g1), sign_of(g2))

    # whole-group table of L2(11) on the 266 vertices
    u_words = {}
    for p12, w in all_words12.items():
        # Lift the L211 alphabet to the corresponding degree-266 J1 letters.
        u_words[vperm(p12)] = [L211_TO_J1_LETTER[l] for l in w]
    assert len(u_words) == 660
    stab_star = sorted(u_words)

    # orbit of *
    letters266 = {"a": g1, "aInv": pinv(g1), "b": g2, "bInv": pinv(g2),
                  "c": j1c, "cInv": pinv(j1c)}
    l1_words = {STAR: []}
    dq = deque([STAR])
    while dq:
        x = dq.popleft()
        for lname, lp in letters266.items():
            y = lp[x]
            if y not in l1_words:
                l1_words[y] = l1_words[x] + [lname]
                dq.append(y)
    assert sorted(l1_words) == list(range(N))
    print("orbit of * under <a,b,c> is all 266 vertices"
          " => |G| >= 266 * 660 = 175560")

    # stabilizer chain: base *, 0, 1 with orbits 266, 11, 10, tail 6
    def stab_of(elems, pts):
        return [g for g in elems if all(g[p] == p for p in pts)]

    stab0 = stab_of(stab_star, [0])
    assert len(stab0) == 60
    stab01 = stab_of(stab0, [1])
    assert len(stab01) == 6
    orb2 = sorted({g[0] for g in stab_star})
    orb3 = sorted({g[1] for g in stab0})
    assert orb2 == list(range(11))
    assert orb3 == list(range(1, 11))
    print("chain: 266 * 11 * 10 * 6 = 175560; base *, 0, 1; tail", len(stab01))

    # tail propagation certificate: completions of the fixed base
    base_comps = propagate_all(rels, {STAR: STAR, 0: 0, 1: 1})
    assert sorted(base_comps) == sorted(stab01), \
        "graph completions differ from the group stabilizer"
    print("base-fixing three-relation completions = the 6 group tail elements")

    # word tables
    by_len = sorted(u_words.items(), key=lambda kv: len(kv[1]))
    l2_words = {}
    for p, w in by_len:
        x = p[0]
        if x not in l2_words:
            l2_words[x] = w
    assert sorted(l2_words) == list(range(11))
    l3_words = {}
    for p, w in by_len:
        if p[0] == 0:
            x = p[1]
            if x not in l3_words:
                l3_words[x] = w
    assert sorted(l3_words) == list(range(1, 11))
    tail_words = [u_words[p] for p in sorted(stab01)]

    # suborbit word tables (fixing *, moving the representative)
    sub_words = {}
    for rep, lo, hi in ((11, 11, 23), (23, 23, 133), (133, 133, 265)):
        tbl = {}
        for p, w in by_len:
            x = p[rep]
            if lo <= x < hi and x not in tbl:
                tbl[x] = w
        assert sorted(tbl) == list(range(lo, hi))
        sub_words[rep] = tbl
    print("suborbit word tables built (12, 110, 132; 11 = level-two)")

    # refutation certificates for the 14 proper suborbit unions
    SUBS = {0: set(range(0, 11)), 1: set(range(11, 23)),
            2: set(range(23, 133)), 3: set(range(133, 265))}
    refut = {}
    for r in range(1, 15):
        S = tuple(i for i in range(4) if (r >> i) & 1)
        B = {STAR} | set().union(*(SUBS[i] for i in S))
        found = None
        for tgt in sorted(B):
            w = l1_words[tgt]
            g = pid(N)
            for lname in w:
                g = pmul(letters266[lname], g)
            for x in sorted(B):
                if g[x] not in B:
                    found = (w, x, tgt)
                    break
            if found:
                break
        assert found, ("no refutation for union", S)
        refut[S] = found
    print("refutation certificates found for all 14 proper unions")

    # ------------------------------------------------------------------
    # emit Lean files
    # ------------------------------------------------------------------
    (J1DIR / "Certificates").mkdir(parents=True, exist_ok=True)
    gen_basic()
    gen_permutations((g1, g2, j1c))
    gen_graph(rels)
    gen_chain(l1_words, l2_words, l3_words, sub_words, tail_words, refut)
    gen_final(rels, sorted(stab01))
    gen_families(matchfam, hexA, hexB, data)
    print("wrote generated Lean files under", J1DIR)

    return dict(data=data, matchfam=matchfam, hexA=hexA, hexB=hexB,
                nbrs=nbrs, gens266=(g1, g2, j1c), vperm=vperm,
                stab01=sorted(stab01), l1_words=l1_words,
                l2_words=l2_words, l3_words=l3_words, sub_words=sub_words,
                tail_words=tail_words, refut=refut, u_words=u_words)


HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_j1.py`.
-/
"""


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


def formperm_product(p, n=266):
    parts = []
    for cyc in cycles_of(p):
        toks = [str(x) for x in cyc]
        line = "List.formPerm ([" + ", ".join(toks) + f"] : List (Fin {n}))"
        if len(line) > 92:
            line = wrap_chain(toks, ",", "List.formPerm ([", "      ",
                              tail=f"] : List (Fin {n}))", width=92)
        parts.append(line)
    if not parts:
        return "1"
    return (" *\n    ").join(parts)


def fin_lit(pts, n=266):
    toks = [str(x) for x in sorted(pts)]
    s = "({" + ", ".join(toks) + "}" + f" : Finset (Fin {n}))"
    if len(s) <= 92:
        return s
    return wrap_chain(toks, ",", "({", "      ",
                      tail="}" + f" : Finset (Fin {n}))", width=92)


def fmt_word(w):
    assert all(l in J1_WORD_LETTERS for l in w), w
    return "[" + ", ".join(f"Gen.{l}" for l in w) + "]"


def word_table(words_by_x, default="[]"):
    out = []
    for x in sorted(words_by_x):
        w = words_by_x[x]
        if not w:
            continue
        line = f"  | {x} => {fmt_word(w)}"
        if len(line) <= 100:
            out.append(line)
        else:
            toks = [f"Gen.{l}" for l in w]
            out.append(wrap_chain(toks, ",", f"  | {x} => [", "      ",
                                  tail="]"))
    out.append(f"  | _ => {default}")
    return "\n".join(out)


def gen_basic():
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Fin

/-!
# Basic namespace for the J1 experiment

This project formalizes the Janko group `J1`, represented as a subgroup of
`Equiv.Perm (Fin 266)` acting on the vertices of the Livingstone graph.

The public API is intended to live in the namespace `Sporadic`.
-/

namespace Sporadic

/-- The ambient permutation group for the degree-266 representation. -/
abbrev Perm266 : Type := Equiv.Perm (Fin 266)

end Sporadic
"""
    (J1DIR / "Basic.lean").write_text(text)


def gen_permutations(gens):
    names = ["j1a", "j1b", "j1c"]
    docs = ["first", "second", "third"]
    body = []
    for nm, doc, g in zip(names, docs, gens):
        body.append(f"""
/-- The {doc} generator{" (moves `*`)" if nm == "j1c" else
        " (an `L211` generator acting on the 266 vertices, fixing `*`)"}. -/
def {nm} : Perm266 :=
  {formperm_product(g)}
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import FiniteSimpleGroups.Sporadic.J1.Basic

/-!
# Explicit degree-266 permutations for J1

The first two generators are the `L211` generators acting on the 266
vertices of the Livingstone graph (on the 11 matchings, the 12 points, and
the two hexad families by the subset actions, fixing `* = 265`).  The
third generator is an automorphism of the graph moving `*`, found by
forced propagation in `scripts/build_j1.py`.  They are input data for
certificates, not trusted mathematical facts: Lean re-verifies the order
and graph certificates.
-/

namespace Sporadic
{"".join(body)}
end Sporadic
"""
    (J1DIR / "Permutations.lean").write_text(text)


def gen_graph(rels):
    nbrs, nbrs2, nbrs4 = rels
    entries = ",\n".join("    " + fin_lit(nbrs[v]) for v in range(N))
    entries2 = ",\n".join("    " + fin_lit(nbrs2[v]) for v in range(N))
    entries4 = ",\n".join("    " + fin_lit(nbrs4[v]) for v in range(N))
    ranges = [(lo, min(lo + GRAPH_SHARD_WIDTH, N))
              for lo in range(0, N, GRAPH_SHARD_WIDTH)]
    assert ranges[0][0] == 0 and ranges[-1][1] == N
    assert all(hi == next_lo
               for (_, hi), (next_lo, _) in zip(ranges, ranges[1:]))

    data_text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.GeneratedSubgroup

/-!
# Livingstone graph certificate data

The external construction identifies the neighbour table below with the
Livingstone graph (11-regular,
distance-regular with intersection array `{{11,10,6,1;1,1,5,11}}`) built on
the `L211` layer: vertices `0..10` are the members of a distinguished
11-orbit of perfect matchings of `P¹(F11)`, `11 + i` is the point `i` of
`P¹(F11)`, `23..132` and `133..264` are two distinguished hexad orbits
(110 and 132 six-subsets of `P¹`), and `265` is the extra vertex `*`;
`*` is adjacent to the 11 matching vertices, and the remaining adjacencies
form an `L2(11)`-invariant distance-regular completion.

The distance-2 and distance-4 tables (`nbrs2`, `nbrs4`) carry their own
generator certificates; the forced propagation of the final-stabilizer
certificate uses all three relations, which keeps its case tree small on
this sparse (11-regular) graph.  The Lean cardinality proof only needs the
three committed finite relations and the proofs that the generators preserve
them; it does not assume that every graph automorphism preserves the two
auxiliary tables.

The data is generated by `scripts/build_j1.py`; it is not trusted: Lean
checks the finite claims recorded in the range-shard modules.
-/

namespace Sporadic
namespace J1Certificates
namespace Graph

-- Keep the generated table checks sequential on memory-constrained hosts.
set_option Elab.async false

set_option maxRecDepth 80000 in
/-- The neighbour list of each vertex (proof-free `getD` indexing). -/
def nbrsList : List (Finset (Fin 266)) :=
  [
{entries}
  ]

set_option maxRecDepth 400000 in
theorem nbrsList_length : nbrsList.length = 266 := by
  decide

/-- The neighbours of a vertex. -/
def nbrs (v : Fin 266) : Finset (Fin 266) :=
  nbrsList.getD v.1 ∅

set_option maxRecDepth 200000 in
/-- The distance-2 list of each vertex. -/
def nbrs2List : List (Finset (Fin 266)) :=
  [
{entries2}
  ]

set_option maxRecDepth 400000 in
theorem nbrs2List_length : nbrs2List.length = 266 := by
  decide

/-- The distance-2 vertices of a vertex. -/
def nbrs2 (v : Fin 266) : Finset (Fin 266) :=
  nbrs2List.getD v.1 ∅

set_option maxRecDepth 80000 in
/-- The distance-4 list of each vertex. -/
def nbrs4List : List (Finset (Fin 266)) :=
  [
{entries4}
  ]

set_option maxRecDepth 400000 in
theorem nbrs4List_length : nbrs4List.length = 266 := by
  decide

/-- The distance-4 vertices of a vertex. -/
def nbrs4 (v : Fin 266) : Finset (Fin 266) :=
  nbrs4List.getD v.1 ∅

/-- A permutation maps neighbour sets to neighbour sets. -/
def PreservesNbrs (g : Perm266) : Prop :=
  ∀ v : Fin 266, (nbrs v).image g = nbrs (g v)

/-- A permutation maps distance-2 sets to distance-2 sets. -/
def PreservesNbrs2 (g : Perm266) : Prop :=
  ∀ v : Fin 266, (nbrs2 v).image g = nbrs2 (g v)

/-- A permutation maps distance-4 sets to distance-4 sets. -/
def PreservesNbrs4 (g : Perm266) : Prop :=
  ∀ v : Fin 266, (nbrs4 v).image g = nbrs4 (g v)

/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 266`. -/
def HoldsOn (lo hi : Nat) (P : Fin 266 → Prop) : Prop :=
  ∀ v : Fin 266, lo ≤ v.val → v.val < hi → P v

end Graph
end J1Certificates
end Sporadic
"""
    cert_dir = J1DIR / "Certificates"
    (cert_dir / "GraphData.lean").write_text(data_text)

    shard_dir = cert_dir / "GraphShards"
    shard_dir.mkdir(parents=True, exist_ok=True)
    expected_shards = {
        f"Shard{shard_index:02d}.lean"
        for shard_index in range(len(ranges))
    }
    for old_shard in shard_dir.glob("Shard*.lean"):
        if old_shard.name not in expected_shards:
            assert "Certificate data generated by `scripts/build_j1.py`." \
                in old_shard.read_text()
            old_shard.unlink()
    previous_module = "FiniteSimpleGroups.Sporadic.J1.Certificates.GraphData"
    shard_modules = []
    for shard_index, (lo, hi) in enumerate(ranges):
        tag = f"{lo:03d}_{hi:03d}"
        module_name = (
            "FiniteSimpleGroups.Sporadic.J1.Certificates.GraphShards."
            f"Shard{shard_index:02d}"
        )
        shard_modules.append(module_name)
        shard_text = f"""{HEADER}import {previous_module}

/-!
# Livingstone graph kernel-check shard {shard_index + 1}/{len(ranges)}

This module checks every vertex in the half-open range `[{lo}, {hi})`.
The modules form an import chain so ordinary Lake builds cannot run the
memory-heavy kernel reductions concurrently.
-/

namespace Sporadic
namespace J1Certificates
namespace Graph
namespace Shards

set_option Elab.async false
"""
        for nm in ("j1a", "j1b", "j1c"):
            for suff, hb in (("", 25600000), ("2", 102400000),
                             ("4", 25600000)):
                shard_text += f"""
set_option maxHeartbeats {hb} in
-- Generated finite reduction; the bound is sized for a 32-vertex shard.
set_option maxRecDepth 1000000 in
/-- Kernel check for `{nm}` and distance{suff if suff else "-1"} on
the vertex range `[{lo}, {hi})`. -/
theorem {nm}_preserves_nbrs{suff}_{tag} :
    HoldsOn {lo} {hi} (fun v : Fin 266 =>
      (nbrs{suff} v).image {nm} = nbrs{suff} ({nm} v)) := by
  unfold HoldsOn
  decide +kernel
"""
        shard_text += f"""
set_option maxHeartbeats 102400000 in
-- Generated finite reduction over every inner vertex for this outer range.
set_option maxRecDepth 1000000 in
/-- Kernel check of adjacency symmetry for outer vertices in
the range `[{lo}, {hi})`. -/
theorem mem_nbrs_symm_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 266 =>
      ∀ v : Fin 266, u ∈ nbrs v → v ∈ nbrs u) := by
  unfold HoldsOn
  decide +kernel

end Shards
end Graph
end J1Certificates
end Sporadic
"""
        (shard_dir / f"Shard{shard_index:02d}.lean").write_text(shard_text)
        previous_module = module_name

    block_args = "\n".join(
        f"    (h{i} : HoldsOn {lo} {hi} P)"
        for i, (lo, hi) in enumerate(ranges)
    )
    block_steps = []
    accumulated = "h0"
    for i, (_, hi) in enumerate(ranges[1:], start=1):
        name = f"h0_{i}"
        block_steps.append(
            f"  have {name} : HoldsOn 0 {hi} P := "
            f"holdsOn_union {accumulated} h{i}"
        )
        accumulated = name

    text = f"""{HEADER}import {shard_modules[-1]}

/-!
# The Livingstone graph certificate workspace

The large finite checks are split into exhaustive half-open ranges.  Each
range is kernel-checked in its own module, the shard modules are compiled in
a dependency chain, and the lemmas below prove inside Lean that their union
covers all of `Fin 266`.
-/

namespace Sporadic
namespace J1Certificates
namespace Graph

private theorem holdsOn_union {{lo mid hi : Nat}} {{P : Fin 266 → Prop}}
    (h₁ : HoldsOn lo mid P) (h₂ : HoldsOn mid hi P) :
    HoldsOn lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

private theorem holdsOn_all {{P : Fin 266 → Prop}}
    (h : HoldsOn 0 266 P) : ∀ v : Fin 266, P v := by
  intro v
  exact h v (Nat.zero_le _) v.isLt

private theorem holdsOn_blocks {{P : Fin 266 → Prop}}
{block_args} :
    ∀ v : Fin 266, P v := by
{chr(10).join(block_steps)}
  exact holdsOn_all {accumulated}
"""
    for nm in ("j1a", "j1b", "j1c"):
        for suff in ("", "2", "4"):
            shard_args = "\n".join(
                f"    Shards.{nm}_preserves_nbrs{suff}_{lo:03d}_{hi:03d}"
                for lo, hi in ranges
            )
            text += f"""
/-- The exhaustive shards verify the distance{suff if suff else "-1"}
certificate for `{nm}`. -/
theorem {nm}_preserves_nbrs{suff} : PreservesNbrs{suff} {nm} := by
  unfold PreservesNbrs{suff}
  exact holdsOn_blocks
{shard_args}
"""
    for suff in ("", "2", "4"):
        text += f"""
theorem PreservesNbrs{suff}.one : PreservesNbrs{suff} (1 : Perm266) := by
  intro v
  simp

theorem PreservesNbrs{suff}.mul {{g h : Perm266}}
    (hg : PreservesNbrs{suff} g) (hh : PreservesNbrs{suff} h) :
    PreservesNbrs{suff} (g * h) := by
  intro v
  have : (nbrs{suff} v).image ⇑(g * h) = ((nbrs{suff} v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs{suff}.inv {{g : Perm266}}
    (hg : PreservesNbrs{suff} g) : PreservesNbrs{suff} g⁻¹ := by
  intro v
  have h := hg (g⁻¹ v)
  have hv : g (g⁻¹ v) = v := Equiv.Perm.eq_inv_iff_eq.mp rfl
  rw [hv] at h
  rw [← h, Finset.image_image]
  have hcomp : (⇑g⁻¹ ∘ ⇑g) = id := by
    funext x
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
  rw [hcomp, Finset.image_id]

/-- Every element of the generated subgroup preserves the distance{suff if suff else "-1"} map. -/
theorem J1_preserves_nbrs{suff} (g : J1) : PreservesNbrs{suff} g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesNbrs{suff} x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact j1a_preserves_nbrs{suff}
      · exact j1b_preserves_nbrs{suff}
      · exact j1c_preserves_nbrs{suff})
    PreservesNbrs{suff}.one
    (fun x y _ _ hx hy => PreservesNbrs{suff}.mul hx hy)
    (fun x _ hx => PreservesNbrs{suff}.inv hx)
    g.2

/-- The image of a distance{suff if suff else "-1"} vertex transports. -/
theorem mem_nbrs{suff}_map (π : Perm266) (hpres : PreservesNbrs{suff} π)
    {{u u' v : Fin 266}} (hu : π u = u') (hv : v ∈ nbrs{suff} u) :
    π v ∈ nbrs{suff} u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-distance{suff if suff else "-1"} vertex transports. -/
theorem not_mem_nbrs{suff}_map (π : Perm266) (hpres : PreservesNbrs{suff} π)
    {{u u' v : Fin 266}} (hu : π u = u') (hv : v ∉ nbrs{suff} u) :
    π v ∉ nbrs{suff} u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)
"""
    text += f"""
/-- Distinct points have distinct images. -/
theorem ne_of_value (π : Perm266) {{u w e : Fin 266}}
    (hu : π u = e) (hne : w ≠ u) : π w ≠ e := fun h =>
  hne (π.injective (h.trans hu.symm))

/-! ## The four suborbits of the point stabilizer -/

/-- The 11 matching vertices. -/
def subMatch : Finset (Fin 266) :=
  Finset.univ.filter (fun v => v.val < 11)

/-- The 12 point vertices. -/
def subPoint : Finset (Fin 266) :=
  Finset.univ.filter (fun v => 11 ≤ v.val ∧ v.val < 23)

/-- The 110 hexad vertices of the first family. -/
def subHexA : Finset (Fin 266) :=
  Finset.univ.filter (fun v => 23 ≤ v.val ∧ v.val < 133)

/-- The 132 hexad vertices of the second family. -/
def subHexB : Finset (Fin 266) :=
  Finset.univ.filter (fun v => 133 ≤ v.val ∧ v.val < 265)

set_option maxRecDepth 400000 in
/-- The neighbours of `*` are exactly the 11 matching vertices. -/
theorem nbrs_star : nbrs 265 = subMatch := by
  decide

set_option maxRecDepth 400000 in
/-- The level-three orbit pin: neighbours of `*` other than `0`. -/
theorem pin_orb10 :
    ∀ w : Fin 266, w ∈ nbrs 265 → w ≠ 0 → w ∈ nbrs 265 \\ {{0}} := by
  decide

set_option maxRecDepth 400000 in
/-- Adjacency is symmetric (in the direction the chain needs). -/
theorem mem_nbrs_symm :
    ∀ u v : Fin 266, u ∈ nbrs v → v ∈ nbrs u := by
  exact holdsOn_blocks
{chr(10).join(
    f"    Shards.mem_nbrs_symm_{lo:03d}_{hi:03d}" for lo, hi in ranges
)}

end Graph
end J1Certificates
end Sporadic
"""
    (J1DIR / "Certificates" / "Graph.lean").write_text(text)


def gen_chain(l1_words, l2_words, l3_words, sub_words, tail_words, refut):
    tail_lits = ",\n".join("    " + fmt_word(w) for w in tail_words)

    refut_sections = []
    names = {0: "Match", 1: "Point", 2: "HexA", 3: "HexB"}
    for S, (w, x, tgt) in sorted(refut.items()):
        key = "".join(names[i] for i in S)
        union = " ∪ ".join(f"Graph.sub{names[i]}" for i in S)
        refut_sections.append(f"""
/-- Refutation word for the union `{{*}} ∪ {key}`. -/
def refut{key}Word : Word :=
  {fmt_word(w)}

/-- The union finset `{{*}} ∪ {key}`. -/
def refut{key}Set : Finset (Fin 266) :=
  insert 265 ({union})

set_option maxRecDepth 400000 in
theorem refut{key}_star :
    (Word.eval refut{key}Word) (265 : Fin 266) ∈ refut{key}Set := by
  decide

set_option maxRecDepth 400000 in
theorem refut{key}_moved :
    ({x} : Fin 266) ∈ refut{key}Set ∧
      (Word.eval refut{key}Word) ({x} : Fin 266) ∉ refut{key}Set := by
  decide
""")

    sub_tables = []
    for rep, nm, rng in ((11, "Point", "subPoint"), (23, "HexA", "subHexA"),
                         (133, "HexB", "subHexB")):
        sub_tables.append(f"""
/-- Words fixing `*` and sending `{rep}` through the `{nm}` suborbit. -/
def sub{nm}Word (x : Fin 266) : Word :=
  match x.val with
{word_table(sub_words[rep])}

set_option maxHeartbeats 1600000 in
-- The generated suborbit table makes this finite reduction kernel-intensive.
set_option maxRecDepth 400000 in
/-- The `{nm}` suborbit words fix `*`. -/
theorem sub{nm}Word_fixes_star :
    ∀ x : Fin 266, x ∈ Graph.{rng} →
      (Word.eval (sub{nm}Word x)) (265 : Fin 266) = 265 := by
  decide

set_option maxHeartbeats 1600000 in
-- The generated suborbit table makes this finite reduction kernel-intensive.
set_option maxRecDepth 400000 in
/-- The `{nm}` suborbit words send `{rep}` to the requested vertex. -/
theorem sub{nm}Word_maps_rep :
    ∀ x : Fin 266, x ∈ Graph.{rng} →
      (Word.eval (sub{nm}Word x)) ({rep} : Fin 266) = x := by
  decide
""")

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.Certificates.Words
import FiniteSimpleGroups.Sporadic.J1.Certificates.Graph

/-!
# Stabilizer-chain certificates

Verified data for the cardinality route with base `*(265), 0, 1` and orbit
sizes `266, 11, 10`, and a six-element final stabilizer:

* the orbit of `*` has size `266` (BFS words over all three generators);
* the stabilizer of `*` moves the matching vertex `0` through the 11
  matching vertices (= the neighbours of `*`; words in the `L211`
  letters);
* the stabilizer of `*, 0` moves the matching vertex `1` through the 10
  other neighbours of `*` (pinned by `pin_orb10`);
* the stabilizer of the full base has exactly the six listed elements
  (`FinalStabilizer.lean` bounds it above; `tailWordList` below bounds it
  below).

The suborbit word tables (`subPointWord`, `subHexAWord`, `subHexBWord`;
the matching suborbit is `levelTwoWord`) and the fourteen refutation
certificates drive the rank-5 transitivity argument of the simplicity
proof.
-/

namespace Sporadic
namespace J1Certificates
namespace StabilizerChain

-- Keep generated certificate commands sequential on memory-constrained hosts.
set_option Elab.async false

open Graph

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product : 266 * 11 * 10 * 6 = 175560 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `*` to `x`. -/
def levelOneWord (x : Fin 266) : Word :=
  match x.val with
{word_table(l1_words)}

/-- Words fixing `*` and sending `0` to any matching vertex. -/
def levelTwoWord (x : Fin 266) : Word :=
  match x.val with
{word_table(l2_words)}

/-- Words fixing `*, 0` and sending `1` through the 10-vertex orbit. -/
def levelThreeWord (x : Fin 266) : Word :=
  match x.val with
{word_table(l3_words)}

/-- The six final-stabilizer words. -/
def tailWordList : List Word :=
  [
{tail_lits}
  ]

set_option maxRecDepth 400000 in
/-- The first-step certificate words send `*` to every vertex. -/
theorem levelOneWord_maps_star_all :
    ∀ x : Fin 266, (Word.eval (levelOneWord x)) (265 : Fin 266) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words fix `*`. -/
theorem levelTwoWord_fixes_star_all :
    ∀ x : Fin 266, x ∈ nbrs 265 →
      (Word.eval (levelTwoWord x)) (265 : Fin 266) = 265 := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words send `0` to the requested vertex. -/
theorem levelTwoWord_maps_0_all :
    ∀ x : Fin 266, x ∈ nbrs 265 →
      (Word.eval (levelTwoWord x)) (0 : Fin 266) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `*`. -/
theorem levelThreeWord_fixes_star_all :
    ∀ x : Fin 266, x ∈ nbrs 265 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (265 : Fin 266) = 265 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `0`. -/
theorem levelThreeWord_fixes_0_all :
    ∀ x : Fin 266, x ∈ nbrs 265 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (0 : Fin 266) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words send `1` to the requested vertex. -/
theorem levelThreeWord_maps_1_all :
    ∀ x : Fin 266, x ∈ nbrs 265 → x ≠ 0 →
      (Word.eval (levelThreeWord x)) (1 : Fin 266) = x := by
  decide

set_option maxRecDepth 400000 in
theorem tailWordList_length : tailWordList.length = 6 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `*`. -/
theorem tailWordList_fixes_star :
    ∀ w ∈ tailWordList, (Word.eval w) (265 : Fin 266) = 265 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `0`. -/
theorem tailWordList_fixes_0 :
    ∀ w ∈ tailWordList, (Word.eval w) (0 : Fin 266) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `1`. -/
theorem tailWordList_fixes_1 :
    ∀ w ∈ tailWordList, (Word.eval w) (1 : Fin 266) = 1 := by
  decide

set_option maxHeartbeats 1600000 in
-- The pairwise-distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The evaluations of the six tail words are pairwise distinct. -/
theorem tailWordList_evals_nodup :
    (tailWordList.map Word.eval).Nodup := by
  decide

/-! ## Suborbit word tables (for the rank-5 simplicity argument) -/
{"".join(sub_tables)}
/-! ## Refutation certificates for the fourteen proper suborbit unions -/
{"".join(refut_sections)}
end StabilizerChain
end J1Certificates
end Sporadic
"""
    assert re.search(r"Gen\.e[12](?:Inv)?", text) is None
    (J1DIR / "Certificates" / "StabilizerChain.lean").write_text(text)


def gen_final(rels, stab_tail):
    base = {STAR: STAR, 0: 0, 1: 1}
    SUFF = {0: "", 1: "2", 2: "4"}
    HPRES = {0: "hpres", 1: "hpres2", 2: "hpres4"}

    lemmas = []
    kcount = [0]

    def verify_cert(img, mems, notmems, excl, targets):
        """The emitted Lean implication must hold standalone over Fin N."""
        for w in range(N):
            if all(w in rels[r][img[u]] for (u, r) in mems) \
                    and all(w not in rels[r][img[u]] for (u, r) in notmems) \
                    and all(w != img[u] for u in excl) \
                    and w not in targets:
                return False
        return True

    def lean_pin(v, img, known, target_set, budget):
        """Greedy hypothesis selection with the emitted (Lean) semantics:
        a `not` hypothesis removes only `nbrsK (img u)`, never `img u`
        itself; explicit exclusions handle the image points."""
        mems, notmems = [], []
        used = set()
        while True:
            lean_cur = set(range(N))
            for (u, r) in mems:
                lean_cur &= rels[r][img[u]]
            for (u, r) in notmems:
                lean_cur -= rels[r][img[u]]
            excl = [u for u in known
                    if img[u] in lean_cur and img[u] not in target_set]
            leftover = lean_cur - {img[u] for u in excl} - target_set
            if not leftover and len(mems) + len(notmems) + len(excl) <= budget:
                return mems, notmems, excl
            best = None
            for u in known:
                for r in range(len(rels)):
                    if (u, r) in used:
                        continue
                    if v in rels[r][u]:
                        red = lean_cur & rels[r][img[u]]
                        kind = "mem"
                    else:
                        red = lean_cur - rels[r][img[u]]
                        kind = "not"
                    if len(red) < len(lean_cur) and (best is None
                                                     or len(red) < len(best[0])):
                        best = (red, (u, r), kind)
            if best is None or len(mems) + len(notmems) >= budget - 1:
                return None
            _, ur, kind = best
            used.add(ur)
            (mems if kind == "mem" else notmems).append(ur)

    def pin_general(v, img, target_set):
        res = lean_pin(v, img, list(img), target_set, 6)
        assert res is not None, "split pin failed"
        mems, notmems, excl = res
        assert verify_cert(img, mems, notmems, excl, target_set), \
            ("invalid split certificate", v)
        return mems, notmems, excl

    def full_cands(img):
        cands = {}
        for v in range(N):
            if v in img:
                continue
            c = set(range(N)) - set(img.values())
            for u in img:
                for r in range(len(rels)):
                    if v in rels[r][u]:
                        c &= rels[r][img[u]]
                    else:
                        c -= rels[r][img[u]]
            cands[v] = c
        return cands

    def forced_steps_partial(images):
        """Incremental-candidate version: maintains, for every unassigned
        vertex, its full candidate set, updating on each assignment."""
        img = dict(images)
        steps = []
        cands = full_cands(img)
        skipped = set()
        while True:
            pick = None
            for v in sorted(cands):
                if v in skipped:
                    continue
                if len(cands[v]) == 1:
                    pick = v
                    break
            if pick is None:
                break
            v = pick
            target = next(iter(cands[v]))
            res = lean_pin(v, img, list(img), {target}, 6)
            if res is None:
                skipped.add(v)
                continue
            mems, notmems, excl = res
            assert verify_cert(img, mems, notmems, excl, {target}), \
                ("invalid step certificate", v, target)
            steps.append((v, target, mems, notmems, excl))
            img[v] = target
            del cands[v]
            for w in list(cands):
                c = cands[w]
                for r in range(len(rels)):
                    if w in rels[r][v]:
                        c = c & rels[r][target]
                    else:
                        c = c - rels[r][target]
                c = c - {target}
                cands[w] = c
            skipped.clear()
        return steps, img

    def hyp_arg(entry, kind, hname):
        if kind == "excl":
            u = entry
            return (f"w ≠ {hname[u][1]}",
                    f"(ne_of_value π {hname[u][0]} (by decide))")
        (u, r) = entry
        s = SUFF[r]
        hp = HPRES[r]
        if kind == "mem":
            return (f"w ∈ nbrs{s} {hname[u][1]}",
                    f"(mem_nbrs{s}_map π {hp} {hname[u][0]} (by decide))")
        return (f"w ∉ nbrs{s} {hname[u][1]}",
                f"(not_mem_nbrs{s}_map π {hp} {hname[u][0]} (by decide))")

    def emit_steps(steps, hname, proof, indent):
        for (v, target, mems, notmems, excl) in steps:
            kcount[0] += 1
            k = kcount[0]
            hyps, args = [], []
            for ur in mems:
                h, a = hyp_arg(ur, "mem", hname)
                hyps.append(h)
                args.append(a)
            for ur in notmems:
                h, a = hyp_arg(ur, "not", hname)
                hyps.append(h)
                args.append(a)
            for u in excl:
                h, a = hyp_arg(u, "excl", hname)
                hyps.append(h)
                args.append(a)
            assert len(hyps) <= 6
            stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 266,", "      ",
                              tail=f" → w = {target} := by")
            lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n  decide\n")
            body = wrap_chain(args, "", f"{indent}  stepQ_{k} _", indent + "    ")
            proof.append(f"{indent}have hv{v} : π {v} = {target} :=\n{body}")
            hname[v] = (f"hv{v}", str(target))

    leaves = []

    def explore(images, hname, proof, indent, depth):
        img = dict(images)
        steps, img = forced_steps_partial(img)
        emit_steps(steps, hname, proof, indent)
        if len(img) == N:
            leaves.append((tuple(img[v] for v in range(N)), proof, indent,
                           dict(hname)))
            return
        allc = full_cands(img)
        best_v = min(allc, key=lambda v: len(allc[v]))
        cands = sorted(allc[best_v])
        mems, notmems, excl = pin_general(best_v, img, set(cands))
        kcount[0] += 1
        k = kcount[0]
        hyps, args = [], []
        for ur in mems:
            h, a = hyp_arg(ur, "mem", hname)
            hyps.append(h)
            args.append(a)
        for ur in notmems:
            h, a = hyp_arg(ur, "not", hname)
            hyps.append(h)
            args.append(a)
        for u in excl:
            h, a = hyp_arg(u, "excl", hname)
            hyps.append(h)
            args.append(a)
        assert len(hyps) <= 6, len(hyps)
        concl = (" ∨ ".join(f"w = {c}" for c in cands)
                 if cands else "False")
        stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 266,", "      ",
                          tail=f" → {concl} := by")
        lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n  decide\n")
        body = wrap_chain(args, "", f"{indent}  stepQ_{k} (π {best_v})",
                          indent + "    ")
        if not cands:
            proof.append(f"{indent}have hfalse{k} : False :=\n{body}")
            proof.append(f"{indent}exact hfalse{k}.elim")
            return
        proof.append(f"{indent}have hsplit{depth} : "
                     + " ∨ ".join(f"π {best_v} = {c}" for c in cands)
                     + f" :=\n{body}")
        pat = " | ".join(f"hv{best_v}" for _ in cands)
        proof.append(f"{indent}rcases hsplit{depth} with {pat}")
        branches = []
        for c in cands:
            bproof = []
            hn = dict(hname)
            hn[best_v] = (f"hv{best_v}", str(c))
            img2b = dict(img)
            img2b[best_v] = c
            explore(img2b, hn, bproof, indent + "  ", depth + 1)
            branches.append(bproof)
        proof.append((indent, branches))

    hname0 = {STAR: ("h265", "265"), 0: ("h0", "0"), 1: ("h1", "1")}
    proof0 = []
    explore(dict(base), hname0, proof0, "  ", 0)

    leaf_perms = [perm for perm, _, _, _ in leaves]
    assert len(leaf_perms) == len(set(leaf_perms))
    assert set(leaf_perms) == set(stab_tail)

    q_index = {p: i for i, p in enumerate(stab_tail)}
    ntail = len(stab_tail)

    def leaf_ending(perm, hname, indent):
        lines = []
        i = q_index[perm]
        lines.append(f"{indent}have heq : π = tailComp{i} := by")
        lines.append(f"{indent}  apply Equiv.ext")
        lines.append(f"{indent}  intro x")
        lines.append(f"{indent}  fin_cases x")
        for x in range(N):
            lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
        inj = "Or.inl heq" if i < ntail - 1 else "heq"
        for _ in range(i):
            inj = f"Or.inr ({inj})"
        lines.append(f"{indent}exact {inj}")
        return lines

    tail_defs = []
    for i, p in enumerate(stab_tail):
        tail_defs.append(f"""
/-- Final-stabilizer element {i}. -/
def tailComp{i} : Perm266 :=
  {formperm_product(p)}
""")

    for (perm, proof, indent, hname) in leaves:
        proof.extend(leaf_ending(perm, hname, indent))

    def render(proof, out):
        for item in proof:
            if isinstance(item, str):
                out.append(item)
            else:
                indent, branches = item
                for b in branches:
                    out.append(f"{indent}·")
                    sub = []
                    render(b, sub)
                    out.extend(sub)

    body_lines = []
    render(proof0, body_lines)
    body = "\n".join(body_lines)

    disj = " ∨ ".join(f"π = tailComp{i}" for i in range(ntail))
    if len(disj) > 90:  # wrap the conclusion within the 100-char limit
        parts = [f"π = tailComp{i}" for i in range(ntail)]
        half = (len(parts) + 1) // 2
        disj = (" ∨ ".join(parts[:half]) + " ∨\n      "
                + " ∨ ".join(parts[half:]))

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.Certificates.Graph

/-!
# The final stabilizer certificate

This file proves that a degree-266 permutation preserving each of the three
committed relations (`nbrs`, `nbrs2`, and `nbrs4`) and fixing the base
`265, 0, 1` is one of the six listed group elements.  Every generator is
separately certified to preserve all three relations, so this is the upper
bound needed for the generated subgroup's final stabilizer.  No parity
certificate is used.

All propagation steps are Lean-checked `decide` certificates generated by
`scripts/build_j1.py`.
-/

namespace Sporadic
namespace J1Certificates
namespace FinalStabilizer

-- Keep generated certificate commands sequential on memory-constrained hosts.
set_option Elab.async false

open Graph

-- The propagation step certificates unfold the 266-entry neighbour table.
set_option maxRecDepth 200000
{"".join(tail_defs)}
{chr(10).join(lemmas)}
set_option maxHeartbeats 102400000 in
-- The six-leaf forced propagation is elaboration-heavy.
/--
Any degree-266 permutation that preserves all three committed relations and
fixes `265, 0, 1` is one of the six final-stabilizer elements.
-/
theorem fixed_base_cases (π : Perm266)
    (hpres : PreservesNbrs π) (hpres2 : PreservesNbrs2 π)
    (hpres4 : PreservesNbrs4 π)
    (h265 : π 265 = 265) (h0 : π 0 = 0) (h1 : π 1 = 1) :
    {disj} := by
{body}

set_option maxRecDepth 400000 in
/-- The first tail element is the identity. -/
theorem tailComp0_eq_one : tailComp0 = 1 := by
  apply Equiv.ext
  decide

end FinalStabilizer
end J1Certificates
end Sporadic
"""
    assert re.search(r"→\s*:=\s*by", text) is None
    assert re.search(r":\s*:=", text) is None
    assert not any(
        line.lstrip().startswith("rcases ") and line.rstrip().endswith(" with")
        for line in text.splitlines()
    )
    (J1DIR / "Certificates" / "FinalStabilizer.lean").write_text(text)
    return len(leaves)


def gen_families(matchfam, hexA, hexB, data):
    letters = {"e1": data["e1"], "e1Inv": pinv(data["e1"]),
               "e2": data["e2"], "e2Inv": pinv(data["e2"])}
    letter_perm = {"e1": "l211e1", "e1Inv": "l211e1⁻¹",
                   "e2": "l211e2", "e2Inv": "l211e2⁻¹"}

    match_lits = []
    for m in matchfam:
        prs = ["{" + f"{x}, {y}" + "}" for (x, y) in m]
        lit = "    ({" + ", ".join(prs) + "} : Finset (Finset (Fin 12)))"
        match_lits.append(lit)
    match_body = ",\n".join(match_lits)

    hexA_lits = ",\n".join("    " + fin_lit(h, n=12) for h in hexA)
    hexB_lits = ",\n".join("    " + fin_lit(h, n=12) for h in hexB)

    midx = {m: i for i, m in enumerate(matchfam)}
    hAidx = {h: i for i, h in enumerate(hexA)}
    hBidx = {h: i for i, h in enumerate(hexB)}

    def idxlist(nums):
        toks = [str(x) for x in nums]
        return wrap_chain(toks, ",", "  [", "   ", tail="]")

    tabs = []
    for lname in ["e1", "e1Inv", "e2", "e2Inv"]:
        g = letters[lname]
        m_tab = [midx[m_img(g, m)] for m in matchfam]
        a_tab = [hAidx[h_img(g, h)] for h in hexA]
        b_tab = [hBidx[h_img(g, h)] for h in hexB]
        tabs.append((lname, m_tab, a_tab, b_tab))

    parts = [f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.L211.Basic

/-!
# The three L211-invariant families behind the Livingstone graph

A distinguished 11-orbit of perfect matchings of `P¹(F11)` (each matching
a set of six 2-subsets of `Fin 12`) and two distinguished hexad orbits
(110 and 132 six-subsets).  `L211` acts on all three by taking images;
the index certificates below make these actions available to the
Lean-side construction of the 266-vertex representation
`χ : L211 →* Perm266`.
-/

namespace Sporadic
namespace J1Certificates
namespace Families

-- Keep generated certificate commands sequential on memory-constrained hosts.
set_option Elab.async false

open L211

/-- The 11 matchings. -/
def matchList : List (Finset (Finset (Fin 12))) :=
  [
{match_body}
  ]

set_option maxRecDepth 400000 in
theorem matchList_length : matchList.length = 11 := by
  decide

set_option maxHeartbeats 3200000 in
-- The 11-matching distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
theorem matchList_nodup : matchList.Nodup := by
  decide +kernel

/-- The matching with index `i` (proof-free indexing). -/
def matchAt (i : Fin 11) : Finset (Finset (Fin 12)) :=
  matchList.getD i.1 ∅

theorem matchAt_eq_getElem (i : Fin 11) :
    matchAt i = matchList[i.1]'(by rw [matchList_length]; exact i.2) := by
  rw [matchAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [matchList_length]; exact i.2)]
  rfl

/-- The matchings as a finset. -/
def matchings : Finset (Finset (Finset (Fin 12))) :=
  matchList.toFinset

theorem matchAt_mem (i : Fin 11) : matchAt i ∈ matchings := by
  rw [matchings, matchAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_matchList_exists_at {{F : Finset (Finset (Fin 12))}}
    (hF : F ∈ matchList) : ∃ i : Fin 11, F = matchAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hF
  have hn' : n < 11 := by rwa [matchList_length] at hn
  exact ⟨⟨n, hn'⟩, (matchAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The 110 hexads of the first family. -/
def hexAList : List (Finset (Fin 12)) :=
  [
{hexA_lits}
  ]

set_option maxRecDepth 400000 in
theorem hexAList_length : hexAList.length = 110 := by
  decide

set_option maxHeartbeats 6400000 in
-- The 110-hexad distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
theorem hexAList_nodup : hexAList.Nodup := by
  decide +kernel

/-- The first-family hexad with index `i` (proof-free indexing). -/
def hexAAt (i : Fin 110) : Finset (Fin 12) :=
  hexAList.getD i.1 ∅

theorem hexAAt_eq_getElem (i : Fin 110) :
    hexAAt i = hexAList[i.1]'(by rw [hexAList_length]; exact i.2) := by
  rw [hexAAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hexAList_length]; exact i.2)]
  rfl

/-- The first hexad family as a finset. -/
def hexAs : Finset (Finset (Fin 12)) :=
  hexAList.toFinset

theorem hexAAt_mem (i : Fin 110) : hexAAt i ∈ hexAs := by
  rw [hexAs, hexAAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_hexAList_exists_at {{B : Finset (Fin 12)}}
    (hB : B ∈ hexAList) : ∃ i : Fin 110, B = hexAAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hB
  have hn' : n < 110 := by rwa [hexAList_length] at hn
  exact ⟨⟨n, hn'⟩, (hexAAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The 132 hexads of the second family. -/
def hexBList : List (Finset (Fin 12)) :=
  [
{hexB_lits}
  ]

set_option maxRecDepth 400000 in
theorem hexBList_length : hexBList.length = 132 := by
  decide

set_option maxHeartbeats 6400000 in
-- The 132-hexad distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
theorem hexBList_nodup : hexBList.Nodup := by
  decide +kernel

/-- The second-family hexad with index `i` (proof-free indexing). -/
def hexBAt (i : Fin 132) : Finset (Fin 12) :=
  hexBList.getD i.1 ∅

theorem hexBAt_eq_getElem (i : Fin 132) :
    hexBAt i = hexBList[i.1]'(by rw [hexBList_length]; exact i.2) := by
  rw [hexBAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hexBList_length]; exact i.2)]
  rfl

/-- The second hexad family as a finset. -/
def hexBs : Finset (Finset (Fin 12)) :=
  hexBList.toFinset

theorem hexBAt_mem (i : Fin 132) : hexBAt i ∈ hexBs := by
  rw [hexBs, hexBAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_hexBList_exists_at {{B : Finset (Fin 12)}}
    (hB : B ∈ hexBList) : ∃ i : Fin 132, B = hexBAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hB
  have hn' : n < 132 := by rwa [hexBList_length] at hn
  exact ⟨⟨n, hn'⟩, (hexBAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The image of a hexad (or any subset) under a degree-12 permutation. -/
def hexMap (g : Perm12) (s : Finset (Fin 12)) : Finset (Fin 12) :=
  s.image g

/-- The image of a matching. -/
def matchMap (g : Perm12) (F : Finset (Finset (Fin 12))) :
    Finset (Finset (Fin 12)) :=
  F.image (hexMap g)

@[simp]
theorem hexMap_one (s : Finset (Fin 12)) : hexMap (1 : Perm12) s = s := by
  ext x
  simp [hexMap]

@[simp]
theorem hexMap_mul (g h : Perm12) (s : Finset (Fin 12)) :
    hexMap (g * h) s = hexMap g (hexMap h s) := by
  ext x
  simp [hexMap]

@[simp]
theorem matchMap_one (F : Finset (Finset (Fin 12))) :
    matchMap (1 : Perm12) F = F := by
  ext s
  simp [matchMap]

@[simp]
theorem matchMap_mul (g h : Perm12) (F : Finset (Finset (Fin 12))) :
    matchMap (g * h) F = matchMap g (matchMap h F) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [hexMap_mul]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ht)
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [← hexMap_mul]
    exact Finset.mem_image_of_mem _ hu

/-- A permutation preserves the three families. -/
def PreservesFamilies (g : Perm12) : Prop :=
  ((∀ F ∈ matchList, matchMap g F ∈ matchings) ∧
    (∀ F ∈ matchList, matchMap g⁻¹ F ∈ matchings)) ∧
  ((∀ s ∈ hexAList, hexMap g s ∈ hexAs) ∧
    (∀ s ∈ hexAList, hexMap g⁻¹ s ∈ hexAs)) ∧
  ((∀ s ∈ hexBList, hexMap g s ∈ hexBs) ∧
    (∀ s ∈ hexBList, hexMap g⁻¹ s ∈ hexBs))
"""]
    for (lname, m_tab, a_tab, b_tab) in tabs:
        nm = lname[0].upper() + lname[1:]
        parts.append(f"""
/-- Matching-index certificate for `{letter_perm[lname]}`. -/
def matchIdx{nm} : List (Fin 11) :=
{idxlist(m_tab)}

/-- First-family hexad-index certificate for `{letter_perm[lname]}`. -/
def hexAIdx{nm} : List (Fin 110) :=
{idxlist(a_tab)}

/-- Second-family hexad-index certificate for `{letter_perm[lname]}`. -/
def hexBIdx{nm} : List (Fin 132) :=
{idxlist(b_tab)}

set_option maxHeartbeats 6400000 in
-- The 11-matching image certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
theorem matchMap_{lname} :
    ∀ i : Fin 11, matchMap ({letter_perm[lname]}) (matchAt i) =
      matchAt (matchIdx{nm}.getD i.1 0) := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- The 110-hexad image certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
theorem hexAMap_{lname} :
    ∀ i : Fin 110, hexMap ({letter_perm[lname]}) (hexAAt i) =
      hexAAt (hexAIdx{nm}.getD i.1 0) := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- The 132-hexad image certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
theorem hexBMap_{lname} :
    ∀ i : Fin 132, hexMap ({letter_perm[lname]}) (hexBAt i) =
      hexBAt (hexBIdx{nm}.getD i.1 0) := by
  decide +kernel
""")
    parts.append("""
theorem forall_match_of_at (g : Perm12) (idx : List (Fin 11))
    (h : ∀ i : Fin 11, matchMap g (matchAt i) = matchAt (idx.getD i.1 0)) :
    ∀ F ∈ matchList, matchMap g F ∈ matchings := by
  intro F hF
  obtain ⟨i, rfl⟩ := mem_matchList_exists_at hF
  rw [h i]
  exact matchAt_mem _

theorem forall_hexA_of_at (g : Perm12) (idx : List (Fin 110))
    (h : ∀ i : Fin 110, hexMap g (hexAAt i) = hexAAt (idx.getD i.1 0)) :
    ∀ s ∈ hexAList, hexMap g s ∈ hexAs := by
  intro s hs
  obtain ⟨i, rfl⟩ := mem_hexAList_exists_at hs
  rw [h i]
  exact hexAAt_mem _

theorem forall_hexB_of_at (g : Perm12) (idx : List (Fin 132))
    (h : ∀ i : Fin 132, hexMap g (hexBAt i) = hexBAt (idx.getD i.1 0)) :
    ∀ s ∈ hexBList, hexMap g s ∈ hexBs := by
  intro s hs
  obtain ⟨i, rfl⟩ := mem_hexBList_exists_at hs
  rw [h i]
  exact hexBAt_mem _

theorem mem_matchList_of_mem {F : Finset (Finset (Fin 12))}
    (h : F ∈ matchings) : F ∈ matchList :=
  List.mem_toFinset.mp h

theorem mem_hexAList_of_mem {s : Finset (Fin 12)} (h : s ∈ hexAs) :
    s ∈ hexAList :=
  List.mem_toFinset.mp h

theorem mem_hexBList_of_mem {s : Finset (Fin 12)} (h : s ∈ hexBs) :
    s ∈ hexBList :=
  List.mem_toFinset.mp h

theorem preservesFamilies_one : PreservesFamilies 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> intro s hs <;>
    simp only [inv_one, hexMap_one, matchMap_one] <;>
    exact List.mem_toFinset.mpr hs

theorem preservesFamilies_mul {g h : Perm12}
    (hg : PreservesFamilies g) (hh : PreservesFamilies h) :
    PreservesFamilies (g * h) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro F hF
    rw [matchMap_mul]
    exact hg.1.1 _ (mem_matchList_of_mem (hh.1.1 F hF))
  · intro F hF
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, matchMap_mul]
    exact hh.1.2 _ (mem_matchList_of_mem (hg.1.2 F hF))
  · intro s hs
    rw [hexMap_mul]
    exact hg.2.1.1 _ (mem_hexAList_of_mem (hh.2.1.1 s hs))
  · intro s hs
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, hexMap_mul]
    exact hh.2.1.2 _ (mem_hexAList_of_mem (hg.2.1.2 s hs))
  · intro s hs
    rw [hexMap_mul]
    exact hg.2.2.1 _ (mem_hexBList_of_mem (hh.2.2.1 s hs))
  · intro s hs
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, hexMap_mul]
    exact hh.2.2.2 _ (mem_hexBList_of_mem (hg.2.2.2 s hs))

theorem preservesFamilies_inv {g : Perm12}
    (hg : PreservesFamilies g) : PreservesFamilies g⁻¹ := by
  refine ⟨⟨hg.1.2, ?_⟩, ⟨hg.2.1.2, ?_⟩, hg.2.2.2, ?_⟩
  · simpa using hg.1.1
  · simpa using hg.2.1.1
  · simpa using hg.2.2.1

/-- Every element of `L211Subgroup` preserves the three families. -/
theorem L211_preserves_families {g : Perm12} (hg : g ∈ L211Subgroup) :
    PreservesFamilies g := by
  refine Subgroup.closure_induction
    (p := fun x _ => PreservesFamilies x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨forall_match_of_at _ _ matchMap_e1,
          forall_match_of_at _ _ matchMap_e1Inv⟩,
        ⟨forall_hexA_of_at _ _ hexAMap_e1,
          forall_hexA_of_at _ _ hexAMap_e1Inv⟩,
        forall_hexB_of_at _ _ hexBMap_e1,
        forall_hexB_of_at _ _ hexBMap_e1Inv⟩
    · exact ⟨⟨forall_match_of_at _ _ matchMap_e2,
          forall_match_of_at _ _ matchMap_e2Inv⟩,
        ⟨forall_hexA_of_at _ _ hexAMap_e2,
          forall_hexA_of_at _ _ hexAMap_e2Inv⟩,
        forall_hexB_of_at _ _ hexBMap_e2,
        forall_hexB_of_at _ _ hexBMap_e2Inv⟩
  · exact preservesFamilies_one
  · intro x y _ _ hx hy
    exact preservesFamilies_mul hx hy
  · intro x _ hx
    exact preservesFamilies_inv hx

end Families
end J1Certificates
end Sporadic
""")
    (J1DIR / "Certificates" / "Families.lean").write_text("".join(parts))


if __name__ == "__main__":
    main()

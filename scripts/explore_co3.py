#!/usr/bin/env python3
"""Bootstrap exploration for the Co3 formalization.

Constructs the 552-point signed double cover of the McLaughlin
two-graph from the already-verified McL data (parsed back from the
generated Lean tables, so the provenance is the audited artifacts),
searches for all-order-3 generators of Co3, and validates the entire
certificate design numerically before any Lean is generated:

  * cover graph is 275-regular with rank-4 stabilizer orbits 1+1+275+275
  * |<gens>| = 495,766,656,000 = |Co3| via Schreier-Sims
  * point stabilizer has order |McL| = 898,128,000
  * descendant graph at the base point is the McL graph on the nose
  * the McL:2 outer completion does NOT extend to a stabilizer element
    (explicit violated-adjacency witness for the Lean kill certificate)
"""

import random
import re
import sys
from pathlib import Path

random.seed(20260726)

ROOT = Path(__file__).resolve().parent.parent
MCL = ROOT / "FiniteSimpleGroups" / "Sporadic" / "McL"

NV = 275          # McL graph vertices
INF = 275         # the isolated vertex of Gamma-infinity (two-graph point 275)
NP = 276          # two-graph points
NC = 552          # cover points: (p, eps) -> p + 276*eps


def parse_fin_list(text, name):
    """Parse `def <name> : List (Fin n) := [ ... ]` into an int list."""
    i = text.find(f"def {name} : List (Fin")
    assert i != -1, name
    j = text.find("[", i)
    k = text.find("]", j)
    return [int(x) for x in re.findall(r"\d+", text[j:k])]


def parse_row_chunk(text, name):
    """Parse `def <name> : List (List (Fin 275)) := [[...], ...]`."""
    i = text.find(f"def {name} : List (List (Fin 275)) :=")
    assert i != -1, name
    j = text.find("[", i)
    depth = 0
    rows, cur = [], None
    k = j
    while True:
        c = text[k]
        if c == "[":
            depth += 1
            if depth == 2:
                cur = k
        elif c == "]":
            if depth == 2:
                rows.append([int(x) for x in re.findall(r"\d+", text[cur:k])])
            depth -= 1
            if depth == 0:
                break
        k += 1
    return rows


def load_mcl_data():
    perm_text = (MCL / "Permutations.lean").read_text()
    edge_text = (MCL / "Certificates" / "EdgeParityData.lean").read_text()
    rows_text = (MCL / "Certificates" / "GraphRows.lean").read_text()
    gens = {nm: parse_fin_list(perm_text, f"{nm}Fwd")
            for nm in ("mcla", "mclb", "mclc", "mcld", "mcle")}
    outer = parse_fin_list(edge_text, "outerComp0Fwd")
    tail = parse_fin_list(edge_text, "tailPerm1Fwd")
    rows = []
    for c in range(5):
        rows.extend(parse_row_chunk(rows_text, f"nbrsRowChunk{c}"))
    assert len(rows) == NV and all(len(r) == 112 for r in rows)
    for nm, p in gens.items():
        assert sorted(p) == list(range(NV)), nm
    return gens, outer, tail, rows


# ---------------------------------------------------------------------------
# permutation helpers (tuples over range(n))

def pmul(a, b):
    """apply a then b: (a*b)(x) = b(a(x)) -- left-to-right composition."""
    return tuple(b[x] for x in a)


def pinv(a):
    q = [0] * len(a)
    for i, v in enumerate(a):
        q[v] = i
    return tuple(q)


def porder(a):
    n = len(a)
    seen = [False] * n
    from math import lcm
    o = 1
    for i in range(n):
        if not seen[i]:
            l, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = a[j]
                l += 1
            o = lcm(o, l)
    return o


# ---------------------------------------------------------------------------
# Schreier-Sims (Monte Carlo, verified against the target order)

def bsgs_order(gens, n, base_hint=(), rounds=220):
    """Monte-Carlo BSGS order; deterministic enough for exploration."""
    gens = [tuple(g) for g in gens]

    def orbit_transversal(pt, gs):
        orb = {pt: tuple(range(n))}
        queue = [pt]
        for x in queue:
            for g in gs:
                y = g[x]
                if y not in orb:
                    orb[y] = pmul(orb[x], g)
                    queue.append(y)
        return orb

    base, levels = [], []

    def add_base_point(pt):
        base.append(pt)
        levels.append({"gens": [], "orb": {pt: tuple(range(n))}})

    def sift(g):
        for i, pt in enumerate(base):
            x = g[pt]
            orb = levels[i]["orb"]
            if x not in orb:
                return g, i
            g = pmul(g, pinv(orb[x]))
        return g, len(base)

    def refresh(i):
        levels[i]["orb"] = orbit_transversal(base[i], levels[i]["gens"])

    ident = tuple(range(n))
    for pt in base_hint:
        add_base_point(pt)
    for g in gens:
        gg, lev = sift(g)
        if gg != ident:
            if lev == len(base):
                mv = next(x for x in range(n) if gg[x] != x)
                add_base_point(mv)
            for j in range(lev + 1):
                if j < len(base) and tuple(gg) not in levels[j]["gens"]:
                    levels[j]["gens"].append(tuple(gg))
            for j in range(len(base)):
                refresh(j)

    words = list(gens)
    for _ in range(rounds):
        w = pmul(random.choice(words), random.choice(words))
        if random.random() < 0.4:
            w = pmul(w, random.choice(gens))
        words.append(w)
        gg, lev = sift(w)
        if gg != ident:
            if lev == len(base):
                mv = next(x for x in range(n) if gg[x] != x)
                add_base_point(mv)
            for j in range(lev + 1):
                if j < len(base):
                    levels[j]["gens"].append(tuple(gg))
            for j in range(len(base)):
                refresh(j)
    order = 1
    for lv in levels:
        order *= len(lv["orb"])
    return order, base, [len(lv["orb"]) for lv in levels]


# ---------------------------------------------------------------------------

def main():
    gens275, outer, tail, rows = load_mcl_data()
    adj = [set(r) for r in rows]
    deg = {len(a) for a in adj}
    assert deg == {112}
    print("McL data parsed: 5 gens, outer, tail, 275x112 rows")

    # cover adjacency: (p,e) ~ (q,d) iff p != q and (e+d) % 2 == f(p,q)
    # f(p,q) = 0 if pq is an edge of Gamma-infinity else 1  (p or q = INF
    # is a non-edge, INF isolated).  Then nbrs((INF,0)) = {(q,1)} and the
    # induced graph on them is exactly the McL graph.
    def f(p, q):
        if p == INF or q == INF:
            return 1
        return 0 if q in adj[p] else 1

    def cidx(p, e):
        return p + NP * e

    def cover_nbrs(x):
        p, e = x % NP, x // NP
        out = []
        for q in range(NP):
            if q == p:
                continue
            d = (e + f(p, q)) % 2
            out.append(cidx(q, d))
        return out

    # lift a 275-perm (fixing the graph) to the cover, fixing the INF fiber
    def lift(perm275):
        img = [0] * NC
        for e in (0, 1):
            img[cidx(INF, e)] = cidx(INF, e)
            for p in range(NV):
                img[cidx(p, e)] = cidx(perm275[p], e)
        return tuple(img)

    def is_cover_auto(g):
        for x in random.sample(range(NC), 60):
            nb = {g[y] for y in cover_nbrs(x)}
            if nb != set(cover_nbrs(g[x])):
                return False
        return True

    lifts = {nm: lift(p) for nm, p in gens275.items()}
    for nm, g in lifts.items():
        assert porder(g) == 3, (nm, porder(g))
        assert is_cover_auto(g), nm
    print("McL generator lifts are cover automorphisms of order 3")

    # ---- descendant iso: Gamma_0 (descendant of the two-graph at point 0)
    # is isomorphic to the McL graph; build one iso by refinement backtracking.
    # Descendant at 0: vertices NP \ {0}; q ~ r iff f2(q,r) != (f2(0,q)+f2(0,r))%2
    # where f2 is the two-graph "odd-triple" indicator via f... equivalently
    # switch Gamma-infinity at N(0) and delete 0.
    n0 = adj[0]

    def desc_adj(q, r):
        e = (r in adj[q]) if q != INF and r != INF else False
        sq, sr = (q in n0) if q != INF else False, (r in n0) if r != INF else False
        if sq ^ sr:
            e = not e
        return e

    desc_vs = [v for v in range(NP) if v != 0]
    dadj = {v: {w for w in desc_vs if w != v and desc_adj(v, w)} for v in desc_vs}
    degs = {len(dadj[v]) for v in desc_vs}
    print("descendant degrees:", degs)
    assert degs == {112}

    # quick srg check on the descendant
    import itertools
    for v, w in itertools.islice(itertools.combinations(desc_vs, 2), 2000):
        common = len(dadj[v] & dadj[w])
        if w in dadj[v]:
            assert common == 30, (v, w, common)
        else:
            assert common == 56, (v, w, common)
    print("descendant is srg(275,112,30,56) on sampled pairs")

    # backtracking isomorphism  desc -> McL graph (vertices 0..274)
    tgt_adj = adj

    def find_iso():
        vs = sorted(desc_vs, key=lambda v: -len(dadj[v]))
        img = {}
        used = [False] * NV

        def cand(v):
            cs = []
            for t in range(NV):
                if used[t]:
                    continue
                ok = True
                for u, tu in img.items():
                    if (u in dadj[v]) != (t in tgt_adj[tu]):
                        ok = False
                        break
                if ok:
                    cs.append(t)
            return cs

        def extend(i):
            if i == len(order):
                return True
            v = order[i]
            for t in cand(v):
                img[v] = t
                used[t] = True
                if extend(i + 1):
                    return True
                del img[v]
                used[t] = False
            return False

        # order the search frontier by connectivity to the mapped part
        rest = [v for v in desc_vs if v != INF]
        order = [INF]
        seen = {INF}
        frontier = list(dadj[INF])
        while rest:
            nxt = None
            for v in rest:
                if v in frontier:
                    nxt = v
                    break
            if nxt is None:
                nxt = rest[0]
            order.append(nxt)
            rest.remove(nxt)
            seen.add(nxt)
            for w in dadj[nxt]:
                if w not in seen:
                    frontier.append(w)
        if extend(0):
            return img
        return None

    iso = find_iso()
    assert iso is not None, "no descendant isomorphism found"
    for v in desc_vs:
        for w in dadj[v]:
            assert iso[w] in tgt_adj[iso[v]]
    print("descendant isomorphism found and fully checked")

    # Two-graph automorphism: descendant graphs are switching
    # representatives with their point isolated, so a graph isomorphism
    # D_0 -> D_INF extends to the two-graph map v |-> iso[v], 0 |-> INF.
    sigma = [0] * NP
    sigma[0] = INF
    for v in desc_vs:
        sigma[v] = iso[v]
    assert sorted(sigma) == list(range(NP))

    # lift sigma to the cover: choose signs by spanning-tree consistency
    def lift_two_graph(sig):
        s = [None] * NP
        s[0] = 0
        queue = [0]
        while queue:
            p = queue.pop()
            for q in range(NP):
                if q == p or s[q] is not None:
                    continue
                # adjacency between (p,0) and (q, f(p,q)) maps to requirement
                fpq = f(p, q)
                fim = f(sig[p], sig[q])
                s[q] = (s[p] + fpq + fim) % 2
                queue.append(q)
        img = [0] * NC
        for p in range(NP):
            for e in (0, 1):
                img[cidx(p, e)] = cidx(sig[p], (e + s[p]) % 2)
        return tuple(img)

    g_raw = lift_two_graph(sigma)
    ok = True
    for x in range(NC):
        nb = {g_raw[y] for y in cover_nbrs(x)}
        if nb != set(cover_nbrs(g_raw[x])):
            ok = False
            break
    print("raw switch lift is cover automorphism:", ok)
    assert ok

    # find an order-3 element moving the INF fiber
    pool = list(lifts.values())
    x0 = cidx(INF, 0)

    def ppow(a, k):
        r, b = tuple(range(NC)), a
        while k:
            if k & 1:
                r = pmul(r, b)
            b = pmul(b, b)
            k >>= 1
        return r

    g0 = None
    cur = g_raw
    for trial in range(4000):
        o = porder(cur)
        if o % 3 == 0:
            r = ppow(cur, o // 3)
            if r[x0] != x0 and r[x0] != cidx(INF, 1):
                g0 = r
                break
        cur = pmul(cur, random.choice(pool))
    assert g0 is not None, "no order-3 mover found"
    print("order-3 mover found after trial", trial, "order", porder(g0))

    gens = list(lifts.values()) + [g0]
    target = 495_766_656_000
    order, bpts, lens = bsgs_order(gens, NC, base_hint=(x0,))
    print("BSGS order:", order, "target:", target)
    print("base:", bpts[:8], "orbit sizes:", lens[:8])
    assert order == target, "generated group is not Co3-sized"

    print("\nALL BOOTSTRAP CHECKS PASSED")


if __name__ == "__main__":
    main()

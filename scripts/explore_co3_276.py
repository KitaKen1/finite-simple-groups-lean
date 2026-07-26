#!/usr/bin/env python3
"""Plan-C validation: Co3 as a 276-point two-graph automorphism group.

Design being validated:
  * points 0..274 = McL graph, 275 = infinity
  * two-graph Delta = odd-triples of (McL graph + isolated infinity)
  * generators: five McL generators (fix infinity) + one order-3 mover
  * invariant certificate: a single descendant-graph isomorphism per
    generator (row-scale, no triples)
  * chain 276 * 275 * 112 * 30 * 54 * 9 * 4 = |Co3|
  * tau (the McL:2 outer completion) IS a member: tail of size 4
"""

import random
from explore_co3 import (load_mcl_data, pmul, pinv, porder, bsgs_order,
                         NV, INF, NP)

random.seed(20260726)


def construct():
    """Return (gens275, outer, tail, rows, lifts, g0) deterministically."""
    random.seed(20260726)
    gens275, outer, tail, rows = load_mcl_data()
    adj = [set(r) for r in rows]

    def ext(p275):
        return tuple(list(p275) + [INF])

    lifts = {nm: ext(p) for nm, p in gens275.items()}
    tau276 = ext(outer)
    t276 = ext(tail)
    for nm, g in lifts.items():
        assert porder(g) == 3, nm

    # descendant adjacency D_p via the reconstruction formula
    def edge_inf(q, r):
        """adjacency of Gamma-infinity (McL graph, infinity isolated)."""
        if q == INF or r == INF:
            return False
        return r in adj[q]

    def nbr_inf(p, q):
        return edge_inf(p, q)

    def desc_edge(p, q, r):
        """adjacency of the descendant D_p (q, r != p)."""
        e = edge_inf(q, r)
        if nbr_inf(p, q) ^ nbr_inf(p, r):
            e = not e
        return e

    # sanity: D_inf is the McL graph
    for q in range(0, NV, 37):
        for r in range(NV):
            if q != r:
                assert desc_edge(INF, q, r) == (r in adj[q])

    # rebuild the two-graph automorphism sigma (deterministic, reuses the
    # backtracking iso from the cover exploration by construction)
    from explore_co3 import __name__ as _  # noqa: F401
    # recompute descendant at 0 and the isomorphism exactly as before
    n0 = adj[0]
    desc_vs = [v for v in range(NP) if v != 0]
    dadj = {v: {w for w in desc_vs if w != v and desc_edge(0, v, w)}
            for v in desc_vs}

    def find_iso():
        img = {}
        used = [False] * NV

        def cand(v):
            cs = []
            for t in range(NV):
                if used[t]:
                    continue
                ok = True
                for u, tu in img.items():
                    if (u in dadj[v]) != (tu in adj[t] if t != tu else False):
                        ok = False
                        break
                if ok:
                    cs.append(t)
            return cs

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

        return img if extend(0) else None

    iso = find_iso()
    assert iso is not None
    sigma = [0] * NP
    sigma[0] = INF
    for v in desc_vs:
        sigma[v] = iso[v]
    sigma = tuple(sigma)
    assert sorted(sigma) == list(range(NP))

    # order-3 mover in Sym(276)
    def ppow(a, k):
        r, b = tuple(range(NP)), a
        while k:
            if k & 1:
                r = pmul(r, b)
            b = pmul(b, b)
            k >>= 1
        return r

    pool = list(lifts.values())
    g0 = None
    cur = sigma
    for trial in range(4000):
        o = porder(cur)
        if o % 3 == 0:
            r = ppow(cur, o // 3)
            if r[INF] != INF:
                g0 = r
                break
        cur = pmul(cur, random.choice(pool))
    assert g0 is not None
    print("order-3 infinity-mover found, trial", trial)
    return gens275, outer, tail, rows, lifts, g0


def main():
    gens275, outer, tail, rows, lifts, g0 = construct()
    adj = [set(r) for r in rows]

    def edge_inf(q, r):
        if q == INF or r == INF:
            return False
        return r in adj[q]

    def desc_edge(p, q, r):
        e = edge_inf(q, r)
        if edge_inf(p, q) ^ edge_inf(p, r):
            e = not e
        return e

    # descendant-iso certificate for g0 (the per-generator Lean cert)
    p0 = INF
    q0 = g0[p0]
    bad = 0
    for q in range(NP):
        if q == p0:
            continue
        for r in range(q + 1, NP):
            if r == p0:
                continue
            if desc_edge(p0, q, r) != desc_edge(q0, g0[q], g0[r]):
                bad += 1
    print("descendant-cert violations for g0:", bad)
    assert bad == 0

    gens = list(lifts.values()) + [g0]
    target = 495_766_656_000
    base = (INF, 274, 0, 1, 6, 4)
    order, bpts, lens = bsgs_order(gens, NP, base_hint=base, rounds=260)
    print("BSGS order:", order, "==", target, order == target)
    print("base:", bpts, "orbit sizes:", lens)
    assert order == target

    # tau and t are members; chain prefix must be 276,275,112,30,54,9
    assert lens[:6] == [276, 275, 112, 30, 54, 9], lens
    rest = 1
    for x in lens[6:]:
        rest *= x
    print("tail product:", rest)
    assert rest == 4

    order2, _, _ = bsgs_order(gens + [tau276], NP, base_hint=base, rounds=260)
    print("with tau:", order2, "member:", order2 == target)
    assert order2 == target
    order3, _, _ = bsgs_order(gens + [t276], NP, base_hint=base, rounds=260)
    assert order3 == target
    print("tau276 and t276 are members of <gens>")

    print("\nPLAN-C (276-point) VALIDATION PASSED")


if __name__ == "__main__":
    main()

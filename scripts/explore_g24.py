#!/usr/bin/env python3
"""Bootstrap exploration for the G2(4) layer of the Suzuki chain.

Reconstructs J2 from the verified 100-point generators (parsed back
from the audited Lean sources), then builds the 416-point Suzuki-chain
graph as {infinity} + 100 Hall-Janko vertices + the 315 involutions of
the 2A class, with adjacency

  * infinity ~ every Hall-Janko vertex,
  * u ~ v (both HJ) iff adjacent in the Hall-Janko graph (the
    36-orbital of J2),
  * u ~ t iff the involution t fixes the vertex u,
  * t ~ t' iff a class rule to be determined (searched over natural
    candidates and validated against srg(416,100,36,20)).

Then searches for an order-3 mover extending the lifted J2 to G2(4)
and validates |G2(4)| = 251596800 by Schreier-Sims.
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import pmul, pinv, porder, bsgs_order  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
J2DIR = ROOT / "FiniteSimpleGroups" / "Sporadic" / "J2"

NJ = 100
N2A = 315
NG = 416  # 1 + 100 + 315 with infinity at index 415
INF4 = 415


def parse_j2_generators():
    text = (J2DIR / "Permutations.lean").read_text()
    heads = [(m.start(), m.group(1)) for m in
             re.finditer(r"^def (j2[a-z]) : Perm100 :=", text, re.M)]
    bounds = [h[0] for h in heads] + [len(text)]
    gens = {}
    for i, (pos, nm) in enumerate(heads):
        body = text[pos:bounds[i + 1]]
        perm = list(range(NJ))
        for cyc in re.finditer(r"formPerm\s*\(\[([0-9,\s]+)\]", body):
            pts = [int(x) for x in
                   cyc.group(1).replace("\n", " ").split(",")]
            for j, p in enumerate(pts):
                perm[p] = pts[(j + 1) % len(pts)]
        gens[nm] = tuple(perm)
    return gens


def orbit_of(x, gens):
    orb = {x}
    queue = [x]
    for y in queue:
        for g in gens:
            z = g[y]
            if z not in orb:
                orb.add(z)
                queue.append(z)
    return orb


def conj_class(t, gens):
    cls = {t}
    queue = [t]
    for x in queue:
        for g in gens:
            gi = pinv(g)
            y = pmul(pmul(gi, x), g)
            if y not in cls:
                cls.add(y)
                queue.append(y)
    return cls


def construct():
    """Deterministic G2(4) data: (gens416 dict, gadj, cls2a, base)."""
    import random
    random.seed(20260727)

    gens = parse_j2_generators()
    print("parsed J2 generators:", sorted(gens.keys()))
    glist = list(gens.values())
    order, base, lens = bsgs_order(glist, NJ, base_hint=(0,), rounds=300)
    print("J2 order:", order, "expect 604800:", order == 604800)
    assert order == 604800

    # Hall-Janko adjacency = the 36-suborbit of the point stabilizer.
    # Build the orbital graph through the edge orbit of a definite pair:
    # stabilizer of 0 has orbits {0}, 36-set, 63-set on the rest.
    # Use Schreier generators for the stabilizer of 0.
    stab_gens = []
    words = {0: tuple(range(NJ))}
    queue = [0]
    for x in queue:
        for g in glist:
            y = g[x]
            if y not in words:
                words[y] = pmul(words[x], g)
                queue.append(y)
    for x, tx in words.items():
        for g in glist:
            y = g[x]
            s = pmul(pmul(tx, g), pinv(words[y]))
            if s != tuple(range(NJ)) and s[0] == 0:
                stab_gens.append(s)
    stab_gens = list(dict.fromkeys(stab_gens))[:40]
    orbs = []
    seen = {0}
    for v in range(NJ):
        if v not in seen:
            o = orbit_of(v, stab_gens)
            orbs.append(sorted(o))
            seen |= o
    print("stab(0) orbit sizes on 100:", sorted(len(o) for o in orbs))
    orb36 = next(o for o in orbs if len(o) == 36)

    adj = [set() for _ in range(NJ)]
    # edges = J2-orbit of the pairs {0, w} for w in orb36
    edge_queue = [(0, w) for w in orb36]
    edge_seen = set(frozenset(e) for e in edge_queue)
    for (u, v) in edge_queue:
        adj[u].add(v)
        adj[v].add(u)
        for g in glist:
            e2 = frozenset((g[u], g[v]))
            if e2 not in edge_seen:
                edge_seen.add(e2)
                a, b = tuple(e2)
                edge_queue.append((a, b))
    degs = {len(a) for a in adj}
    print("HJ degrees:", degs)
    assert degs == {36}

    # find the 2A class: involutions with class size 315
    cls2a = None
    for trial in range(200):
        w = tuple(range(NJ))
        for _ in range(random.randint(3, 12)):
            w = pmul(w, random.choice(glist))
        o = porder(w)
        if o % 2 == 0:
            t = w
            k = o // 2
            r = tuple(range(NJ))
            b = t
            while k:
                if k & 1:
                    r = pmul(r, b)
                b = pmul(b, b)
                k >>= 1
            cls = conj_class(r, glist)
            if len(cls) == 315:
                cls2a = sorted(cls)
                break
    assert cls2a is not None, "2A class not found"
    print("2A class found, size", len(cls2a))
    fixcounts = {sum(1 for v in range(NJ) if t[v] == v) for t in cls2a}
    print("2A fixed-point counts on 100:", fixcounts)

    # bipartite rule u ~ t iff t fixes u; check degrees
    deg_t = [sum(1 for v in range(NJ) if t[v] == v) for t in cls2a]
    print("per-involution fixed count:", set(deg_t))

    # candidate rules for t ~ t'
    def prod_order(a, b):
        return porder(pmul(a, b))

    import collections
    t0 = cls2a[0]
    dist = collections.Counter(prod_order(t0, t) for t in cls2a if t != t0)
    print("product-order profile from a fixed 2A:", dict(dist))

    # ---- phase 2: the 416-point graph ----
    # vertices: 0..99 HJ, 100..414 the 2A involutions, 415 infinity
    tindex = {t: 100 + i for i, t in enumerate(cls2a)}
    gadj = [set() for _ in range(NG)]
    for u in range(NJ):
        gadj[INF4].add(u)
        gadj[u].add(INF4)
        for v in adj[u]:
            gadj[u].add(v)
        for t in cls2a:
            if t[u] == u:
                gadj[u].add(tindex[t])
                gadj[tindex[t]].add(u)
    for i, t in enumerate(cls2a):
        for t2 in cls2a[i + 1:]:
            if prod_order(t, t2) == 4:
                gadj[tindex[t]].add(tindex[t2])
                gadj[tindex[t2]].add(tindex[t])
    degs = {len(a) for a in gadj}
    print("416-graph degrees:", degs)
    assert degs == {100}
    import itertools
    lam, mu = set(), set()
    smp = list(range(0, NG, 13))
    for a, b in itertools.combinations(smp, 2):
        c = len(gadj[a] & gadj[b])
        if b in gadj[a]:
            lam.add(c)
        else:
            mu.add(c)
    print("sampled lambda:", lam, "mu:", mu)
    assert lam == {36} and mu == {20}

    # ---- lift J2 to 416 and search an order-3 mover ----
    def lift416(p):
        img = [0] * NG
        img[INF4] = INF4
        for u in range(NJ):
            img[u] = p[u]
        for t in cls2a:
            tc = pmul(pmul(pinv(p), t), p)
            img[tindex[t]] = tindex[tc]
        return tuple(img)

    lifts = {nm: lift416(p) for nm, p in gens.items()}
    for nm, g in lifts.items():
        # sanity: graph automorphism on samples
        for x in random.sample(range(NG), 40):
            assert {g[y] for y in gadj[x]} == gadj[g[x]], (nm, x)
    print("lifted J2 generators are 416-graph automorphisms")

    # mover via descendant-switching does not apply (rank 3, not a
    # two-graph); instead find an automorphism moving infinity by
    # searching products inside the FULL automorphism structure:
    # use the neighbourhood-geometry: pick u0 adjacent to infinity and
    # look for an involution-like swap via local analysis.  Practical
    # route: random search over "graph-consistent" maps seeded from
    # partial maps infinity <-> u0 with backtracking refinement.
    def find_mover(u0):
        # backtracking isomorphism of gadj sending INF4 -> u0
        n = NG
        img = {INF4: u0}
        used = {u0}
        order_vs = [INF4]
        seen = {INF4}
        frontier = list(gadj[INF4])
        rest = [v for v in range(NG) if v != INF4]
        while rest:
            nxt = None
            for v in rest:
                if v in frontier:
                    nxt = v
                    break
            if nxt is None:
                nxt = rest[0]
            order_vs.append(nxt)
            rest.remove(nxt)
            seen.add(nxt)
            for w in gadj[nxt]:
                if w not in seen:
                    frontier.append(w)

        def cand(v):
            cs = []
            for tgt in range(n):
                if tgt in used:
                    continue
                ok = True
                for u, tu in img.items():
                    if (u in gadj[v]) != (tu in gadj[tgt]):
                        ok = False
                        break
                if ok:
                    cs.append(tgt)
            return cs

        import sys as _s
        _s.setrecursionlimit(10000)

        def extend(i):
            if i == len(order_vs):
                return True
            v = order_vs[i]
            if v in img:
                return extend(i + 1)
            for tgt in cand(v):
                img[v] = tgt
                used.add(tgt)
                if extend(i + 1):
                    return True
                del img[v]
                used.discard(tgt)
            return False

        if extend(0):
            return tuple(img[v] for v in range(n))
        return None

    u0 = 0
    print("searching mover with backtracking iso (this can take a while)")
    mv = find_mover(u0)
    assert mv is not None, "no mover found"
    print("mover found; order", porder(mv))

    # make an order-3 mover and check the group order
    pool = list(lifts.values())
    cur = mv
    g0 = None
    for trial in range(4000):
        o = porder(cur)
        if o % 3 == 0:
            k = o // 3
            r = tuple(range(NG))
            b = cur
            while k:
                if k & 1:
                    r = pmul(r, b)
                b = pmul(b, b)
                k >>= 1
            if r[INF4] != INF4:
                g0 = r
                break
        cur = pmul(cur, random.choice(pool))
    assert g0 is not None
    print("order-3 mover found at trial", trial)

    gens416 = pool + [g0]
    target = 251596800
    order2, base2, lens2 = bsgs_order(gens416, NG,
                                      base_hint=(INF4, 0), rounds=400)
    print("G2(4) order:", order2, "target ok:", order2 == target)
    assert order2 == target
    print("base:", base2[:6], "orbit sizes:", lens2[:6])

    named = {"g24a": lifts["j2a"], "g24b": lifts["j2b"],
             "g24c": lifts["j2c"], "g24d": lifts["j2d"], "g24e": g0}
    return named, gadj, cls2a, [INF4, 0, 1, 2, 3, 6, 12], gens


def main():
    import random
    random.seed(20260727)
    named, gadj, cls2a, base_full, j2gens = construct()
    print("construct() OK:",
          {k: len(v) for k, v in named.items()},
          "base", base_full)
    return

    # ---- phase 3: outer-automorphism parity and design data ----
    # find an outer automorphism of the Hall-Janko graph (in J2:2 - J2)
    def sift_member(perm, glist_, n):
        o1, _, _ = bsgs_order(glist_, n, base_hint=(0,), rounds=250)
        o2, _, _ = bsgs_order(glist_ + [perm], n, base_hint=(0,),
                              rounds=250)
        return o1 == o2

    def find_hj_auto(avoid_group):
        # backtracking automorphism of adj with randomized target order
        n = NJ
        rest0 = list(range(n))
        order_vs = []
        seen = set()
        frontier = []
        v0 = 0
        order_vs.append(v0)
        seen.add(v0)
        frontier.extend(adj[v0])
        rest = [v for v in range(n) if v != v0]
        while rest:
            nxt = None
            for v in rest:
                if v in frontier:
                    nxt = v
                    break
            if nxt is None:
                nxt = rest[0]
            order_vs.append(nxt)
            rest.remove(nxt)
            seen.add(nxt)
            for w in adj[nxt]:
                if w not in seen:
                    frontier.append(w)

        tries = [0]

        def cand(v, img, used):
            cs = []
            for tgt in range(n):
                if tgt in used:
                    continue
                ok = True
                for u, tu in img.items():
                    if (u in adj[v]) != (tu in adj[tgt]):
                        ok = False
                        break
                if ok:
                    cs.append(tgt)
            random.shuffle(cs)
            return cs

        def extend(i, img, used):
            if i == len(order_vs):
                return dict(img)
            v = order_vs[i]
            for tgt in cand(v, img, used):
                img[v] = tgt
                used.add(tgt)
                r = extend(i + 1, img, used)
                if r is not None:
                    return r
                del img[v]
                used.discard(tgt)
            return None

        for attempt in range(40):
            img = extend(0, {}, set())
            assert img is not None
            perm = tuple(img[v] for v in range(n))
            if not sift_member(perm, avoid_group, n):
                return perm
        return None

    print("searching an outer automorphism of the Hall-Janko graph")
    sigma = find_hj_auto(glist)
    assert sigma is not None, "no outer HJ automorphism found"
    print("outer found; order", porder(sigma))

    sig416 = lift416(sigma)
    # sanity: graph automorphism
    for x in random.sample(range(NG), 60):
        assert {sig416[y] for y in gadj[x]} == gadj[sig416[x]]
    # vertex parity on 100, 315-part, and 416
    def perm_sign(p):
        n = len(p)
        seen = [False] * n
        sign = 1
        for i in range(n):
            if not seen[i]:
                l, j = 0, i
                while not seen[j]:
                    seen[j] = True
                    j = p[j]
                    l += 1
                if l % 2 == 0:
                    sign = -sign
        return sign

    s100 = perm_sign(sigma)
    s416 = perm_sign(sig416)
    print("outer sign on 100:", s100, "; on 416:", s416)
    # inner check: all six generators should be even everywhere
    for nm, g in {**{k: v for k, v in lifts.items()}, "g0": g0}.items():
        assert perm_sign(g) == 1, nm
    print("all G2(4) generators even on 416")

    # J2 base reuse: report J2 chain base from its repo words
    # (the G2(4) chain will be [415] + shifted J2 base)
    # ---- phase 4: the base-fixing outer completion and its parities --
    # full BSGS base for G2(4)
    order3, base3, lens3 = bsgs_order(gens416, NG,
                                      base_hint=(INF4, 0, 1, 2, 3, 6),
                                      rounds=400)
    assert order3 == target
    print("full base:", base3, "orbit sizes:", lens3)

    # coset-sift sig416 to a base-fixing representative of the outer
    # coset: build orbit transversals level by level
    def transversals(gens_, base_):
        levels = []
        cur_gens = list(gens_)
        for b in base_:
            orb = {b: tuple(range(NG))}
            queue = [b]
            for x in queue:
                for g in cur_gens:
                    y = g[x]
                    if y not in orb:
                        orb[y] = pmul(orb[x], g)
                        queue.append(y)
            levels.append((b, orb))
            new_gens = []
            for x, tx in orb.items():
                for g in cur_gens:
                    y = g[x]
                    sgen = pmul(pmul(tx, g), pinv(orb[y]))
                    if sgen != tuple(range(NG)):
                        new_gens.append(sgen)
            cur_gens = list(dict.fromkeys(new_gens))[:60]
        return levels

    # confirm the level-3 orbit doubling under Aut: the outer coset
    # cannot fix the base, so the completion tree should be a single
    # identity leaf.
    import build_mcl
    build_mcl.NV = NG
    nbrs_sets = [set(a) for a in gadj]
    base_full = [415, 0, 1, 2, 3, 6, 12]
    img0 = {b: b for b in base_full}
    steps, img = build_mcl.forced_steps_partial(nbrs_sets, img0)
    print("forced steps from full base:", len(steps),
          "pinned:", len(img), "of", NG)
    if len(img) == NG:
        ident_leaf = all(img[v] == v for v in range(NG))
        print("single forced completion; identity leaf:", ident_leaf)
    print("building transversals for the outer sift")
    levels = transversals(gens416, base3)
    omega = sig416
    for (b, orb) in levels:
        x = omega[b]
        if x == b:
            continue
        assert x in orb, ("outer image outside orbit", b, x)
        omega = pmul(omega, pinv(orb[x]))
    for b in base3:
        assert omega[b] == b, ("omega does not fix base", b)
    assert omega != tuple(range(NG)), "omega collapsed to identity"
    print("omega found: order", porder(omega),
          "sign416", perm_sign(omega))

    # edge parities of omega and its 2-power parts
    edges = set()
    for u in range(NG):
        for v in gadj[u]:
            if u < v:
                edges.add((u, v))
    print("edge count:", len(edges))

    def edge_moved_count(p):
        cnt = 0
        for (u, v) in edges:
            a, b = p[u], p[v]
            if (min(a, b), max(a, b)) != (u, v):
                cnt += 1
        return cnt

    o = porder(omega)
    pw = omega
    k = 1
    while True:
        print(f"s(omega^{k}) edges moved:", edge_moved_count(pw),
              "; vertices moved:",
              sum(1 for v in range(NG) if pw[v] != v))
        k *= 2
        if k >= o:
            break
        pw = pmul(pw, pw)

    print("PHASE 4 DONE")


if __name__ == "__main__":
    main()

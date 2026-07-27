#!/usr/bin/env python3
"""Edge parity of the lifted HJ-outer on the 416-graph, plus the edge
parities of all five generators (for the SignPow certificates)."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv, porder, bsgs_order
import explore_g24 as eg

def perm_sign(p):
    n = len(p); seen = [False]*n; sign = 1
    for i in range(n):
        if not seen[i]:
            l, j = 0, i
            while not seen[j]:
                seen[j] = True; j = p[j]; l += 1
            if l % 2 == 0:
                sign = -sign
    return sign

def main():
    random.seed(20260727)
    named, gadj, cls2a, base, j2gens = eg.construct()
    glist = list(j2gens.values())

    # rebuild HJ pieces for the outer search (mirrors explore phases)
    adj = [set() for _ in range(100)]
    for u in range(100):
        pass
    # reconstruct HJ adjacency from gadj: HJ edges = edges within 0..99
    for u in range(100):
        for v in gadj[u]:
            if v < 100:
                adj[u].add(v)

    def sift_member(perm, gl, n):
        o1, _, _ = bsgs_order(gl, n, base_hint=(0,), rounds=250)
        o2, _, _ = bsgs_order(gl + [perm], n, base_hint=(0,), rounds=250)
        return o1 == o2

    # outer HJ automorphism (backtracking, randomized)
    def find_outer():
        n = 100
        order_vs = [0]
        seen = {0}
        frontier = list(adj[0])
        rest = [v for v in range(n) if v != 0]
        while rest:
            nxt = next((v for v in rest if v in frontier), rest[0])
            order_vs.append(nxt); rest.remove(nxt); seen.add(nxt)
            for w in adj[nxt]:
                if w not in seen:
                    frontier.append(w)
        def cand(v, img, used):
            cs = [t for t in range(n) if t not in used and all(
                (u in adj[v]) == (tu in adj[t]) for u, tu in img.items())]
            random.shuffle(cs)
            return cs
        def extend(i, img, used):
            if i == len(order_vs):
                return dict(img)
            v = order_vs[i]
            for t in cand(v, img, used):
                img[v] = t; used.add(t)
                r = extend(i+1, img, used)
                if r is not None:
                    return r
                del img[v]; used.discard(t)
            return None
        for _ in range(40):
            img = extend(0, {}, set())
            perm = tuple(img[v] for v in range(n))
            if not sift_member(perm, glist, n):
                return perm
        return None

    sigma = find_outer()
    assert sigma is not None
    print("HJ outer order", porder(sigma), "sign100", perm_sign(sigma))

    # lift to 416 (same formula as explore_g24.lift416)
    tindex = {t: 100 + i for i, t in enumerate(cls2a)}
    def lift416(p):
        img = [0]*416
        img[415] = 415
        for u in range(100):
            img[u] = p[u]
        for t in cls2a:
            tc = pmul(pmul(pinv(p), t), p)
            img[tindex[t]] = tindex[tc]
        return tuple(img)
    ghat = lift416(sigma)
    for x in random.sample(range(416), 60):
        assert {ghat[y] for y in gadj[x]} == set(gadj[ghat[x]])
    edges = [(u, v) for u in range(416) for v in gadj[u] if u < v]
    print("edges:", len(edges))

    def edge_perm_sign(p):
        # sign of the induced permutation on edges
        emap = {}
        for i, e in enumerate(edges):
            emap[e] = i
        img = [0]*len(edges)
        for i, (u, v) in enumerate(edges):
            a, b = p[u], p[v]
            img[i] = emap[(min(a, b), max(a, b))]
        return perm_sign(tuple(img)), \
            sum(1 for i in range(len(edges)) if img[i] != i)

    s, moved = edge_perm_sign(ghat)
    print("ghat: vertex-sign", perm_sign(ghat),
          "edge-sign", s, "edges moved", moved, "order", porder(ghat))
    for nm, g in named.items():
        es, mv = edge_perm_sign(g)
        print(nm, "order", porder(g), "vertex-sign", perm_sign(g),
              "edge-sign", es, "edges moved", mv)

if __name__ == "__main__":
    main()

def main2():
    import random
    random.seed(20260727)
    named, gadj, cls2a, base, j2gens = eg.construct()
    # (i) can order-3 generators alone generate G2(4)?
    g3 = [named[k] for k in ("g24a", "g24b", "g24c", "g24e")]
    o, _, _ = bsgs_order(g3, 416, base_hint=(415, 0, 1, 2, 3, 6),
                         rounds=500)
    print("order-3-only closure:", o, "== 251596800:", o == 251596800)

    # (ii) triangle parity of the lifted outer
    glist = list(j2gens.values())
    adj = [set() for _ in range(100)]
    for u in range(100):
        for v in gadj[u]:
            if v < 100:
                adj[u].add(v)
    # reuse outer from main() logic: quick randomized search
    # (deterministic seed gives the same sigma)
    # for speed, recompute via find_outer duplicated here:
    def sift_member(perm, gl, n):
        o1, _, _ = bsgs_order(gl, n, base_hint=(0,), rounds=250)
        o2, _, _ = bsgs_order(gl + [perm], n, base_hint=(0,), rounds=250)
        return o1 == o2
    def find_outer():
        n = 100
        order_vs = [0]
        seen = {0}
        frontier = list(adj[0])
        rest = [v for v in range(n) if v != 0]
        while rest:
            nxt = next((v for v in rest if v in frontier), rest[0])
            order_vs.append(nxt); rest.remove(nxt); seen.add(nxt)
            for w in adj[nxt]:
                if w not in seen:
                    frontier.append(w)
        def cand(v, img, used):
            cs = [t for t in range(n) if t not in used and all(
                (u in adj[v]) == (tu in adj[t]) for u, tu in img.items())]
            random.shuffle(cs)
            return cs
        def extend(i, img, used):
            if i == len(order_vs):
                return dict(img)
            v = order_vs[i]
            for t in cand(v, img, used):
                img[v] = t; used.add(t)
                r = extend(i+1, img, used)
                if r is not None:
                    return r
                del img[v]; used.discard(t)
            return None
        for _ in range(40):
            img = extend(0, {}, set())
            perm = tuple(img[v] for v in range(n))
            if not sift_member(perm, glist, n):
                return perm
        return None
    sigma = find_outer()
    tindex = {t: 100 + i for i, t in enumerate(cls2a)}
    def lift416(p):
        img = [0]*416
        img[415] = 415
        for u in range(100):
            img[u] = p[u]
        for t in cls2a:
            tc = pmul(pmul(pinv(p), t), p)
            img[tindex[t]] = tindex[tc]
        return tuple(img)
    ghat = lift416(sigma)
    tris = []
    for u in range(416):
        for v in gadj[u]:
            if v <= u:
                continue
            for w in gadj[u]:
                if w <= v or w not in gadj[v]:
                    continue
                tris.append((u, v, w))
    print("triangles:", len(tris))
    tmap = {t: i for i, t in enumerate(tris)}
    img = [0]*len(tris)
    for i, (u, v, w) in enumerate(tris):
        a, b, c = sorted((ghat[u], ghat[v], ghat[w]))
        img[i] = tmap[(a, b, c)]
    print("ghat triangle-sign:", perm_sign(tuple(img)),
          "moved:", sum(1 for i in range(len(tris)) if img[i] != i))

main2()

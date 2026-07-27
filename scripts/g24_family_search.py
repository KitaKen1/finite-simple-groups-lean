#!/usr/bin/env python3
"""Search a G-invariant, non-Aut-invariant family of small subgraphs of
the 416-graph (fused orbit pair under the outer)."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv, porder, bsgs_order
from explore_g24 import construct

def main():
    random.seed(20260727)
    named, gadj, cls2a, base, j2gens = construct()
    gens = list(named.values())
    glist = list(j2gens.values())

    adj100 = [set() for _ in range(100)]
    for u in range(100):
        for v in gadj[u]:
            if v < 100:
                adj100[u].add(v)

    # outer of HJ and its 416-lift (same as before)
    def sift_member(perm, gl, n):
        o1, _, _ = bsgs_order(gl, n, base_hint=(0,), rounds=250)
        o2, _, _ = bsgs_order(gl + [perm], n, base_hint=(0,), rounds=250)
        return o1 == o2
    def find_outer():
        n = 100
        order_vs = [0]; seen = {0}; frontier = list(adj100[0])
        rest = [v for v in range(n) if v != 0]
        while rest:
            nxt = next((v for v in rest if v in frontier), rest[0])
            order_vs.append(nxt); rest.remove(nxt); seen.add(nxt)
            for w in adj100[nxt]:
                if w not in seen:
                    frontier.append(w)
        def cand(v, img, used):
            cs = [t for t in range(n) if t not in used and all(
                (u in adj100[v]) == (tu in adj100[t])
                for u, tu in img.items())]
            random.shuffle(cs); return cs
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

    # clique census: K4s and their extensions
    tris = []
    for u in range(416):
        for v in gadj[u]:
            if v <= u: continue
            for w in gadj[u]:
                if w <= v or w not in gadj[v]: continue
                tris.append((u, v, w))
    print("triangles:", len(tris))
    k4s = set()
    for (u, v, w) in tris:
        ext = gadj[u] & gadj[v] & gadj[w]
        for x in ext:
            if x > w:
                k4s.add((u, v, w, x))
    print("K4s:", len(k4s))
    # extension profile of triangles
    import collections
    extc = collections.Counter(
        len(gadj[u] & gadj[v] & gadj[w]) for (u, v, w) in tris[:5000])
    print("triangle extension counts (sample):", dict(extc))

    k5s = set()
    for q in k4s:
        u, v, w, x = q
        ext = gadj[u] & gadj[v] & gadj[w] & gadj[x]
        for y in ext:
            if y > x:
                k5s.add((u, v, w, x, y))
    print("K5s:", len(k5s))
    k6s = set()
    for q in k5s:
        ext = set.intersection(*[gadj[a] for a in q])
        for y in ext:
            if y > q[-1]:
                k6s.add(q + (y,))
    print("K6s:", len(k6s))

    def canon(t, p):
        return tuple(sorted(p[a] for a in t))

    for name, fam in (("K4", k4s), ("K5", k5s), ("K6", k6s)):
        if not fam or len(fam) > 3000000:
            continue
        unassigned = set(fam)
        orbits = []
        while unassigned:
            seed = next(iter(unassigned))
            orb = {seed}
            q = [seed]
            for t in q:
                for g in gens:
                    t2 = canon(t, g)
                    if t2 not in orb:
                        orb.add(t2)
                        q.append(t2)
            orbits.append(orb)
            unassigned -= orb
        print(name, "G-orbit sizes:", sorted(len(o) for o in orbits))
        for i, o in enumerate(orbits):
            seed = next(iter(o))
            im = canon(seed, ghat)
            j = next(k for k, o2 in enumerate(orbits) if im in o2)
            if j != i:
                print(f"  *** {name} orbit {i} (size {len(o)}) FUSED with"
                      f" orbit {j} (size {len(orbits[j])}) by the outer")
            else:
                print(f"  {name} orbit {i} (size {len(o)}) outer-stable")

if __name__ == "__main__":
    main()

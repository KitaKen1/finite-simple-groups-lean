#!/usr/bin/env python3
"""Conjugacy-class census of G2(4) on 416 points and outer-fusion test:
find element classes swapped by the outer automorphism."""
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
    ident = tuple(range(416))

    # rebuild outer lift (as before)
    adj100 = [set() for _ in range(100)]
    for u in range(100):
        for v in gadj[u]:
            if v < 100:
                adj100[u].add(v)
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
    ghat_i = pinv(ghat)

    # invariants of an element: (order, fixed-count, cycle-type-hash)
    def profile(p):
        n = 416
        seen = [False]*n
        cyc = {}
        for i in range(n):
            if not seen[i]:
                l, j = 0, i
                while not seen[j]:
                    seen[j] = True; j = p[j]; l += 1
                cyc[l] = cyc.get(l, 0) + 1
        return tuple(sorted(cyc.items()))

    # sample elements; bucket by profile; for interesting buckets test
    # outer-conjugacy vs inner-conjugacy of representatives
    reps = {}
    for _ in range(4000):
        w = ident
        for _ in range(random.randint(2, 14)):
            w = pmul(w, random.choice(gens))
        o = porder(w)
        for d in [dd for dd in (2, 3, 4, 5, 6) if o % dd == 0]:
            r = w
            k = o // d
            rr = ident; b = w
            while k:
                if k & 1: rr = pmul(rr, b)
                b = pmul(b, b); k >>= 1
            pr = profile(rr)
            if pr not in reps:
                reps[pr] = rr
    print("distinct small-order profiles:", len(reps))

    # inner-conjugacy test via centralizer-order versus orbit growth:
    # x ~G y iff y in conj-orbit of x; conj orbits can be large; use
    # a hash-based random walk membership test
    def conj_orbit_sample(x, cap=200000):
        seen = {x}
        q = [x]
        for z in q:
            if len(seen) >= cap:
                return seen, False
            for g in gens:
                gi = pinv(g)
                y = pmul(pmul(gi, z), g)
                if y not in seen:
                    seen.add(y); q.append(y)
        return seen, True

    for pr, x in sorted(reps.items())[:12]:
        y = pmul(pmul(ghat_i, x), ghat)
        orb, complete = conj_orbit_sample(x)
        fused = "outer-image IN class" if y in orb else (
            "outer-image NOT in sampled class" +
            ("(COMPLETE => FUSION!)" if complete else "(inconclusive)"))
        print("profile order", porder(x), "size",
              len(orb) if complete else f">{len(orb)}", fused)

if __name__ == "__main__":
    main()

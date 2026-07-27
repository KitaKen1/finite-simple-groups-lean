#!/usr/bin/env python3
"""The stabilizer T = stab(415,0,1) acting on the 14 pin-candidates:
is the colored induced structure rigid enough (Aut = 168 = |T|)?"""
import sys
from pathlib import Path
from itertools import permutations
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv
from explore_g24 import construct

def main():
    named, gadj, cls2a, base, j2gens = construct()
    prefix = [415, 0, 1]
    cands = set(range(416))
    for u in prefix:
        # 2 is adjacent to all of 415,0,1 (mems profile from pins)
        pass
    # recompute profile of point 2
    v = 2
    mems = [u for u in prefix if v in gadj[u]]
    notmems = [u for u in prefix if v not in gadj[u]]
    cands = set(range(416))
    for u in mems:
        cands &= gadj[u]
    for u in notmems:
        cands -= gadj[u] | {u}
    P = sorted(cands)
    print("pin-set size:", len(P), P)

    # colored structure on P: adjacency within P, plus for each pair the
    # number of common neighbours in the whole graph, plus per-vertex
    # counts of neighbours inside P
    import collections
    def pair_color(a, b):
        adj = b in gadj[a]
        common = len(gadj[a] & gadj[b])
        return (adj, common)
    def vert_color(a):
        return sum(1 for b in P if b != a and b in gadj[a])
    vc = {a: vert_color(a) for a in P}
    print("vertex colors:", collections.Counter(vc.values()))
    pc = {}
    for i, a in enumerate(P):
        for b in P[i+1:]:
            pc[(a, b)] = pair_color(a, b)
    print("pair colors:", collections.Counter(pc.values()))

    # count automorphisms of the colored structure by backtracking
    n = len(P)
    idx = {a: i for i, a in enumerate(P)}
    def color(a, b):
        return pc[(min(a,b), max(a,b))]
    count = [0]
    def extend(i, img):
        if i == n:
            count[0] += 1
            return
        a = P[i]
        for b in P:
            if b in img.values():
                continue
            if vc[a] != vc[b]:
                continue
            ok = True
            for a2, b2 in img.items():
                if color(a, a2) != color(b, b2):
                    ok = False
                    break
            if ok:
                img2 = dict(img)
                img2[a] = b
                extend(i + 1, img2)
    extend(0, {})
    print("colored-structure automorphisms:", count[0])

if __name__ == "__main__":
    main()

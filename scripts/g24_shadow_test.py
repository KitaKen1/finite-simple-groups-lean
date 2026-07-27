#!/usr/bin/env python3
"""Test: does each mid-level shadow candidate force-complete uniquely,
and is the outer coset edge-odd on the 416-graph?"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv, porder
from explore_g24 import construct
import build_mcl

def main():
    named, gadj, cls2a, base, j2gens = construct()
    build_mcl.NV = 416
    gens = list(named.values())
    nbrs_sets = [set(a) for a in gadj]

    # G-orbits at each level (recompute quickly via stabilizer descent)
    def stab_gens_of(gens_, pt, cap=80):
        words = {pt: tuple(range(416))}
        q = [pt]
        for x in q:
            for g in gens_:
                y = g[x]
                if y not in words:
                    words[y] = pmul(words[x], g)
                    q.append(y)
        out = []
        for x, tx in words.items():
            for g in gens_:
                y = g[x]
                s = pmul(pmul(tx, g), pinv(words[y]))
                if s != tuple(range(416)) and s[pt] == pt:
                    out.append(s)
        return list(dict.fromkeys(out))[:cap]

    def orbit_of_under(x, gens_):
        orb = {x}
        q = [x]
        for y in q:
            for g in gens_:
                z = g[y]
                if z not in orb:
                    orb.add(z)
                    q.append(z)
        return orb

    cur = gens
    prefix = []
    shadows = {}
    for li, b in enumerate(base):
        if li >= 1:
            pass
        if li > 0:
            cur = stab_gens_of(cur, base[li - 1])
        if li == 0:
            prefix = [b]
            continue
        orb = orbit_of_under(b, cur)
        cands = set(range(416))
        for u in prefix:
            if b in gadj[u]:
                cands &= gadj[u]
            else:
                cands -= gadj[u] | {u}
        sh = sorted(cands - orb)
        print(f"level {li}: pt {b} orbit {len(orb)} pin {len(cands)}"
              f" shadows {len(sh)}")
        if sh:
            shadows[li] = (list(prefix), b, sh)
        prefix.append(b)

    # forced completion test per shadow
    total_pkgs = 0
    for li, (pref, b, sh) in shadows.items():
        for w in sh:
            img0 = {p: p for p in pref}
            img0[b] = w
            steps, img = build_mcl.forced_steps_partial(nbrs_sets, img0)
            complete = len(img) == 416
            print(f"  level {li} shadow {b}->{w}: forced"
                  f" {len(img)}/416 steps {len(steps)}")
            total_pkgs += 1
            if complete:
                sigma = tuple(img[v] for v in range(416))
                # verify graph automorphism + parity
                ok = all({sigma[y] for y in gadj[x]} ==
                         set(gadj[sigma[x]]) for x in range(0, 416, 37))
                edges = [(u, v) for u in range(416) for v in gadj[u]
                         if u < v]
                moved = sum(1 for (u, v) in edges
                            if (min(sigma[u], sigma[v]),
                                max(sigma[u], sigma[v])) != (u, v))
                vmoved = sum(1 for v in range(416) if sigma[v] != v)
                print(f"    complete: auto {ok} order {porder(sigma)}"
                      f" edges-moved {moved} vx-moved {vmoved}")
    print("total shadow packages:", total_pkgs)

if __name__ == "__main__":
    main()

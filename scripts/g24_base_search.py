#!/usr/bin/env python3
"""Search a G2(4) chain base whose pin sets equal the G-orbits at every
level (pushing the Aut-shadow to the bottom, McL-style)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv
from explore_g24 import construct

def orbit_of_under(x, gens):
    orb = {x}
    q = [x]
    for y in q:
        for g in gens:
            z = g[y]
            if z not in orb:
                orb.add(z)
                q.append(z)
    return orb

def stab_gens_of(gens, pt, cap=80):
    words = {pt: tuple(range(416))}
    q = [pt]
    for x in q:
        for g in gens:
            y = g[x]
            if y not in words:
                words[y] = pmul(words[x], g)
                q.append(y)
    out = []
    for x, tx in words.items():
        for g in gens:
            y = g[x]
            s = pmul(pmul(tx, g), pinv(words[y]))
            if s != tuple(range(416)) and s[pt] == pt:
                out.append(s)
    return list(dict.fromkeys(out))[:cap]

def pin_size(gadj, prefix, v):
    cands = set(range(416))
    for u in prefix:
        if v in gadj[u]:
            cands &= gadj[u]
        else:
            cands -= gadj[u] | {u}
    return len(cands)

def main():
    named, gadj, cls2a, base_old, j2gens = construct()
    gens = list(named.values())
    base = [415]
    cur_gens = gens
    total = 416
    while total < 251596800:
        cur_gens = stab_gens_of(cur_gens, base[-1])
        # orbits of current stabilizer
        seen = set(base)
        best = None
        for v in range(416):
            if v in seen:
                continue
            orb = orbit_of_under(v, cur_gens)
            seen |= orb
            ps = pin_size(gadj, base, v)
            if len(orb) > 1 and ps == len(orb):
                if best is None or len(orb) > best[1]:
                    best = (v, len(orb), ps)
        if best is None:
            print("STUCK at base", base, "no exact-pin level; total", total)
            # fall back: report all options
            seen = set(base)
            for v in range(416):
                if v in seen:
                    continue
                orb = orbit_of_under(v, cur_gens)
                seen |= orb
                ps = pin_size(gadj, base, v)
                if len(orb) > 1:
                    print("  v", v, "orb", len(orb), "pin", ps)
            return
        v, o, ps = best
        base.append(v)
        total *= o
        print("picked", v, "orbit", o, "pin", ps, "total", total)
    print("BASE FOUND:", base, "product", total)

if __name__ == "__main__":
    main()

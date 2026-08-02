#!/usr/bin/env python3
"""Build a Fi22 stabiliser chain with *layered* generator words.

Mirrors co2_layered_chain.py, with two changes:

* the base and the chain sizes are DISCOVERED greedily (at each level
  the next base point is taken from the smallest nontrivial orbit of
  the current generators), instead of being read from a prior file;
* the order oracle is the project's fast Monte-Carlo BSGS
  (explore_co3.bsgs_order) instead of sympy; it is only a pruning
  heuristic — the level targets and the final chain product are exact
  integer checks, and the Lean side re-verifies everything anyway.

Input:  /tmp/fi22_group.pkl   (x13, y13 from fi22_final.py)
Output: /tmp/fi22_layered.pkl (same shape as /tmp/co2_layered.pkl)
"""

import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402
from explore_co3 import bsgs_order  # noqa: E402

N = 3510
ORDER = 64561751654400
IDENT = tuple(range(N))


def gorder(perms):
    if not perms:
        return 1
    o = bsgs_order(list(perms), N, base_hint=(0, 1, 2), rounds=300)
    return o[0] if isinstance(o, tuple) else o


def inv_word(w):
    return [x ^ 1 for x in reversed(w)]


def simp(w):
    out = []
    for x in w:
        if out and out[-1] == (x ^ 1):
            out.pop()
        else:
            out.append(x)
    return out


def alphabet(gens):
    out = []
    for g in gens:
        out.append(g)
        out.append(pinv(g))
    return out


def evalw(w, alpha):
    p = IDENT
    for i in w:
        p = pmul(p, alpha[i])
    return p


def orbit_transversal(pt, gens):
    tr = {pt: (IDENT, [])}
    frontier = [pt]
    while frontier:
        nxt = []
        for x in frontier:
            px, wx = tr[x]
            for gi, g in enumerate(gens):
                y = g[x]
                if y not in tr:
                    tr[y] = (pmul(px, g), wx + [2 * gi])
                    nxt.append(y)
        frontier = nxt
    return tr


def orbits_of(gens):
    seen = [False] * N
    out = []
    for s in range(N):
        if seen[s]:
            continue
        orb = [s]
        seen[s] = True
        for x in orb:
            for g in gens:
                y = g[x]
                if not seen[y]:
                    seen[y] = True
                    orb.append(y)
        out.append(orb)
    return out


def build_level(pt, gens, target):
    tr = orbit_transversal(pt, gens)
    keep_p, keep_w = [], []
    seen = {IDENT}
    if target == 1:
        return tr, keep_p, keep_w
    cur = 1
    pts = sorted(tr, key=lambda x: len(tr[x][1]))
    for x in pts:
        px, wx = tr[x]
        for gi, g in enumerate(gens):
            y = g[x]
            py, wy = tr[y]
            sg = pmul(pmul(px, g), pinv(py))
            if sg in seen:
                continue
            seen.add(sg)
            new = gorder(keep_p + [sg])
            if new > cur:
                cur = new
                keep_p.append(sg)
                keep_w.append(simp(wx + [2 * gi] + inv_word(wy)))
                if cur == target:
                    return tr, keep_p, keep_w
    raise RuntimeError(f"stabiliser of {pt}: reached {cur}, want {target}")


def main():
    src = pickle.load(open("/tmp/fi22_group.pkl", "rb"))
    a, b = tuple(src["x13"]), tuple(src["y13"])
    assert gorder([a, b]) == ORDER, "generators do not generate Fi22"

    levels = []
    base = []
    sizes = []
    gens = [a, b]
    remaining = ORDER
    while remaining > 1:
        orbs = [o for o in orbits_of(gens) if len(o) > 1]
        assert orbs, f"no orbit left but remaining={remaining}"
        orb = min(orbs, key=len)
        pt = min(orb)
        assert remaining % len(orb) == 0, (remaining, len(orb))
        target = remaining // len(orb)
        tr, ng, nw = build_level(pt, gens, target)
        assert len(tr) == len(orb)
        alpha = alphabet(gens)
        bad = sum(1 for w, p in zip(nw, ng) if evalw(w, alpha) != p)
        print(f"level {len(base)}: pt={pt} orbit={len(tr)} stab={target} "
              f"gens={len(ng)} "
              f"maxword={max((len(w) for w in nw), default=0)} "
              f"mismatch={bad}", flush=True)
        assert bad == 0
        base.append(pt)
        sizes.append(len(tr))
        levels.append({
            "pt": pt,
            "gens": gens,
            "orbit": {x: tr[x][0] for x in tr},
            "words": {x: tr[x][1] for x in tr},
            "next_words": nw,
        })
        gens = ng
        remaining = target

    prod = 1
    for s in sizes:
        prod *= s
    assert prod == ORDER, prod
    pickle.dump({"base": base, "sizes": sizes, "levels": levels},
                open("/tmp/fi22_layered.pkl", "wb"))
    print(f"base={base}")
    print(f"sizes={sizes}")
    print(f"saved /tmp/fi22_layered.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

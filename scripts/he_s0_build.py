#!/usr/bin/env python3
"""Build the S0 = Sp4(4) layer data for the He simplicity proof.

S0 is DEFINED as the closure of two order-17 elements g17a, g17b of
K1 = Stab_He(0) (words over the K1 strong-generator alphabet; any
odd-order element of K1 = S4(4):2 lies in the index-2 subgroup Sp4(4),
and the pair generates all 979200 of it).  Its Sims chain is built with
every base point inside the 136-point orbit Y of 33, so the trivial
final stabilizer certifies that S0 acts faithfully on Y; the Y-action
is rank 3 (1 + 60 + 75, with 61 ∤ 136 and 76 ∤ 136), which feeds the
Co2-style primitivity + Sylow-17 simplicity argument on the Y-subtype.

Deterministic (ordered searches, no randomness).
Reads /tmp/he_build.pkl; writes /tmp/he_s0_build.pkl.
"""

import itertools
import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402
from he_layered_chain import (  # noqa: E402
    build_level, evalw, alphabet, gorder)
from he_chain_data import bfs_paths  # noqa: E402

from sympy.combinatorics import Permutation, PermutationGroup  # noqa: E402

N = 2058
S0_ORDER = 979200
Y0 = 33
IDENT = tuple(range(N))


def porder(p):
    o, q = 1, p
    while q != IDENT:
        q = pmul(q, p)
        o += 1
    return o


def main():
    he = pickle.load(open("/tmp/he_build.pkl", "rb"))
    k1 = [tuple(p) for p in he["union_perms"][1]]
    assert len(k1) == 3 and all(porder(g) == 2 for g in k1)

    # ------------------------------------------------ order-17 pair
    # deterministic sweep over words in the (involutive) K1 generators
    def word_perm(w):
        p = IDENT
        for i in w:
            p = pmul(p, k1[i])
        return p

    seventeens = []
    for length in range(3, 7):
        for w in itertools.product(range(3), repeat=length):
            ok = all(w[i] != w[i + 1] for i in range(length - 1))
            if not ok:
                continue
            p = word_perm(w)
            o = porder(p)
            if o % 17 == 0:
                e = o // 17
                h = IDENT
                for _ in range(e):
                    h = pmul(h, p)
                assert porder(h) == 17
                seventeens.append((list(w) * e, h))
                if len(seventeens) >= 8:
                    break
        if len(seventeens) >= 8:
            break
    assert len(seventeens) >= 2, "not enough order-17 elements"

    pair = None
    for (wa, ha), (wb, hb) in itertools.combinations(seventeens, 2):
        if gorder([ha, hb]) == S0_ORDER:
            pair = (wa, ha, wb, hb)
            break
    assert pair, "no order-17 generating pair"
    wa, ha, wb, hb = pair
    print(f"g17a: word len {len(wa)}, g17b: word len {len(wb)}", flush=True)
    # letters over the K1 alphabet [k0, k0⁻¹, k1, k1⁻¹, k2, k2⁻¹]
    wa_al = [2 * i for i in wa]
    wb_al = [2 * i for i in wb]
    assert evalw(wa_al, alphabet(k1)) == ha
    assert evalw(wb_al, alphabet(k1)) == hb

    gens = [ha, hb]

    # ------------------------------------------------ base inside Y
    grp = PermutationGroup([Permutation(list(g)) for g in gens])
    Y = sorted(grp.orbit(Y0))
    assert len(Y) == 136, len(Y)
    base, sizes = [], []
    sub = grp
    rem = S0_ORDER
    while sub.order() > 1:
        pt = next(x for x in Y if len(sub.orbit(x)) > 1)
        orb = sub.orbit(pt)
        base.append(pt)
        sizes.append(len(orb))
        sub = sub.stabilizer(pt)
    prod = 1
    for s in sizes:
        prod *= s
    print(f"S0 base {base} sizes {sizes} product {prod}", flush=True)
    assert prod == S0_ORDER and all(b in Y for b in base)

    # ------------------------------------------------ layered chain
    levels = []
    g = gens
    for k, pt in enumerate(base):
        target = S0_ORDER
        for s in sizes[: k + 1]:
            target //= s
        tr, ng, nw = build_level(pt, g, target)
        assert len(tr) == sizes[k]
        alpha = alphabet(g)
        bad = sum(1 for w, p in zip(nw, ng) if evalw(w, alpha) != p)
        print(f"level {k}: pt={pt} orbit={len(tr)} stab={target} "
              f"gens={len(ng)} maxword={max((len(w) for w in nw), default=0)} "
              f"mismatch={bad}", flush=True)
        assert bad == 0
        levels.append({"pt": pt, "gens": g,
                       "orbit": {x: tr[x][0] for x in tr},
                       "words": {x: tr[x][1] for x in tr},
                       "next_words": nw})
        g = ng
    assert not g

    # ------------------------------------------------ chain data
    tr, paths, union = [], [], []
    for k, lv in enumerate(levels):
        gk = [tuple(x) for x in lv["gens"]]
        t, p = bfs_paths(base[k], gk)
        assert len(t) == sizes[k]
        assert all(t[x] == lv["orbit"][x] for x in t)
        tr.append(t)
        paths.append(p)
        union.append(gk)

    nlev = len(base)
    sift = {}
    for k in range(nlev):
        rows = []
        for x in sorted(tr[k]):
            for si, s in enumerate(union[k]):
                y = s[x]
                r = pmul(pmul(tr[k][x], s), pinv(tr[k][y]))
                factors = []
                for j in range(k + 1, nlev):
                    yj = r[base[j]]
                    assert yj in tr[j], f"S0 level {k}: sift escaped at {j}"
                    r = pmul(r, pinv(tr[j][yj]))
                    if yj != base[j]:
                        factors.append((j, yj))
                assert r == IDENT
                rows.append((x, si, factors))
        sift[k] = rows
        print(f"S0 level {k}: {len(rows)} sift certificates", flush=True)

    # ------------------------------------------------ Y suborbits (rank 3)
    # suborbits of Stab_S0(Y0) on Y, with BFS paths over the level-1 gens
    ysub = []
    seen = {base[0]}
    for p0 in Y:
        if p0 in seen:
            continue
        t, pth = bfs_paths(p0, union[1])
        pts = sorted(t)
        assert set(pts) <= set(Y) and not (set(pts) & seen)
        seen |= set(pts)
        ysub.append({"pt": p0, "orbit": pts, "paths": pth,
                     "depth": max(len(w) for w in pth.values())})
    szs = sorted(len(s["orbit"]) for s in ysub)
    print(f"Y-suborbits: {szs}", flush=True)
    assert szs == [60, 75], szs
    assert base[0] == Y0

    words = {k: levels[k - 1]["next_words"] for k in range(1, nlev)}
    out = {
        "g17_words_alpha1": [wa_al, wb_al],
        "Y": Y,
        "ysub": ysub,
        "BASE": base,
        "sizes": sizes,
        "nlev": nlev,
        "gens": union[0],
        "union_perms": union,
        "words": words,
        "orbits": {k: sorted(tr[k]) for k in range(nlev)},
        "paths": {k: paths[k] for k in range(nlev)},
        "sift_data": sift,
    }
    pickle.dump(out, open("/tmp/he_s0_build.pkl", "wb"))
    print(f"saved /tmp/he_s0_build.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

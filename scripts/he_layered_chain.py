"""Build a He stabiliser chain whose generators carry *layered* words.

Mirror of co2_layered_chain.py on the 2058-point representation from
he_coset_enum.py.  Base [0, 1, 2, 3, 4, 7] with orbit sizes
[2058, 425, 256, 3, 2, 3] (product 4030387200 = |He|); level 1's
stabiliser is the point stabiliser S4(4):2 of order 1958400.

sympy is used only as an order oracle while pruning the Schreier
generators; the emitted Lean modules re-verify the whole chain with
kernel-checked certificates.
"""

import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402

from sympy.combinatorics import Permutation, PermutationGroup  # noqa: E402

N = 2058
ORDER = 4030387200
BASE = [0, 1, 2, 3, 4, 7]
IDENT = tuple(range(N))


def gorder(perms):
    if not perms:
        return 1
    return PermutationGroup([Permutation(list(p)) for p in perms]).order()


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


def build_level(pt, gens, target):
    tr = orbit_transversal(pt, gens)
    alpha = alphabet(gens)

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
    src = pickle.load(open("/tmp/he_group.pkl", "rb"))
    a, b = (tuple(p) for p in src["perms"])
    assert gorder([a, b]) == ORDER, "generators do not generate He"

    # orbit sizes along BASE
    sizes = []
    gens = [a, b]
    rem = ORDER
    grp = PermutationGroup([Permutation(list(a)), Permutation(list(b))])
    for pt in BASE:
        orb = grp.orbit(pt)
        sizes.append(len(orb))
        grp = grp.stabilizer(pt)
    prod = 1
    for s in sizes:
        prod *= s
    print(f"BASE {BASE} sizes {sizes} product {prod}", flush=True)
    assert prod == ORDER, (sizes, prod)

    levels = []
    gens = [a, b]
    for k, pt in enumerate(BASE):
        target = ORDER
        for s in sizes[: k + 1]:
            target //= s
        tr, ng, nw = build_level(pt, gens, target)
        assert len(tr) == sizes[k], f"level {k}: orbit {len(tr)} != {sizes[k]}"
        alpha = alphabet(gens)
        bad = sum(1 for w, p in zip(nw, ng) if evalw(w, alpha) != p)
        print(
            f"level {k}: pt={pt} orbit={len(tr)} stab={target} "
            f"gens={len(ng)} maxword={max((len(w) for w in nw), default=0)} "
            f"mismatch={bad}",
            flush=True,
        )
        assert bad == 0
        levels.append(
            {
                "pt": pt,
                "gens": gens,
                "orbit": {x: tr[x][0] for x in tr},
                "words": {x: tr[x][1] for x in tr},
                "next_words": nw,
            }
        )
        gens = ng

    assert not gens, f"chain does not terminate: {len(gens)} residual gens"
    pickle.dump({"base": BASE, "sizes": sizes, "levels": levels},
                open("/tmp/he_layered.pkl", "wb"))
    print(f"saved /tmp/he_layered.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

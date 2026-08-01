"""Build a Co2 stabiliser chain whose generators carry *layered* words.

Every level-(k+1) generator is recorded as a word over the level-k generator
alphabet (letter 2*i = generator i, letter 2*i+1 = its inverse), never as a word
over the two original generators.  Flattening down to the 2-letter alphabet
would make the words explode multiplicatively (~10^5 letters by level 4);
layered words stay at 2*depth+1 <= ~40 letters, and on the Lean side subgroup
membership propagates level by level through `mul_mem` / `inv_mem`.

sympy is used only as an order oracle while pruning the Schreier generators.
Nothing it says is trusted downstream: the emitted Lean modules re-verify the
whole chain with kernel-checked certificates.
"""

import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402

from sympy.combinatorics import Permutation, PermutationGroup  # noqa: E402

N = 2300
ORDER = 42305421312000
IDENT = tuple(range(N))


def gorder(perms):
    """|<perms>| via sympy's BSGS (oracle only, never trusted in Lean)."""
    if not perms:
        return 1
    return PermutationGroup([Permutation(list(p)) for p in perms]).order()


def inv_word(w):
    """Inverse of a layered word: reverse, and flip each letter's parity."""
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
    """[g0, g0^-1, g1, g1^-1, ...] matching the letter numbering."""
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
    """BFS orbit of `pt`; returns {x: (perm, word over the gens alphabet)}."""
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
    """Orbit of `pt` under `gens`, plus a pruned generating set of its
    stabiliser with each new generator written over the `gens` alphabet."""
    tr = orbit_transversal(pt, gens)
    alpha = alphabet(gens)

    keep_p, keep_w = [], []
    seen = {IDENT}
    if target == 1:
        return tr, keep_p, keep_w
    cur = 1
    # Nearby orbit points first: their transversal words are the shortest.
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
    src = pickle.load(open("/tmp/co2_final23.pkl", "rb"))
    a, b = (tuple(p) for p in src["gens"])
    base = list(src["BASE"])
    sizes = list(src["sizes"])
    assert gorder([a, b]) == ORDER, "generators do not generate Co2"

    levels = []
    gens = [a, b]
    for k, pt in enumerate(base):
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
    prod = 1
    for s in sizes:
        prod *= s
    assert prod == ORDER
    pickle.dump({"base": base, "sizes": sizes, "levels": levels},
                open("/tmp/co2_layered.pkl", "wb"))
    print(f"saved /tmp/co2_layered.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

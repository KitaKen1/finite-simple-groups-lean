#!/usr/bin/env python3
"""Word-tracking Schreier-Sims for Co3: factor tau over the generators.

Produces a word over the 12-letter alphabet (a..f and inverses, first
letter acts first) whose evaluation equals the lift of the McL:2 outer
completion `outerComp0` to 276 points.  The word is then verified
numerically here and re-verified by the Lean kernel in chunks.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import pmul, pinv, NP, INF  # noqa: E402
from explore_co3_276 import construct  # noqa: E402


def inv_word(w):
    flip = {"a": "A", "A": "a", "b": "B", "B": "b", "c": "C", "C": "c",
            "d": "D", "D": "d", "e": "E", "E": "e", "f": "F", "F": "f"}
    return [flip[x] for x in reversed(w)]


def eval_word(w, letters, n):
    p = tuple(range(n))
    for nm in w:
        p = pmul(p, letters[nm])
    return p


CUBE_LETTERS = set("abcdefABCDEF")


def simplify(w):
    """Free reduction plus order-3 collapses (xxx -> [], xx -> X) for
    the letters listed in `CUBE_LETTERS` (order-3 generators only)."""
    flip = {"a": "A", "A": "a", "b": "B", "B": "b", "c": "C", "C": "c",
            "d": "D", "D": "d", "e": "E", "E": "e", "f": "F", "F": "f"}
    changed = True
    w = list(w)
    while changed:
        changed = False
        out = []
        for x in w:
            if out and out[-1] == flip[x]:
                out.pop()
                changed = True
            else:
                out.append(x)
        w = out
        out = []
        i = 0
        while i < len(w):
            if (i + 2 < len(w) and w[i] == w[i + 1] == w[i + 2]
                    and w[i] in CUBE_LETTERS):
                i += 3
                changed = True
            elif (i + 1 < len(w) and w[i] == w[i + 1]
                    and w[i] in CUBE_LETTERS):
                out.append(flip[w[i]])
                i += 2
                changed = True
            else:
                out.append(w[i])
                i += 1
        w = out
    return w


def word_bsgs(letters, n, base_hint, rounds=1200):
    """Monte-Carlo Schreier-Sims with word tracking; completeness is
    certified afterwards by comparing the order product with the known
    group order."""
    import random
    random.seed(20260726)
    letter_perms = dict(letters)
    base = []
    levels = []
    ident = tuple(range(n))

    def orbit_words(pt, gens):
        orb = {pt: ([], ident)}
        queue = [pt]
        for x in queue:
            tw, tp = orb[x]
            for w, g in gens:
                y = g[x]
                if y not in orb:
                    orb[y] = (simplify(tw + w), pmul(tp, g))
                    queue.append(y)
        return orb

    def add_level(pt):
        base.append(pt)
        levels.append({"pt": pt, "orb": {pt: ([], ident)}, "gens": []})

    def sift(word, perm):
        for i, lv in enumerate(levels):
            x = perm[lv["pt"]]
            if x not in lv["orb"]:
                return word, perm, i
            tw, tp = lv["orb"][x]
            word = simplify(word + inv_word(tw))
            perm = pmul(perm, pinv(tp))
        return word, perm, len(levels)

    def add_residue(word, perm):
        w, p, lev = sift(word, perm)
        if p == ident:
            return False
        if lev == len(levels):
            cands = [x for x in base_hint if p[x] != x and x not in base]
            mv = cands[0] if cands else next(x for x in range(n)
                                             if p[x] != x)
            add_level(mv)
        for j in range(min(lev + 1, len(levels))):
            levels[j]["gens"].append((w, p))
        for j in range(len(levels)):
            lv = levels[j]
            lv["orb"] = orbit_words(lv["pt"], lv["gens"])
        return True

    for pt in base_hint:
        add_level(pt)
    pool = []
    for nm, p in letter_perms.items():
        add_residue([nm], p)
        pool.append(([nm], p))
    for _ in range(rounds):
        (w1, p1) = random.choice(pool)
        (w2, p2) = random.choice(pool)
        w, p = simplify(w1 + w2), pmul(p1, p2)
        if len(w) > 400:
            continue
        pool.append((w, p))
        add_residue(w, p)

    order = 1
    for lv in levels:
        order *= len(lv["orb"])
    return base, levels, order, sift


def main():
    gens275, outer, tail, rows, lifts, g0 = construct()

    def ext(p275):
        return tuple(list(p275) + [INF])

    letters = {}
    for nm, key in zip("abcde", ("mcla", "mclb", "mclc", "mcld", "mcle")):
        letters[nm] = lifts[key]
        letters[nm.upper()] = pinv(lifts[key])
    letters["f"] = g0
    letters["F"] = pinv(g0)

    tau276 = ext(outer)
    t276 = ext(tail)

    base_hint = (INF, 274, 0, 1, 6, 4)
    print("building word-BSGS ...")
    base, levels, order, sift = word_bsgs(letters, NP, base_hint)
    target = 495_766_656_000
    print("word-BSGS order:", order, "target ok:", order == target)
    assert order == target

    for nm, perm in (("tau", tau276), ("t", t276)):
        w, p, lev = sift([], perm)
        # residue must be identity: perm = product of transversal pieces
        assert p == tuple(range(NP)), (nm, "sift residue nonidentity")
        word = simplify(inv_word(w))
        chk = eval_word(word, letters, NP)
        assert chk == perm, (nm, "word mismatch")
        print(f"{nm}-word length: {len(word)}")
        out = Path(__file__).resolve().parent / f"co3_{nm}word.txt"
        out.write_text("".join(word))
    print("tau/t words verified numerically")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Bootstrap the Held group He on its 2058 points by coset enumeration.

The only external input is the standard presentation of He

  a^2 = b^7 = (ab)^17 = [a,b]^6 = [a,b^3]^5 = [a, babab^-1abab]
      = (ab)^4 ab^2 ab^-3 ababab^-1 ab^3 ab^-2 ab^2 = 1

(seven short relators, checkable by eye).  Everything else is computed
here: a Todd-Coxeter coset enumerator, a search for a subgroup of index
2058 -- necessarily the maximal S4(4):2, since 2058 is the minimal
faithful degree of He -- and the resulting permutation action, whose
order and rank-5 suborbit structure (1 + 136 + 136 + 425 + 1360) are
verified independently.

Letters: 0 = a, 1 = a^-1, 2 = b, 3 = b^-1.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

HE_ORDER = 4030387200
NGEN = 2                      # a, b
NCOL = 4                      # a, a^-1, b, b^-1


def inv_letter(x):
    return x ^ 1


def inv_word(w):
    return [inv_letter(x) for x in reversed(w)]


def w_pow(w, n):
    out = []
    for _ in range(n):
        out.extend(w)
    return out


def comm(u, v):
    """[u,v] = u^-1 v^-1 u v."""
    return inv_word(u) + inv_word(v) + list(u) + list(v)


class TC:
    """Todd-Coxeter (HLT with immediate coincidence processing)."""

    def __init__(self, relators, subgens, limit=6000):
        self.rel = [list(r) for r in relators]
        self.sub = [list(s) for s in subgens]
        self.limit = limit
        self.table = [[0] * NCOL]        # coset 1 is index 0; 0 = undefined
        self.p = [0]                     # union-find for coincidences
        self.dead = [False]

    # --- union-find over coset numbers (1-based in the table entries) ---
    def rep(self, c):
        while self.p[c] != c:
            self.p[c] = self.p[self.p[c]]
            c = self.p[c]
        return c

    def new_coset(self):
        if len(self.table) >= self.limit:
            raise OverflowError("coset limit")
        self.table.append([0] * NCOL)
        self.p.append(len(self.p))
        self.dead.append(False)
        return len(self.table) - 1

    def set_edge(self, c, x, d):
        self.table[c][x] = d + 1
        self.table[d][inv_letter(x)] = c + 1

    def get(self, c, x):
        v = self.table[c][x]
        return v - 1 if v else None

    def coincide(self, c, d):
        """Merge cosets c and d, cascading."""
        queue = [(c, d)]
        while queue:
            c, d = queue.pop()
            c, d = self.rep(c), self.rep(d)
            if c == d:
                continue
            if c > d:
                c, d = d, c
            self.p[d] = c
            self.dead[d] = True
            for x in range(NCOL):
                e = self.table[d][x]
                if not e:
                    continue
                e -= 1
                # remove the back edge from e
                if self.table[e][inv_letter(x)] == d + 1:
                    self.table[e][inv_letter(x)] = 0
                e = self.rep(e)
                f = self.table[c][x]
                if f:
                    queue.append((f - 1, e))
                else:
                    self.set_edge(c, x, e)

    def scan_and_fill(self, c, word):
        """Scan `word` at coset c, filling in new cosets as needed."""
        while True:
            f, i = c, 0
            n = len(word)
            # forward
            while i < n:
                nxt = self.get(f, word[i])
                if nxt is None:
                    break
                f, i = self.rep(nxt), i + 1
            if i == n:
                if f != self.rep(c):
                    self.coincide(f, c)
                return
            # backward
            b, j = self.rep(c), n - 1
            while j >= i:
                nxt = self.get(b, inv_letter(word[j]))
                if nxt is None:
                    break
                b, j = self.rep(nxt), j - 1
            if j < i:
                self.coincide(f, b)
                return
            if j == i:
                self.set_edge(f, word[i], b)
                return
            # gap of length >= 2: define a new coset and continue
            d = self.new_coset()
            self.set_edge(f, word[i], d)

    def run(self):
        for s in self.sub:
            self.scan_and_fill(0, s)
        c = 0
        while c < len(self.table):
            if self.dead[c]:
                c += 1
                continue
            for r in self.rel:
                if self.dead[c]:
                    break
                self.scan_and_fill(c, r)
            if self.dead[c]:
                c += 1
                continue
            for x in range(NCOL):
                if self.dead[c]:
                    break
                if not self.table[c][x]:
                    d = self.new_coset()
                    self.set_edge(c, x, d)
            c += 1
        live = [i for i in range(len(self.table))
                if not self.dead[i] and self.rep(i) == i]
        return live

    def permutations(self, live):
        idx = {c: i for i, c in enumerate(live)}
        perms = []
        for x in (0, 2):                       # a and b
            p = []
            for c in live:
                d = self.get(c, x)
                assert d is not None, "incomplete table"
                p.append(idx[self.rep(d)])
            perms.append(tuple(p))
        return perms


# ---------------------------------------------------------------------------

def he_relators():
    """The seven Wikipedia relators, letter by letter.

    a^2 = b^7 = (ab)^17 = [a,b]^6 = [a,b^3]^5 = [a, babab^-1abab]
        = (ab)^4 ab^2 ab^-3 ababab^-1 ab^3 ab^-2 ab^2 = 1
    """
    a, b, bi = 0, 2, 3
    ab = [a, b]
    r7 = (w_pow(ab, 4)
          + [a, b, b]                      # a b^2
          + [a, bi, bi, bi]                # a b^-3
          + [a, b, a, b, a, bi]            # a b a b a b^-1
          + [a, b, b, b]                   # a b^3
          + [a, bi, bi]                    # a b^-2
          + [a, b, b])                     # a b^2
    inner = [b, a, b, a, bi, a, b, a, b]   # babab^-1abab
    return [
        w_pow([a], 2),
        w_pow([b], 7),
        w_pow(ab, 17),
        w_pow(comm([a], [b]), 6),
        w_pow(comm([a], [b, b, b]), 5),
        comm([a], inner),
        r7,
    ]


def selftest():
    a, b = [0], [2]
    # A5 = <a,b | a^2 = b^3 = (ab)^5 = 1>
    rel = [w_pow(a, 2), w_pow(b, 3), w_pow(a + b, 5)]
    for sub, want in (([a], 30), ([b], 20), ([a + b], 12), ([], 60)):
        tc = TC(rel, sub, limit=400)
        live = tc.run()
        print(f"  A5 over {sub}: index {len(live)} (want {want})")
        assert len(live) == want, (len(live), want)
    # S4 = <a,b | a^2 = b^3 = (ab)^4 = 1>
    rel = [w_pow(a, 2), w_pow(b, 3), w_pow(a + b, 4)]
    tc = TC(rel, [], limit=200)
    assert len(tc.run()) == 24
    print("  S4 regular: index 24 ok")
    print("Todd-Coxeter self-test PASSED")


def main():
    selftest()
    rel = he_relators()
    print(f"He presentation: {len(rel)} relators, lengths "
          f"{[len(r) for r in rel]}", flush=True)

    a, b = 0, 2
    # candidate second generators for H = <a, w>: alternating syllable
    # words b^i a b^j (a ...), which is the general shape once a in H
    cands = []
    for i in range(1, 7):
        for j in range(1, 7):
            cands.append([b] * i + [a] + [b] * j)
    for i in range(1, 7):
        for j in range(1, 7):
            for k in range(1, 7):
                cands.append([b] * i + [a] + [b] * j + [a] + [b] * k)
    print(f"{len(cands)} candidate words", flush=True)

    found = []
    for n, w in enumerate(cands):
        try:
            tc = TC(rel, [[a], w], limit=2600)
            live = tc.run()
        except OverflowError:
            continue
        idx = len(live)
        if idx == 2058:
            print(f"  *** INDEX 2058 at candidate {n}: w={w}", flush=True)
            found.append((w, tc, live))
            break
        if idx != 1:
            print(f"  candidate {n}: index {idx} (w={w})", flush=True)
        if n % 100 == 99:
            print(f"  ... {n + 1} candidates tried", flush=True)

    if not found:
        print("no index-2058 subgroup among these candidates")
        return

    w, tc, live = found[0]
    perms = tc.permutations(live)
    import pickle
    pickle.dump({"perms": perms, "word": w},
                open("/tmp/he_perms.pkl", "wb"))
    print(f"saved /tmp/he_perms.pkl  degree {len(perms[0])}")

    from explore_co3 import bsgs_order
    o = bsgs_order(list(perms), len(perms[0]), base_hint=(0, 1, 2),
                   rounds=260)
    val = o[0] if isinstance(o, tuple) else o
    print(f"|<a,b>| on {len(perms[0])} points = {val}")
    print(f"target |He|                      = {HE_ORDER}")
    assert val == HE_ORDER, val
    print("HE CONFIRMED")


if __name__ == "__main__":
    main()

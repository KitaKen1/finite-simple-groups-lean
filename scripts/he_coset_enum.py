#!/usr/bin/env python3
"""Derive the 2058-point permutation representation of He by coset
enumeration, from the presentation alone.

Only external input: the 7-relator presentation of He on its standard
generators (explore_he.he_relators, checkable by eye) and the fact —
stated in ATLAS HeG1-P1.M, and *verified from scratch here* by the
enumeration itself — that

    M1 = < a, a^(b^2), a^(b^-2) >

has index 2058 (it is the maximal S4(4):2).  Everything downstream
(order, transitivity, suborbits) is recomputed and asserted.

Enumerator: HLT with Havas-style lookahead + table compaction (TC3).
The involution a is scanned as a two-letter relator a·a; on a full
table we scan [current, n) fill-free against all relators to force
coincidences, then renumber the live cosets and continue.  On this
presentation the third lookahead collapses the table outright:

    5000000 -> 3603703 -> 4593712 -> 2058 live   (~6.5 min, <300 MB)

Deterministic (no randomness in the enumeration; the BSGS order check
uses explore_co3.bsgs_order's seeded Monte-Carlo).

Output: /tmp/he_group.pkl  {perms: [a, b], suborbits, sub}
"""
import pickle
import sys
from array import array
from bisect import bisect_left
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import bsgs_order, pmul, pinv, porder  # noqa: E402
from explore_he import he_relators, HE_ORDER  # noqa: E402

N = 2058
NCOL = 4


def inv_letter(x):
    return x ^ 1


class Full(Exception):
    pass


class TC3:
    """HLT + lookahead + compaction coset enumerator (flat arrays)."""

    def __init__(self, rel, sub, limit):
        self.rel = sorted([list(r) for r in rel], key=len)
        self.sub = [list(s) for s in sub]
        self.limit = limit
        self.t = array('i', bytes(4 * NCOL * (limit + 2)))
        self.p = array('i', bytes(4 * (limit + 2)))
        self.n = 1
        self.p[0] = 0

    def rep(self, c):
        r = c
        while self.p[r] != r:
            r = self.p[r]
        while self.p[c] != r:
            self.p[c], c = r, self.p[c]
        return r

    def new(self):
        if self.n >= self.limit:
            raise Full
        c = self.n
        self.n += 1
        self.p[c] = c
        return c

    def edge(self, c, x, d):
        self.t[c * NCOL + x] = d + 1
        self.t[d * NCOL + inv_letter(x)] = c + 1

    def get(self, c, x):
        v = self.t[c * NCOL + x]
        return v - 1 if v else None

    def coincide(self, c, d):
        q = [(c, d)]
        while q:
            c, d = q.pop()
            c, d = self.rep(c), self.rep(d)
            if c == d:
                continue
            if c > d:
                c, d = d, c
            self.p[d] = c
            for x in range(NCOL):
                e = self.t[d * NCOL + x]
                if not e:
                    continue
                e -= 1
                if self.t[e * NCOL + inv_letter(x)] == d + 1:
                    self.t[e * NCOL + inv_letter(x)] = 0
                e = self.rep(e)
                f = self.t[c * NCOL + x]
                if f:
                    q.append((f - 1, e))
                else:
                    self.edge(c, x, e)

    def scan(self, c, w, fill):
        while True:
            f, i, n = self.rep(c), 0, len(w)
            while i < n:
                nx = self.get(f, w[i])
                if nx is None:
                    break
                f, i = self.rep(nx), i + 1
            if i == n:
                if f != self.rep(c):
                    self.coincide(f, self.rep(c))
                return
            b, j = self.rep(c), n - 1
            while j >= i:
                nx = self.get(b, inv_letter(w[j]))
                if nx is None:
                    break
                b, j = self.rep(nx), j - 1
            if j < i:
                self.coincide(f, b)
                return
            if j == i:
                self.edge(f, w[i], b)
                return
            if not fill:
                return
            self.edge(f, w[i], self.new())

    def lookahead_compact(self, cur, verbose=False):
        for c in range(cur, self.n):
            if self.rep(c) != c:
                continue
            for r in self.rel:
                if self.rep(c) != c:
                    break
                self.scan(c, r, False)
        live = [i for i in range(self.n) if self.rep(i) == i]
        m = {}
        for i, c in enumerate(live):
            m[c] = i
        t2 = array('i', bytes(4 * NCOL * (self.limit + 2)))
        for i, c in enumerate(live):
            base = c * NCOL
            for x in range(NCOL):
                v = self.t[base + x]
                if v:
                    t2[i * NCOL + x] = m[self.rep(v - 1)] + 1
        self.t = t2
        for i in range(len(live)):
            self.p[i] = i
        oldn, self.n = self.n, len(live)
        if verbose:
            print(f"    lookahead: {oldn} -> {self.n} live", flush=True)
        return bisect_left(live, cur)

    def run(self, verbose=False):
        for s in self.sub:
            while True:
                try:
                    self.scan(0, s, True)
                    break
                except Full:
                    self.lookahead_compact(0, verbose)
        c = 0
        while c < self.n:
            if self.rep(c) != c:
                c += 1
                continue
            try:
                for r in self.rel:
                    if self.rep(c) != c:
                        break
                    self.scan(c, r, True)
                if self.rep(c) == c:
                    for x in range(NCOL):
                        if self.rep(c) != c:
                            break
                        if not self.t[c * NCOL + x]:
                            self.edge(c, x, self.new())
                c += 1
            except Full:
                oldn = self.n
                c = self.lookahead_compact(c, verbose)
                if self.n > 0.95 * oldn:
                    raise OverflowError("lookahead recovered <5%")
        return [i for i in range(self.n) if self.rep(i) == i]

    def perms(self, live):
        idx = {c: i for i, c in enumerate(live)}
        out = []
        for x in (0, 2):
            out.append(tuple(idx[self.rep(self.get(c, x))] for c in live))
        return out


def main():
    a, ai, b, bi = 0, 1, 2, 3
    rel = he_relators()
    sub = [[a], [bi, bi, a, b, b], [b, b, a, bi, bi]]
    tc = TC3(rel, sub, limit=5_000_000)
    live = tc.run(verbose=True)
    assert len(live) == N, len(live)
    print(f"index {len(live)}", flush=True)
    pa, pb = tc.perms(live)

    assert porder(pa) == 2 and porder(pb) == 7
    assert porder(pmul(pa, pb)) == 17
    val, bs, sizes = bsgs_order([pa, pb], N, base_hint=(0, 1, 2),
                                rounds=300)
    print(f"|<a,b>| = {val}  base {bs} sizes {sizes}", flush=True)
    assert val == HE_ORDER, val

    # transitivity + Schreier generators of Stab(0) + suborbits
    gens = [pa, pb]
    transv = {0: tuple(range(N))}
    queue = [0]
    for x in queue:
        for g in gens:
            y = g[x]
            if y not in transv:
                transv[y] = pmul(transv[x], g)
                queue.append(y)
    assert len(transv) == N
    sgens = set()
    for x in range(N):
        for g in gens:
            s = pmul(pmul(transv[x], g), pinv(transv[g[x]]))
            assert s[0] == 0
            if any(s[i] != i for i in range(N)):
                sgens.add(s)
    sgens = list(sgens)
    seen = [False] * N
    suborbits = []
    for p in range(N):
        if seen[p]:
            continue
        orb = [p]
        seen[p] = True
        for x in orb:
            for g in sgens:
                y = g[x]
                if not seen[y]:
                    seen[y] = True
                    orb.append(y)
        suborbits.append(sorted(orb))
    szs = sorted(len(o) for o in suborbits)
    print("suborbit sizes:", szs, flush=True)
    assert szs == [1, 136, 136, 425, 1360], szs

    pickle.dump({"perms": [pa, pb], "suborbits": suborbits, "sub": sub},
                open("/tmp/he_group.pkl", "wb"))
    print("HE BOOTSTRAP COMPLETE — saved /tmp/he_group.pkl")


if __name__ == "__main__":
    main()

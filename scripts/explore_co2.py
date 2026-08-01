#!/usr/bin/env python3
"""Bootstrap the Conway group Co2 on 2300 points, from first principles.

Construction (everything built here, nothing imported from tables):

  1. the extended binary Golay code [24,12,8] from the quadratic-residue
     generator polynomial mod 23, extended by an overall parity bit;
  2. the Leech lattice in the integral scaling (minimal norm 32):
     x ∈ Z^24 lies in Λ iff all coordinates are congruent mod 2 to some
     m, the set {i : x_i ≡ m+2 (mod 4)} is a Golay codeword, and
     Σ x_i ≡ 4m (mod 8).  Its 196560 minimal vectors have the three
     classical shapes;
  3. a fixed minimal vector v = (4,4,0^22); the 4600 minimal vectors w
     with v·w = 16 fall into 2300 pairs {w, v-w}, and those pairs are
     the points of the rank-3 action of Co2 = Stab_{Co0}(v);
  4. the rank-3 graph on the 2300 points, expected to be the strongly
     regular graph srg(2300, 891, 378, 324).

Deterministic; no external data.
"""

import itertools
import sys
from math import comb

N = 24


# ---------------------------------------------------------------------------
# 1. The extended binary Golay code
# ---------------------------------------------------------------------------

def golay_code():
    """The [24,12,8] extended Golay code as a list of 24-bit masks."""
    # binary [23,12,7] QR code: generator g(x) = x^11 + x^10 + x^6
    # + x^5 + x^4 + x^2 + 1
    gpoly = (1 << 11) | (1 << 10) | (1 << 6) | (1 << 5) | (1 << 4) \
        | (1 << 2) | 1
    words23 = []
    for msg in range(1 << 12):
        # multiply msg(x) * g(x) mod 2, degree < 23
        w = 0
        for i in range(12):
            if msg >> i & 1:
                w ^= gpoly << i
        words23.append(w)
    assert len(set(words23)) == 1 << 12
    words = []
    for w in words23:
        if bin(w).count("1") % 2:
            w |= 1 << 23          # overall parity bit
        words.append(w)
    words = sorted(set(words))
    assert len(words) == 1 << 12, len(words)
    weights = sorted({bin(w).count("1") for w in words})
    assert weights == [0, 8, 12, 16, 24], weights
    octads = [w for w in words if bin(w).count("1") == 8]
    assert len(octads) == 759, len(octads)
    # Steiner check: every 5-set lies in exactly one octad
    cover = {}
    for w in octads:
        pts = [i for i in range(N) if w >> i & 1]
        for q in itertools.combinations(pts, 5):
            assert q not in cover
            cover[q] = w
    assert len(cover) == comb(N, 5) == 759 * 56
    print("Golay code: 4096 words, weights", weights,
          "; 759 octads form S(5,8,24)")
    return set(words), octads


# ---------------------------------------------------------------------------
# 2. Leech lattice minimal vectors (norm 32)
# ---------------------------------------------------------------------------

def in_leech(x, code):
    m = x[0] % 2
    if any(xi % 2 != m for xi in x):
        return False
    mask = 0
    for i, xi in enumerate(x):
        if (xi - m - 2) % 4 == 0:
            mask |= 1 << i
    if mask not in code:
        return False
    return sum(x) % 8 == (4 * m) % 8


def minimal_vectors(code, octads):
    """The 196560 vectors of norm 32, by shape."""
    vecs = []
    # shape (±4^2, 0^22)
    for i, j in itertools.combinations(range(N), 2):
        for si in (4, -4):
            for sj in (4, -4):
                x = [0] * N
                x[i], x[j] = si, sj
                assert in_leech(x, code)
                vecs.append(tuple(x))
    n1 = len(vecs)
    assert n1 == 4 * comb(N, 2) == 1104, n1
    # shape (±2^8, 0^16) on an octad, even number of minus signs
    for w in octads:
        pts = [i for i in range(N) if w >> i & 1]
        for signs in range(1 << 8):
            if bin(signs).count("1") % 2:
                continue
            x = [0] * N
            for k, p in enumerate(pts):
                x[p] = -2 if signs >> k & 1 else 2
            assert in_leech(x, code)
            vecs.append(tuple(x))
    n2 = len(vecs) - n1
    assert n2 == 759 * 128 == 97152, n2
    # shape (∓3, ±1^23)
    for j in range(N):
        for w in code:
            # coordinates: x_i = -3 if i == j else ±1 with sign set by w
            for base in (1, -1):
                x = [0] * N
                for i in range(N):
                    x[i] = -1 if (w >> i & 1) else 1
                x[j] = -3 * x[j] if base == 1 else 3 * x[j]
                if sum(xi * xi for xi in x) != 32:
                    continue
                if in_leech(x, code):
                    vecs.append(tuple(x))
    vecs = sorted(set(vecs))
    n3 = len(vecs) - n1 - n2
    print(f"minimal vectors: {n1} + {n2} + {n3} = {len(vecs)}")
    assert len(vecs) == 196560, len(vecs)
    return vecs


# ---------------------------------------------------------------------------
# 3. The 2300 points
# ---------------------------------------------------------------------------

def points_2300(vecs):
    v = tuple([4, 4] + [0] * 22)
    assert v in set(vecs)
    sel = [w for w in vecs if sum(a * b for a, b in zip(v, w)) == 16]
    print("vectors with v.w = 16:", len(sel))
    assert len(sel) == 4600, len(sel)
    seen = set()
    pairs = []
    selset = set(sel)
    for w in sel:
        if w in seen:
            continue
        u = tuple(a - b for a, b in zip(v, w))
        assert u in selset, "pair partner missing"
        seen.add(w)
        seen.add(u)
        pairs.append(tuple(sorted([w, u])))
    pairs.sort()
    print("points (pairs {w, v-w}):", len(pairs))
    assert len(pairs) == 2300, len(pairs)
    return v, pairs


def graph_2300(v, pairs):
    """Inner-product profile between pairs, and the rank-3 split."""
    reps = [p[0] for p in pairs]
    from collections import Counter
    prof = Counter()
    sample = reps[:60]
    for a in sample:
        for b in reps:
            if a == b:
                continue
            ip = sum(x * y for x, y in zip(a, b))
            partner = tuple(x - y for x, y in zip(v, b))
            ip2 = sum(x * y for x, y in zip(a, partner))
            prof[tuple(sorted((ip, ip2)))] += 1
    print("unordered inner-product profiles (60 rows):")
    for k, c in sorted(prof.items()):
        print("   ", k, c, "->", c / len(sample))
    return prof


def main():
    code, octads = golay_code()
    vecs = minimal_vectors(code, octads)
    v, pairs = points_2300(vecs)
    graph_2300(v, pairs)


if __name__ == "__main__":
    main()


# ---------------------------------------------------------------------------
# 4. Generators of Co2 = Stab_{Co0}(v)
# ---------------------------------------------------------------------------

def sextet_of(tetrad, octads):
    """The six tetrads of the sextet determined by `tetrad`."""
    t = set(tetrad)
    parts = [sorted(t)]
    rest = set(range(N)) - t
    while rest:
        p = min(rest)
        # the unique octad through t ∪ {p, ...}: the partner tetrad is
        # the octad containing t and p, minus t
        found = None
        for w in octads:
            pts = {i for i in range(N) if w >> i & 1}
            if t <= pts and p in pts:
                found = sorted(pts - t)
                break
        assert found is not None and len(found) == 4, (p, found)
        parts.append(found)
        rest -= set(found)
    assert len(parts) == 6 and sum(len(p) for p in parts) == N
    return parts


def xi_matrix(sextet):
    """Conway's ξ for a sextet: on each tetrad, x ↦ x - (1/2)·(sum)·1."""
    def act(x):
        y = list(x)
        for tet in sextet:
            s = sum(x[i] for i in tet)
            if s % 2:
                return None
            for i in tet:
                y[i] = x[i] - s // 2
        return tuple(y)
    return act


def monomial_gens(code, m24_perms):
    """Coordinate permutations fixing {0,1} and sign flips avoiding it."""
    gens = []
    for p in m24_perms:
        if {p[0], p[1]} == {0, 1}:
            gens.append(("perm", p))
    basis = []
    span = {0}
    for w in sorted(code):
        if w & 3:
            continue
        if w not in span:
            basis.append(w)
            span |= {w ^ s for s in span}
    print("sign-flip subcode avoiding {0,1}: dim", len(basis),
          "size", len(span))
    for w in basis:
        gens.append(("sign", w))
    return gens

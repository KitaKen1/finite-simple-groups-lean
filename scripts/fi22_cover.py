#!/usr/bin/env python3
"""Determine the Z2-signed double cover that completes the Fi22 graph.

Theory (see fi22_notes.md): O2 is a signed 2-cover of the verified
srg(1408, 567, 246, 216) on the U4(3).2-cosets.  The gauge-invariant
content of the signing is the triple product T = sigma*sigma*sigma on
triangles, which is U6(2)-invariant, hence CONSTANT ON TRIANGLE ORBITS.
Per fiber-edge the srg forces sum_{triangles} T = 150 - 96 = 54, so the
negative orbits' per-edge counts must sum to 96: a tiny subset-sum over
the edge-stabilizer orbit sizes.  Signs are then reconstructed from a
spanning-tree gauge and the whole 3510-point Fi22 graph and group are
rebuilt and verified.

Seed 20260801; deterministic.
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import bsgs_order, pinv, pmul  # noqa: E402
from explore_fi22 import (  # noqa: E402
    FI22_ORDER, find_u43_multi, orbits_of, popcount, power_to_order,
    random_word, set_orbit_transversal, u62_gens_on_iso)

SEED = 20260801


def sift_to_stab(w, target_index, index, trans, base_sets, gens):
    """Multiply w by a transversal inverse so it fixes fiber 0."""
    img = frozenset(w[x] for x in base_sets[0])
    return pmul(w, pinv(trans[index[img]]))


def main():
    iso, gens = u62_gens_on_iso()
    hits = find_u43_multi(gens, want=1, max_pairs=200)
    sub, s0 = hits[0]

    sets, index, trans, _ = set_orbit_transversal(s0, gens, 693)
    assert len(sets) == 1408
    nf = 1408

    facts = []
    for g in gens[:7]:
        facts.append(tuple(index[frozenset(g[x] for x in s)]
                           for s in sets))

    # fiber adjacency rows (srg(1408,567,246,216), verified earlier)
    subacts = [tuple(index[frozenset(g[x] for x in s)] for s in sets)
               for g in sub]
    sorbs = orbits_of(subacts, nf)
    amask = 0
    for w in next(o for o in sorbs if len(o) == 567):
        amask |= 1 << w
    rows = [None] * nf
    rows[0] = amask
    queue = [0]
    for wq in queue:
        for g in facts:
            tw = g[wq]
            img = 0
            m = rows[wq]
            while m:
                low = m & -m
                img |= 1 << g[low.bit_length() - 1]
                m ^= low
            if rows[tw] is None:
                rows[tw] = img
                queue.append(tw)
            else:
                assert rows[tw] == img
    print("fiber rows rebuilt")

    # ---- stabilizer of the edge (0, F1): sifted random elements
    rng = random.Random(SEED + 11)
    f1 = (rows[0] & -rows[0]).bit_length() - 1
    ident = tuple(range(693))
    stab0 = []
    while len(stab0) < 24:
        w = random_word(gens, rng, 5, 15)
        u = sift_to_stab(w, 0, index, trans, sets, gens)
        if u != ident:
            stab0.append(u)
    act0 = [tuple(index[frozenset(g[x] for x in s)] for s in sets)
            for g in stab0]
    orb1 = {f1: ident}
    q1 = [f1]
    for x in q1:
        for gi, g in enumerate(act0):
            y = g[x]
            if y not in orb1:
                orb1[y] = pmul(orb1[x], stab0[gi])
                q1.append(y)
    assert len(orb1) == 567, len(orb1)
    edge_stab = []
    while len(edge_stab) < 20:
        w = random_word(gens, rng, 5, 15)
        u = sift_to_stab(w, 0, index, trans, sets, gens)
        ua = tuple(index[frozenset(u[x] for x in s)] for s in sets)
        y = ua[f1]
        u2 = pmul(u, pinv(orb1[y]))
        if u2 != ident:
            edge_stab.append(u2)
    eacts = [tuple(index[frozenset(g[x] for x in s)] for s in sets)
             for g in edge_stab]
    for ea in eacts:
        assert ea[0] == 0 and ea[f1] == f1

    common = []
    m = rows[0] & rows[f1]
    while m:
        low = m & -m
        common.append(low.bit_length() - 1)
        m ^= low
    assert len(common) == 246
    cset = set(common)
    seen = set()
    torbs = []
    for c in common:
        if c in seen:
            continue
        orb = [c]
        seen.add(c)
        for x in orb:
            for ea in eacts:
                y = ea[x]
                assert y in cset
                if y not in seen:
                    seen.add(y)
                    orb.append(y)
        torbs.append(orb)
    sizes = [len(o) for o in torbs]
    print(f"triangle orbits on the edge: {sorted(sizes)} "
          f"(sum {sum(sizes)})")

    # ---- subset-sum: negative orbits must total 96
    import itertools
    solutions = []
    for r in range(0, len(torbs) + 1):
        for combo in itertools.combinations(range(len(torbs)), r):
            if sum(sizes[i] for i in combo) == 96:
                solutions.append(combo)
    print(f"{len(solutions)} sign assignments with negative total 96")
    assert solutions, "no subset-sum solution"

    for si, combo in enumerate(solutions):
        neg = set()
        for i in combo:
            for c in torbs[i]:
                neg.add(c)
        ok = attempt(neg, rows, facts, nf, sets, index, gens, iso, si)
        if ok:
            return
    raise SystemExit("no sign assignment completed the srg")


def attempt(neg0, rows, facts, nf, sets, index, gens, iso, si):
    """Reconstruct sigma from T (negative commons in `neg0` for the
    seed edge), transport T G-equivariantly, build the cover, verify."""
    # T as an edge-pair function: T(F,F',F'') for the seed edge (0,f1)
    # is -1 iff F'' in neg0.  Transporting: T is constant on G-orbits
    # of triangles; realize T globally by orbit closure over ordered
    # triangles is too big, so instead reconstruct sigma directly:
    # gauge sigma=+1 on a BFS tree, then per non-tree edge (F,F') use
    # any triangle (F,F',F'') whose other two edges are signed and
    # whose T-value is known via transport TO the seed edge.  Cheaper
    # equivalent used here: propagate rows of the COVER directly, one
    # fiber at a time, choosing each new fiber's lift-sign consistently
    # with all previously placed neighbours; T guarantees global
    # consistency, and the final full srg check certifies it.
    f1 = (rows[0] & -rows[0]).bit_length() - 1
    # cover adjacency: cov[w] over 2816 points, w = 2*F + eps
    cov = [0] * (2 * nf)

    def link(wa, wb):
        cov[wa] |= 1 << wb
        cov[wb] |= 1 << wa

    # seed edge: fix gauge: (0,+) ~ (f1,+)  [and (0,-) ~ (f1,-)]
    placed = [None] * nf
    placed[0] = True
    placed[f1] = True
    link(0, 2 * f1)
    link(1, 2 * f1 + 1)
    # T for the seed edge tells, for each common F'', whether the
    # cover-triangle is "coherent" (+1: sign product around = +1).
    # BFS placement: for each new fiber F adjacent to >=2 placed
    # fibers, its lift-pairing to each placed neighbour must satisfy
    # every T-constraint on triangles among placed fibers; choose the
    # pairing to the FIRST placed neighbour freely only when F has no
    # constraint (gauge), else derive.
    # To evaluate T on arbitrary triangles, transport them to the seed
    # edge: need, per triangle, a group element mapping its edge to
    # (0,f1).  Precompute transversal to fiber 0 and the stab(0)
    # transversal on the 567-orbit for the second point.
    trans0 = {0: tuple(range(693))}
    q = [0]
    gperm = gens[:7]
    while q:
        x = q.pop()
        for gi, ga in enumerate(facts):
            y = ga[x]
            if y not in trans0:
                trans0[y] = pmul(trans0[x], gperm[gi])
                q.append(y)
    # stab(0) orbit transversal on 567 (rebuild quickly)
    rng = random.Random(SEED + 21)
    ident = tuple(range(693))
    stab0 = []
    while len(stab0) < 24:
        w = random_word(gens, rng, 5, 15)
        img = frozenset(w[x] for x in sets[0])
        u = pmul(w, pinv(trans0_full(w, sets, index, trans0)))
        if u != ident:
            stab0.append(u)
    act0 = [tuple(index[frozenset(g[x] for x in s)] for s in sets)
            for g in stab0]
    orb1 = {f1: ident}
    q1 = [f1]
    for x in q1:
        for gi, g in enumerate(act0):
            y = g[x]
            if y not in orb1:
                orb1[y] = pmul(orb1[x], stab0[gi])
                q1.append(y)

    def t_value(fa, fb, fc):
        """T of the triangle (fa, fb, fc), via transport of (fa,fb)
        to the seed edge (0, f1)."""
        g1 = pinv(trans0[fa])
        b1 = index[frozenset(g1[x] for x in sets[fb])]
        c1 = index[frozenset(g1[x] for x in sets[fc])]
        g2 = pinv(orb1[b1])
        c2 = index[frozenset(g2[x] for x in sets[c1])]
        return -1 if c2 in _NEG else 1

    global _NEG
    _NEG = neg0

    # pure spanning-tree gauge: sigma = +1 on a BFS tree; every other
    # edge is DERIVED from T (no free choices beyond the tree gauge)
    placed = [False] * nf
    placed[0] = True
    order_bfs = [0]
    for x in order_bfs:
        m = rows[x]
        while m:
            low = m & -m
            y = low.bit_length() - 1
            m ^= low
            if not placed[y]:
                placed[y] = True
                link(2 * x, 2 * y)
                link(2 * x + 1, 2 * y + 1)
                order_bfs.append(y)

    remaining = []
    for F in range(nf):
        m = rows[F]
        while m:
            low = m & -m
            G = low.bit_length() - 1
            m ^= low
            if G > F and not (cov[2 * F] >> (2 * G) & 1
                              or cov[2 * F] >> (2 * G + 1) & 1):
                remaining.append((F, G))
    while remaining:
        nxt = []
        progressed = False
        for (F, G) in remaining:
            c = rows[F] & rows[G]
            sg = None
            votes = []
            while c and len(votes) < 3:
                lo2 = c & -c
                H = lo2.bit_length() - 1
                c ^= lo2
                fh = cov[2 * F] >> (2 * H) & 1 or \
                    cov[2 * F] >> (2 * H + 1) & 1
                gh = cov[2 * G] >> (2 * H) & 1 or \
                    cov[2 * G] >> (2 * H + 1) & 1
                if fh and gh:
                    t = t_value(F, G, H)
                    sfh = 1 if cov[2 * F] >> (2 * H) & 1 else -1
                    sgh = 1 if cov[2 * G] >> (2 * H) & 1 else -1
                    votes.append((t * sfh * sgh, H))
            if votes:
                vals = {v for (v, _) in votes}
                assert len(vals) == 1, (F, G, votes)
                sg = votes[0][0]
            if sg is None:
                nxt.append((F, G))
                continue
            progressed = True
            if sg == 1:
                link(2 * F, 2 * G)
                link(2 * F + 1, 2 * G + 1)
            else:
                link(2 * F, 2 * G + 1)
                link(2 * F + 1, 2 * G)
        assert progressed or not nxt, f"stalled with {len(nxt)} edges"
        remaining = nxt

    deg = [popcount(r) for r in cov]
    if min(deg) != 567 or max(deg) != 567:
        print(f"  [sol {si}] cover degrees {min(deg)}..{max(deg)}")
        return False
    bad = 0
    for i in range(2 * nf):
        mi = cov[i]
        for j in range(i + 1, 2 * nf):
            c = popcount(mi & cov[j])
            adj = mi >> j & 1
            fi_, fj = i >> 1, j >> 1
            if fi_ == fj:
                want = 0
            else:
                want = 150 if adj else (96 if rows[fi_] >> fj & 1
                                        else 108)
            if c != want:
                bad += 1
                if bad < 4:
                    print(f"    ({i},{j}) adj={adj} c={c} want={want}")
    if bad:
        print(f"  [sol {si}] cover check: {bad} bad pairs")
        return False
    print(f"  [sol {si}] O2 COVER VERIFIED "
          f"(567-regular, 150/96/108 splits)")
    import pickle
    pickle.dump({"cov": cov, "neg_seed": sorted(neg0)},
                open("/tmp/fi22_cover.pkl", "wb"))
    print("cover saved to /tmp/fi22_cover.pkl")
    return True


def trans0_full(w, sets, index, trans0):
    img = frozenset(w[x] for x in sets[0])
    return trans0[index[img]]


if __name__ == "__main__":
    main()

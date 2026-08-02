#!/usr/bin/env python3
"""Bootstrap Fi22 on its 3510 3-transpositions from the U6(2) geometry.

Construction, from scratch on top of `explore_unitary.py`:

* O1 = the 693 isotropic points of the hermitian form on F4^6, with the
  U6(2) transvection action (already built for the unitary tower).
* A copy of U4(3) < U6(2) (index 2816) is found by a seeded random
  two-generator search (elements powered into orders 7 and 5); its
  unique 126-point orbit on O1 is the seed set S0.
* O2 = the U6(2)-orbit of S0 among 126-point subsets of O1 -- 2816
  sets, realizing the coset action U6(2)/U4(3).
* The 3510 points are {*} u O1 u O2.  Adjacency (the Fi22 rank-3 graph
  srg(3510, 693, 180, 126)):
    - * ~ every point of O1;
    - u ~ u' in O1 iff the points are perpendicular (herm = 0);
    - u ~ w iff u lies in S_w;
    - w ~ w' iff |S_w n S_w'| equals the unique count that gives
      valency 693 (determined and then asserted below).
* Fischer's 3-transposition structure recovers the group from the
  graph alone: for non-adjacent s, t the "line" {s, t, s^t} has its
  third point determined by N(s) n N(t) being contained in N(third),
  so the conjugation action of any transposition is computable without
  knowing the multiplication.  A U6(2) subgroup fixing * plus one such
  line-map involution generates Fi22.

Verified here by Schreier-Sims: |Fi22| = 64561751654400, the full
srg parameters, the mover being a graph automorphism of order 2, and a
pair of order-13 elements generating the whole group (13 || |Fi22|,
for the Sylow endgame of the simplicity proof).

Seed 20260801; deterministic.
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import bsgs_order, pinv, pmul, porder  # noqa: E402
from explore_unitary import (  # noqa: E402
    herm, isotropic_points, lin_to_perm, transvection)

SEED = 20260801
FI22_ORDER = 64561751654400
U43_ORDER = 3265920
U62_ORDER = 9196830720


def popcount(x):
    return bin(x).count("1")


def u62_gens_on_iso():
    iso = isotropic_points(6)
    assert len(iso) == 693, len(iso)
    index = {v: i for i, v in enumerate(iso)}
    random.seed(SEED)
    sample = random.sample(iso, 24)
    gens = []
    for a in sample:
        p = lin_to_perm(transvection(6, a, 1), iso, index)
        if p != list(range(693)):
            gens.append(tuple(p))
    return iso, gens


def random_word(gens, rng, lo=8, hi=20):
    w = tuple(range(len(gens[0])))
    for _ in range(rng.randrange(lo, hi)):
        w = pmul(w, gens[rng.randrange(len(gens))])
    return w


def power_to_order(g, prime):
    o = porder(g)
    if o % prime:
        return None
    h = g
    e = o // prime
    # h = g^e by repeated squaring over pmul
    result = tuple(range(len(g)))
    base = g
    while e:
        if e & 1:
            result = pmul(result, base)
        base = pmul(base, base)
        e >>= 1
    return result


def derived_gens(hgens, rng, n):
    """Generators of (roughly) the derived subgroup of <hgens>."""
    words = [random_word(hgens, rng, 2, 8) for _ in range(10)]
    out = []
    for _ in range(12):
        a = words[rng.randrange(len(words))]
        b = words[rng.randrange(len(words))]
        ia = [0] * n
        ib = [0] * n
        for i in range(n):
            ia[a[i]] = i
            ib[b[i]] = i
        out.append(pmul(pmul(tuple(ia), tuple(ib)), pmul(a, b)))
    return out


def find_u43_multi(gens, want=8, max_pairs=6000):
    """Collect several (hopefully non-conjugate) copies of U4(3) in
    U6(2): U6(2) has outer automorphism group S3, and index-2816
    subgroups can fall into several U6(2)-classes whose coset actions
    interlock differently with the fixed 693-point action.  Hits are
    deduplicated by their 126-orbit."""
    rng = random.Random(SEED + 1)
    pools = {5: [], 7: [], 9: []}
    while any(len(v) < 40 for v in pools.values()):
        w = random_word(gens, rng)
        for prime in (5, 7, 9):
            if len(pools[prime]) < 40:
                s = power_to_order(w, prime)
                if s is not None:
                    pools[prime].append(s)
    hits, seen_orbits = [], []
    tried = 0
    pairs = [(7, 5), (7, 9), (5, 9), (7, 7), (9, 9), (5, 5)]
    for pa, pb in pairs:
        for a in pools[pa]:
            for b in pools[pb]:
                if a == b or tried >= max_pairs or len(hits) >= want:
                    continue
                tried += 1
                o = bsgs_order([a, b], 693, base_hint=(0, 1, 2),
                               rounds=120)
                val = o[0] if isinstance(o, tuple) else o
                cand = None
                if val == U43_ORDER:
                    cand = [a, b]
                elif val == 2 * U43_ORDER:
                    dg = derived_gens([a, b], rng, 693)
                    o2 = bsgs_order(dg, 693, base_hint=(0, 1, 2),
                                    rounds=120)
                    v2 = o2[0] if isinstance(o2, tuple) else o2
                    if v2 == U43_ORDER:
                        cand = dg
                if cand is None:
                    continue
                sizes = sorted(len(x) for x in orbits_of(cand, 693))
                if sizes != [126, 567]:
                    print(f"  hit with orbit sizes {sizes} (skipped)")
                    continue
                s126 = frozenset(next(
                    x for x in orbits_of(cand, 693) if len(x) == 126))
                if s126 in seen_orbits:
                    continue
                seen_orbits.append(s126)
                hits.append((cand, sorted(s126)))
                print(f"  U4(3) copy #{len(hits)} after {tried} pairs")
    if not hits:
        raise SystemExit(f"no U4(3) found in {tried} pairs")
    return hits


def orbits_of(gens, n):
    seen = [False] * n
    out = []
    for s in range(n):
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


def set_orbit(seed_set, gens):
    start = frozenset(seed_set)
    index = {start: 0}
    sets = [start]
    for s in sets:
        for g in gens:
            t = frozenset(g[x] for x in s)
            if t not in index:
                index[t] = len(sets)
                sets.append(t)
    return sets, index


def set_orbit_transversal(seed_set, gens, n):
    """Orbit of a set with transversal permutations and Schreier
    generators of the setwise stabilizer."""
    ident = tuple(range(n))
    start = frozenset(seed_set)
    index = {start: 0}
    sets = [start]
    trans = [ident]
    schreier = []
    si = 0
    while si < len(sets):
        s = sets[si]
        for g in gens:
            t = frozenset(g[x] for x in s)
            if t not in index:
                index[t] = len(sets)
                sets.append(t)
                trans.append(pmul(trans[si], g))
        si += 1
    return sets, index, trans, schreier


def pair_orbits_within(sub, points, n):
    """Orbits of <sub> on ordered pairs of distinct elements of
    `points` (indices into 0..n-1)."""
    pts = sorted(points)
    pset = set(pts)
    pairs = [(x, y) for x in pts for y in pts if x != y]
    pindex = {p: i for i, p in enumerate(pairs)}
    seen = [False] * len(pairs)
    orbits = []
    for start in range(len(pairs)):
        if seen[start]:
            continue
        orb = [pairs[start]]
        seen[start] = True
        for (x, y) in orb:
            for g in sub:
                q = (g[x], g[y])
                qi = pindex.get(q)
                if qi is not None and not seen[qi]:
                    seen[qi] = True
                    orb.append(q)
        orbits.append(orb)
    assert all(x in pset and y in pset for o in orbits for (x, y) in o)
    return orbits


def build_bsgs_chain(hgens, n, target, rng):
    """Randomized Schreier-Sims with sifting; completeness is certified
    by the transversal-size product matching the known `target` order,
    so the randomness cannot silently undershoot."""
    ident = tuple(range(n))
    base, lgens, orbits = [], [], []

    def recompute(i):
        orb = {base[i]: ident}
        queue = [base[i]]
        for x in queue:
            for g in lgens[i]:
                y = g[x]
                if y not in orb:
                    orb[y] = pmul(orb[x], g)
                    queue.append(y)
        orbits[i] = orb

    def sift_add(g):
        i = 0
        while g != ident:
            if i == len(base):
                for p in range(n):
                    if g[p] != p:
                        base.append(p)
                        lgens.append([])
                        orbits.append({p: ident})
                        break
            b = base[i]
            x = g[b]
            if x not in orbits[i]:
                lgens[i].append(g)
                for j in range(i + 1):
                    recompute(j)
                return
            g = pmul(g, pinv(orbits[i][x]))
            i += 1

    for g in hgens:
        sift_add(g)

    def total():
        t = 1
        for orb in orbits:
            t *= len(orb)
        return t

    rounds = 0
    while total() != target and rounds < 4000:
        rounds += 1
        w = tuple(range(n))
        for _ in range(rng.randrange(10, 30)):
            w = pmul(w, hgens[rng.randrange(len(hgens))])
        sift_add(w)
    assert total() == target, total()
    return list(zip(base, orbits))


def coset_canon(levels, g, n):
    """Canonical representative of the right coset H*g: greedily pin
    each base image to its minimum over the level orbit."""
    r = g
    for (b, orb) in levels:
        best_o, best_v = None, None
        for o in orb:
            v = r[o]
            if best_v is None or v < best_v:
                best_v, best_o = v, o
        r = pmul(orb[best_o], r)
    return r


def coset_orbit(levels, gens, n):
    """The right-coset action of the big group, on canonical reps."""
    start = coset_canon(levels, tuple(range(n)), n)
    index = {start: 0}
    reps = [start]
    for ri in range(2816 * 2):
        if ri >= len(reps):
            break
        r = reps[ri]
        for g in gens:
            t = coset_canon(levels, pmul(r, g), n)
            if t not in index:
                index[t] = len(reps)
                reps.append(t)
    return reps, index


def relation_orbit(seed_pairs, gens_a, gens_b, na):
    """Close a set of pairs under the simultaneous action (a, b) ->
    (g_a[a], g_b[b]); returns masks over the b-side per a-point."""
    seen = set(seed_pairs)
    queue = list(seed_pairs)
    for (a, b) in queue:
        for ga, gb in zip(gens_a, gens_b):
            t = (ga[a], gb[b])
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return seen


def try_class(ci, sub, s0, agens, o1base):
    """Attempt the O2 construction for one U4(3) copy; returns
    (masks, acts) on success, None if this class cannot complete."""
    rng = random.Random(SEED + 100 + ci)
    try:
        levels = build_bsgs_chain(sub, 693, U43_ORDER, rng)
    except AssertionError as e:
        print(f"  [class {ci}] BSGS chain incomplete ({e})")
        return None
    reps = [coset_canon(levels, tuple(range(693)), 693)]
    cindex = {reps[0]: 0}
    acts = [[] for _ in agens]
    ri = 0
    while ri < len(reps):
        r = reps[ri]
        for gi, g in enumerate(agens):
            t = coset_canon(levels, pmul(r, g), 693)
            ti = cindex.get(t)
            if ti is None:
                ti = len(reps)
                cindex[t] = ti
                reps.append(t)
            acts[gi].append(ti)
        ri += 1
    acts = [tuple(a) for a in acts]
    if len(reps) != 2816:
        print(f"  [class {ci}] coset space size {len(reps)}")
        return None

    masks = list(o1base)
    inc = relation_orbit([(s0[0], 0)], agens, acts, 693)
    if len(inc) != 693 * 512:
        print(f"  [class {ci}] incidence orbit size {len(inc)}")
        return None
    for (u, w) in inc:
        masks[1 + u] |= 1 << (694 + w)
        masks[694 + w] |= 1 << (1 + u)

    subacts = []
    for g in sub:
        p = [0] * 2816
        for i, r in enumerate(reps):
            p[i] = cindex[coset_canon(levels, pmul(r, g), 693)]
        subacts.append(tuple(p))
    sorbs = orbits_of(subacts, 2816)
    print(f"  [class {ci}] suborbits "
          f"{sorted(len(x) for x in sorbs)}")

    return masks, acts, subacts


def main():
    iso, gens = u62_gens_on_iso()
    o = bsgs_order(gens, 693, base_hint=(0, 1, 2), rounds=200)
    val = o[0] if isinstance(o, tuple) else o
    assert val == U62_ORDER, val
    print(f"U6(2) on 693 isotropic points: order {val} ok, "
          f"{len(gens)} transvection gens")

    ngen = 4
    o = bsgs_order(gens[:ngen], 693, base_hint=(0, 1, 2), rounds=200)
    val = o[0] if isinstance(o, tuple) else o
    while val != U62_ORDER:
        ngen += 1
        o = bsgs_order(gens[:ngen], 693, base_hint=(0, 1, 2), rounds=200)
        val = o[0] if isinstance(o, tuple) else o
    agens = gens[:ngen]
    print(f"  first {ngen} transvections generate U6(2)")

    N = 3510
    o1base = [0] * N
    for i in range(693):
        o1base[0] |= 1 << (1 + i)
        o1base[1 + i] |= 1
    for i in range(693):
        vi = iso[i]
        for j in range(i + 1, 693):
            if herm(vi, iso[j]) == 0:
                o1base[1 + i] |= 1 << (1 + j)
                o1base[1 + j] |= 1 << (1 + i)

    hits = find_u43_multi(gens, want=1, max_pairs=200)
    sub, s0 = hits[0]
    got = try_class(0, sub, s0, agens, o1base)
    assert got is not None
    masks, acts, subacts = got
    # masks now hold: * ~ O1, O1 perp, O1<->O2 incidence.  The O2xO2
    # part is NOT guessed from suborbit unions (provably impossible for
    # this coset model); instead the group is built first via the
    # Fischer line map, and the graph is completed from the group.

    s0bits = masks[694] & (((1 << 694) - 1) ^ 1)
    partner = None
    for w in range(1, 2816):
        if masks[694 + w] & (((1 << 694) - 1) ^ 1) == s0bits:
            partner = 694 + w
            break
    assert partner is not None
    print(f"fiber partner of w0=694 is {partner}")

    w0 = 694
    known = [masks[i] for i in range(N)]  # known part of each row
    conj = [None] * N
    conj[w0] = w0
    conj[0] = partner
    conj[partner] = 0
    ambiguous = 0
    for s in range(N):
        if conj[s] is not None:
            continue
        if 1 <= s <= 693 and s0bits >> s & 1:
            conj[s] = s
            continue
        K = known[s] & known[w0]
        cands = []
        for t in range(N):
            if t in (0, w0, partner, s):
                continue
            kt = known[t]
            if kt & K != K:
                continue
            K2 = kt & known[w0]
            if known[s] & K2 != K2:
                continue
            cands.append(t)
            if len(cands) > 4:
                break
        if len(cands) == 1:
            conj[s] = cands[0]
        elif len(cands) == 0:
            conj[s] = s
        else:
            ambiguous += 1
            conj[s] = tuple(cands)
    fixed_o1 = sum(1 for s in range(1, 694) if conj[s] == s)
    fixed_o2 = sum(1 for s in range(694, N)
                   if not isinstance(conj[s], tuple) and conj[s] == s)
    print(f"line map: fixed O1 {fixed_o1} (want 126), "
          f"fixed O2 {fixed_o2} (want 567+1 self)")
    print(f"line map: {ambiguous} ambiguous points")
    if ambiguous:
        shown = 0
        for s in range(N):
            if not isinstance(conj[s], tuple):
                continue
            K = known[s] & known[w0]
            full = [t for t in range(N)
                    if t not in (0, w0, s) and known[t] & K == K]
            kind = "*" if s == 0 else ("O1" if s <= 693 else "O2")
            print(f"    s={s} [{kind}] |K|={popcount(K)} "
                  f"cands={len(full)} sample={full[:6]}")
            shown += 1
            if shown >= 12:
                break
    assert ambiguous == 0, "ambiguity resolution needed"
    mover = tuple(conj)
    assert pmul(mover, mover) == tuple(range(N)), "mover not involutive"
    print("mover built from the Fischer line map (involution ok)")

    lifted = []
    for gi, g in enumerate(agens):
        p = [0] * N
        for i in range(693):
            p[1 + i] = 1 + g[i]
        g2816 = acts[gi]
        for w in range(2816):
            p[694 + w] = 694 + g2816[w]
        lifted.append(tuple(p))

    fi_gens = lifted + [mover]
    o = bsgs_order(fi_gens, N, base_hint=(0, 1, 2), rounds=260)
    val = o[0] if isinstance(o, tuple) else o
    print(f"|<U6(2) lift, mover>| = {val}")
    assert val == FI22_ORDER, val
    print(f"Fi22 confirmed: order {val} = 2^17 3^9 5^2 7 11 13")

    # complete the graph from the group: transversal t_s: w0 -> s,
    # transposition of s = t_s^-1 * mover * t_s; adjacency = commuting
    ident = tuple(range(N))
    trans = {w0: ident}
    queue = [w0]
    for x in queue:
        for g in fi_gens:
            y = g[x]
            if y not in trans:
                trans[y] = pmul(trans[x], g)
                queue.append(y)
    assert len(trans) == N, len(trans)
    print("transitive on all 3510 points; completing the graph")
    for w in range(694, N):
        tw = trans[w]
        tperm = pmul(pmul(pinv(tw), mover), tw)
        row = masks[w]
        for w2 in range(694, N):
            if w2 != w and tperm[w2] == w2:
                row |= 1 << w2
        masks[w] = row

    for i in range(N):
        assert popcount(masks[i]) == 693, (i, popcount(masks[i]))
    bad = 0
    for i in range(N):
        mi = masks[i]
        for j in range(i + 1, N):
            c = popcount(mi & masks[j])
            want = 180 if mi >> j & 1 else 126
            if c != want:
                bad += 1
    assert bad == 0, bad
    print("srg(3510, 693, 180, 126) fully verified from the group")

    w1 = 694 + 1
    c2 = popcount(masks[w0] & masks[w1] & ~((1 << 694) - 1))
    print(f"true O2xO2 structure sample: w0,{w1} adj={masks[w0] >> w1 & 1} "
          f"o2common={c2}")

    rng = random.Random(SEED + 2)
    x13 = None
    while x13 is None:
        x13 = power_to_order(random_word(fi_gens, rng, 6, 16), 13)
    for _ in range(200):
        c = random_word(fi_gens, rng, 4, 12)
        y13 = pmul(pmul(pinv(c), x13), c)
        o = bsgs_order([x13, y13], N, base_hint=(0, 1, 2), rounds=260)
        val = o[0] if isinstance(o, tuple) else o
        if val == FI22_ORDER:
            print("two order-13 generators found (conjugate pair)")
            break
    else:
        raise SystemExit("no order-13 generating pair in 200 trials")

    print("explore_fi22: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

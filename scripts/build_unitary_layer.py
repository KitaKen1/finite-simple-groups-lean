#!/usr/bin/env python3
"""Layer-parametric certificate generator for the unitary tower.

Usage: python3 build_unitary_layer.py <n> [--data-only]

For n = 5 (and later 6) this reproduces the U42 module family on the
isotropic points of H(n-1, 4) — the self-contained Iwasawa layer of
`build_u42.py` — at sizes where the group can no longer be enumerated
(|U5(2)| = 13685760, |U6(2)| = 9196830720 on a 24 GB machine).  All
word data comes from a deterministic word-tracking Schreier-Sims
(adapted from `co3_words.word_bsgs` to the involutive alphabet);
completeness is certified by the order product, and every claim is
re-verified in Lean by kernel-checked `decide` proofs.

Differences from the U42 layer, by necessity of scale:

  * transporter/stabilizer words come from Schreier transversals (a
    level-`j` transversal word fixes the first `j` base points because
    level-`j` generators are sifted residues);
  * the tail of the cardinality chain is the product of the deep
    transversals, not an enumerated stabilizer;
  * the perfectness witness is a single commutator identity
    `⁅u, v⁆ = transvectionAt c₀` for SOME centre (found by a random
    pool search; involutive generators admit no flip trick, and a
    fixed-target search has density 1/|G|).  In Lean the commutator
    subgroup is normal and conjugation transports the family, so one
    centre suffices for all generators;
  * bulk graph certificates are sharded (HoldsOn ranges, U43-style)
    and conjugation certificates are sharded by centre ranges.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_unitary import (  # noqa: E402
    CONJ, isotropic_points, herm, normalize, transvection, lin_to_perm)

REPO = Path(__file__).resolve().parent.parent

LAYERS = {
    5: dict(tag="U52", order=13685760, autorder=2 * 13685760,
            npoints=165, frob_fixed=15),
    6: dict(tag="U62", order=9196830720, autorder=2 * 9196830720,
            npoints=693, frob_fixed=31),
}


# ---------------------------------------------------------------------------
# permutation and word helpers (left-to-right: word[0] acts first,
# matching the Lean `Word.eval` convention)
# ---------------------------------------------------------------------------


def pmul(a, b):
    """Apply a then b."""
    return tuple(b[x] for x in a)


def pinv(a):
    q = [0] * len(a)
    for i, v in enumerate(a):
        q[v] = i
    return tuple(q)


def cycles_of(p):
    n = len(p)
    seen = [False] * n
    out = []
    for i in range(n):
        if not seen[i]:
            cyc = []
            j = i
            while not seen[j]:
                seen[j] = True
                cyc.append(j)
                j = p[j]
            if len(cyc) > 1:
                out.append(cyc)
    return out


def sign_of(p):
    s = 1
    for cyc in cycles_of(p):
        if len(cyc) % 2 == 0:
            s = -s
    return s


def simplify(w):
    """Free reduction for involutive letters (xx cancels)."""
    changed = True
    w = list(w)
    while changed:
        changed = False
        out = []
        for x in w:
            if out and out[-1] == x:
                out.pop()
                changed = True
            else:
                out.append(x)
        w = out
    return w


def inv_word(w):
    return list(reversed(w))


def eval_word(w, letters):
    p = None
    for li in w:
        p = letters[li] if p is None else pmul(p, letters[li])
    return p if p is not None else None


def bfs_state_words(letters, key_points, n):
    """BFS over the images of `key_points`, tracking first-visit words.
    Returns {state: word}; internally packs states into ints and words
    into bytes to stay compact at 693 points (tens of millions of
    states)."""
    kp = len(key_points)

    def pack(st):
        v = 0
        for x in st:
            v = v * n + x
        return v

    start = tuple(key_points)
    seen = {pack(start): b""}
    queue = [start]
    keys = sorted(letters)
    for st in queue:
        w = seen[pack(st)]
        for nm in keys:
            g = letters[nm]
            st2 = tuple(g[x] for x in st)
            k2 = pack(st2)
            if k2 not in seen:
                seen[k2] = w + bytes([nm])
                queue.append(st2)
    out = {}
    for k, w in seen.items():
        st = []
        v = k
        for _ in range(kp):
            st.append(v % n)
            v //= n
        out[tuple(reversed(st))] = list(w)
    return out


def meet_words(targets, letters, n, depth_fwd=8, depth_back=7):
    """Short words for specific permutations: a breadth-`depth_fwd`
    forward dictionary met by a per-target backward BFS that peels
    suffix letters (involutive alphabet: letter = letter⁻¹)."""
    ident = tuple(range(n))
    fwd = {ident: []}
    frontier = [ident]
    keys = sorted(letters)
    for _ in range(depth_fwd):
        nxt = []
        for p in frontier:
            w = fwd[p]
            for nm in keys:
                q = pmul(p, letters[nm])
                if q not in fwd:
                    fwd[q] = w + [nm]
                    nxt.append(q)
        frontier = nxt
    out = {}
    for t in targets:
        if t in fwd:
            out[t] = fwd[t]
            continue
        # backward: strip suffix letters (mid = letter⁻¹ ∘ t)
        back = {t: []}
        frontier_b = [t]
        found = None
        for _ in range(depth_back):
            if found:
                break
            nxt = []
            for p in frontier_b:
                wsuf = back[p]
                for nm in keys:
                    q = pmul(p, letters[nm])
                    if q in back:
                        continue
                    back[q] = [nm] + wsuf
                    if q in fwd:
                        found = simplify(fwd[q] + [nm] + wsuf)
                        break
                    nxt.append(q)
                if found:
                    break
            frontier_b = nxt
        assert found is not None, "meet-in-the-middle miss"
        out[t] = found
    return out


# ---------------------------------------------------------------------------
# word-tracking Schreier-Sims (deterministic; involutive alphabet)
# ---------------------------------------------------------------------------


def word_bsgs(letters, n, base_hint, target_order, rounds=4000,
              seed=20260729):
    import random
    rng = random.Random(seed)
    ident = tuple(range(n))
    base = []
    levels = []

    def orbit_words(pt, gens):
        orb = {pt: ([], ident)}
        queue = [pt]
        for x in queue:
            tw, tp = orb[x]
            for w, g in gens:
                y = tp and None  # placeholder to keep lints quiet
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
            mv = cands[0] if cands else next(
                x for x in range(n) if p[x] != x)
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
    for nm in sorted(letters):
        add_residue([nm], letters[nm])
        pool.append(([nm], letters[nm]))

    def order_now():
        o = 1
        for lv in levels:
            o *= len(lv["orb"])
        return o

    for _ in range(rounds):
        if order_now() == target_order:
            break
        (w1, p1) = pool[rng.randrange(len(pool))]
        (w2, p2) = pool[rng.randrange(len(pool))]
        w, p = simplify(w1 + w2), pmul(p1, p2)
        if len(w) > 600:
            continue
        pool.append((w, p))
        add_residue(w, p)
    assert order_now() == target_order, \
        ("schreier-sims incomplete", order_now(), target_order)
    return base, levels, sift, pool


# ---------------------------------------------------------------------------
# data phase
# ---------------------------------------------------------------------------


def build_data(n):
    cfg = LAYERS[n]
    N = cfg["npoints"]
    ORDER = cfg["order"]
    import os
    cache = f"/tmp/u{n}2_data.pkl"
    if os.path.exists(cache) and "--fresh" not in sys.argv:
        import pickle
        with open(cache, "rb") as fh:
            snap = pickle.load(fh)
        print(f"loaded data snapshot {cache}")
        nbr = [set(x) for x in snap["nbr"]]
        deg = snap["deg"]
        wit_nbr = []
        wit_far = []
        for u in range(N):
            rown, rowf = [], []
            for v in range(N):
                if v != u and v not in nbr[u]:
                    rown.append(min(nbr[u] & nbr[v]))
                else:
                    rown.append(0)
                if v in nbr[u]:
                    rowf.append(min(set(range(N)) - nbr[u] - nbr[v]
                                    - {u, v}))
                else:
                    rowf.append(0)
            wit_nbr.append(rown)
            wit_far.append(rowf)
        gens = [tuple(g) for g in snap["gens"]]
        taus = [tuple(t) for t in snap["taus"]]

        def swaps_of(pp):
            cycs = cycles_of(pp)
            assert all(len(c) == 2 for c in cycs)
            return [tuple(c) for c in cycs]

        return dict(
            n=n, cfg=cfg, N=N, deg=deg, iso=None, nbr=nbr, taus=taus,
            wit_nbr=wit_nbr, wit_far=wit_far, gens=gens,
            gen_centres=snap["gen_centres"], b1=snap["b1"],
            b5=snap["b5"], b2=snap["b2"], orb12=snap["orb12"],
            orb32=snap["orb32"], orb3=snap["orb3"], o3=snap["o3"],
            orbit_word=snap["orbit_word"],
            level2_word=snap["level2_word"],
            nonedge_word=snap["nonedge_word"],
            level3_word=snap["level3_word"],
            tail_words=snap["tail_words"],
            tail_perms=snap["tail_perms"],
            tail_probe=snap["tail_probe"], tail=snap["tail"],
            comm=snap["comm"], fperm=tuple(snap["fperm"]),
            pins=snap["pins"], pin_rules=snap["pin_rules"], steps=[],
            gen_swaps=[swaps_of(g) for g in gens],
            f_swaps=swaps_of(tuple(snap["fperm"])))
    iso = isotropic_points(n)
    assert len(iso) == N, (len(iso), N)
    index = {v: i for i, v in enumerate(iso)}

    # adjacency (collinearity)
    nbr = []
    for i, u in enumerate(iso):
        s = set()
        for j, v in enumerate(iso):
            if i != j and herm(u, v) == 0:
                s.add(j)
        nbr.append(s)
    deg = len(nbr[0])
    assert all(len(s) == deg for s in nbr), "regular"
    lam = mu = None
    for i in range(N):
        for j in range(i + 1, N):
            c = len(nbr[i] & nbr[j])
            if j in nbr[i]:
                assert lam in (None, c), (lam, c)
                lam = c
            else:
                assert mu in (None, c), (mu, c)
                mu = c
    print(f"graph: srg({N},{deg},{lam},{mu}) verified")
    # diameter-two both ways (needed by the orbital argument), with
    # explicit witness tables for linear-time certificates
    assert mu > 0
    assert N - 2 - (2 * (deg - 1) - lam) > 0, "complement diameter two"
    wit_nbr = []
    wit_far = []
    for u in range(N):
        rown = []
        rowf = []
        for v in range(N):
            if v != u and v not in nbr[u]:
                rown.append(min(nbr[u] & nbr[v]))
            else:
                rown.append(0)
            if v in nbr[u]:
                rowf.append(min(set(range(N)) - nbr[u] - nbr[v]
                                - {u, v}))
            else:
                rowf.append(0)
        wit_nbr.append(rown)
        wit_far.append(rowf)

    # transvections
    taus = []
    for c in range(N):
        f = transvection(n, iso[c], 1)
        p = tuple(lin_to_perm(f, iso, index))
        assert p[c] == c and pmul(p, p) == tuple(range(N))
        assert {x for x in range(N) if p[x] == x} == {c} | nbr[c]
        assert sign_of(p) == 1
        taus.append(p)
    tau_set = {p: c for c, p in enumerate(taus)}
    print(f"{N} transvections built: involutions, "
          f"support {N - 1 - deg}, even")

    # generating set containing tau_0: greedy deterministic search by
    # Monte-Carlo order (bsgs without words is enough for the probe)
    from explore_co3 import bsgs_order

    def order_of(perms):
        o = bsgs_order([list(p) for p in perms], N,
                       base_hint=(0, 1, 2, 3), rounds=600)
        return o[0] if isinstance(o, tuple) else o

    gen_centres = None
    need = n  # n-dimensional centres need n transvections
    for a in (range(1, min(8, N)) if need <= 5 else []):
        if gen_centres:
            break
        for b in range(a + 1, min(a + 30, N)):
            if gen_centres:
                break
            for c in range(b + 1, min(b + 30, N)):
                for d in range(c + 1, min(c + 30, N)):
                    picks = [0, a, b, c, d]
                    if order_of([taus[x] for x in picks]) == ORDER:
                        gen_centres = picks
                        break
                if gen_centres:
                    break
    if gen_centres is None:
        # deterministic random search with `need` transvections
        import random as _rg
        rg = _rg.Random(20260731)
        for _ in range(4000):
            picks = [0] + sorted(rg.sample(range(1, N), need - 1))
            if order_of([taus[x] for x in picks]) == ORDER:
                gen_centres = picks
                break
    assert gen_centres, "no generating set found"
    gens = [taus[c] for c in gen_centres]
    print(f"generators: transvections at centres {gen_centres}")

    letters = {i: gens[i] for i in range(len(gens))}

    # base for the cardinality chain: 0, its least neighbour, then
    # greedily the point with the largest next-stabilizer orbit
    orb12 = sorted(nbr[0])
    orb32 = sorted(set(range(1, N)) - nbr[0])
    b1 = orb12[0]
    b5 = orb32[0]

    # first pass: complete chain over (0, b1) to expose stab01 words
    base, levels, sift, pool = word_bsgs(letters, N, (0, b1), ORDER)
    print(f"pass-1 base {base}, orbit sizes "
          f"{[len(lv['orb']) for lv in levels]}")
    assert len(levels[0]["orb"]) == N
    assert set(levels[1]["orb"]) == set(orb12)

    def orbit_words_of(pt, gens_list):
        ident = tuple(range(N))
        orb = {pt: ([], ident)}
        queue = [pt]
        for x in queue:
            tw, tp = orb[x]
            for w, g in gens_list:
                y = g[x]
                if y not in orb:
                    orb[y] = (simplify(tw + w), pmul(tp, g))
                    queue.append(y)
        return orb

    # stab01 orbits on the rest, to choose b2 (largest orbit)
    stab01_gens = levels[2]["gens"] if len(levels) > 2 else []
    assert stab01_gens, "no stab01 generators exposed"
    rem = set(range(N)) - {0, b1}
    orbs3 = []
    seen = set()
    for x in sorted(rem):
        if x in seen:
            continue
        ow = orbit_words_of(x, stab01_gens)
        orbs3.append(sorted(ow))
        seen |= set(ow)
    print(f"stab01 orbit sizes: {sorted(len(o) for o in orbs3)}")
    orb3 = max(orbs3, key=len)
    b2 = min(orb3)
    o3 = len(orb3)

    # second pass: chain over (0, b1, b2); deeper base points are
    # discovered automatically
    base, levels, sift, pool = word_bsgs(letters, N, (0, b1, b2), ORDER)
    print(f"pass-2 base {base}, orbit sizes "
          f"{[len(lv['orb']) for lv in levels]}")
    assert len(levels[2]["orb"]) == o3, "b2 orbit mismatch"
    tail_count = 1
    for lv in levels[3:]:
        tail_count *= len(lv["orb"])
    assert N * deg * o3 * tail_count == ORDER
    print(f"chain: {N} * {deg} * {o3} * {tail_count} = {ORDER}")

    # tail element PERMUTATIONS via the deep transversals (the sift
    # decomposition g = t_deepest ∘ ... ∘ t_3, deeper factors first);
    # certificate words are re-derived short below.
    ident = tuple(range(N))
    def compose_tail():
        outs = [ident]
        for j in range(len(levels) - 1, 2, -1):
            nxt = []
            for p in outs:
                for x in sorted(levels[j]["orb"]):
                    _, tp = levels[j]["orb"][x]
                    nxt.append(pmul(p, tp))
            outs = nxt
        return outs
    tail_perms = compose_tail()
    assert len(tail_perms) == tail_count
    assert len(set(tail_perms)) == tail_count
    for p in tail_perms:
        assert p[0] == 0 and p[b1] == b1 and p[b2] == b2

    # short certificate words: state-space BFS per table
    st0 = bfs_state_words(letters, [0], N)
    orbit_word = {st[0]: w for st, w in st0.items()}
    assert len(orbit_word) == N

    st01 = bfs_state_words(letters, [0, b1], N)
    level2_word = {st[1]: w for st, w in st01.items() if st[0] == 0}
    assert set(level2_word) >= set(orb12)
    level2_word = {x: level2_word[x] for x in orb12}

    st05 = bfs_state_words(letters, [0, b5], N)
    nonedge_word = {st[1]: w for st, w in st05.items() if st[0] == 0}
    assert set(nonedge_word) >= set(orb32)
    nonedge_word = {x: nonedge_word[x] for x in orb32}

    st012 = bfs_state_words(letters, [0, b1, b2], N)
    level3_word = {st[2]: w for st, w in st012.items()
                   if st[0] == 0 and st[1] == b1}
    assert set(level3_word) >= set(orb3)
    level3_word = {x: level3_word[x] for x in orb3}
    print(f"state BFS: {len(st0)}/{len(st01)}/{len(st05)}/{len(st012)}"
          f" states")

    # tail words by state correction: a random short word u composed
    # with the inverse of the state-BFS word matching its
    # (0,b1,b2)-image fixes the base triple; a few such elements
    # generate the whole tail group, and closure products (with word
    # tracking) express all of it.
    import random as _rr
    rngt = _rr.Random(20260731 + n)
    keys_t = sorted(letters)
    st012_by_state = st012
    collected = {}
    def closure_size(perms):
        seen = {ident}
        frontier = [ident]
        for q in frontier:
            for g in perms:
                r = pmul(q, g)
                if r not in seen:
                    seen.add(r)
                    frontier.append(r)
        return seen
    while True:
        wlen = rngt.randrange(14, 26)
        u_w = simplify([keys_t[rngt.randrange(len(keys_t))]
                        for _ in range(wlen)])
        u_p = eval_word(u_w, letters)
        if not u_p:
            continue
        stt = (u_p[0], u_p[b1], u_p[b2])
        v_w = st012_by_state[stt]
        w = simplify(u_w + inv_word(v_w))
        pw = eval_word(w, letters)
        pw = pw if pw else ident
        if pw == ident or pw in collected:
            continue
        assert pw[0] == 0 and pw[b1] == b1 and pw[b2] == b2
        collected[pw] = w
        if len(closure_size(list(collected))) == tail_count:
            break
        if len(collected) > 40:
            raise AssertionError("tail generation stalled")
    # express every tail element as a product of collected elements
    tail_word_of = {ident: []}
    frontier_t = [ident]
    for q in frontier_t:
        for g, gw in collected.items():
            r = pmul(q, g)
            if r not in tail_word_of:
                tail_word_of[r] = simplify(tail_word_of[q] + gw)
                frontier_t.append(r)
    assert set(tail_word_of) == set(tail_perms) | {ident}
    assert len(tail_word_of) == tail_count
    tail_pairs = sorted(((tail_word_of[p], p) for p in tail_perms),
                        key=lambda wp: (len(wp[0]), wp[0]))
    tail_words = [w for w, _ in tail_pairs]
    tail_perm_list = [p for _, p in tail_pairs]
    tail_probe = None
    for p1 in range(N):
        for p2 in range(p1 + 1, N):
            vals = {(pp[p1], pp[p2]) for pp in tail_perm_list}
            if len(vals) == tail_count:
                tail_probe = (p1, p2)
                break
        if tail_probe:
            break
    assert tail_probe is not None, "no probe pair for the tail"
    print(f"tail probe pair: {tail_probe}")
    for w, p in tail_pairs:
        q = eval_word(w, letters)
        assert (q if q else ident) == p
    print(f"tail: {tail_count} elements from {len(collected)} "
          f"stab generators, word lengths {[len(w) for w in tail_words]}")

    for x, w in orbit_word.items():
        p = eval_word(w, letters)
        if p is None:
            assert x == 0
        else:
            assert p[0] == x
    for x, w in level2_word.items():
        p = eval_word(w, letters)
        if p is None:
            assert x == b1
        else:
            assert p[0] == 0 and p[b1] == x
    for x, w in nonedge_word.items():
        p = eval_word(w, letters)
        if p is None:
            assert x == b5
        else:
            assert p[0] == 0 and p[b5] == x
    for x, w in level3_word.items():
        p = eval_word(w, letters)
        if p is None:
            assert x == b2
        else:
            assert p[0] == 0 and p[b1] == b1 and p[b2] == x

    maxw = max(
        [len(w) for w in orbit_word.values()] +
        [len(w) for w in level2_word.values()] +
        [len(w) for w in nonedge_word.values()] +
        [len(w) for w in level3_word.values()] +
        [len(w) for w in tail_words])
    print(f"max word length across tables: {maxw}")

    # conjugation equivariance
    for gi, g in enumerate(gens):
        gi_inv = pinv(g)
        for c in range(N):
            assert pmul(pmul(gi_inv, taus[c]), g) == taus[g[c]] or \
                pmul(pmul(g, taus[c]), gi_inv) == taus[g[c]]
            assert pmul(pmul(g, taus[c]), gi_inv) == taus[g[c]]
    print("conjugation equivariance verified for all letters")

    # single commutator witness [u, v] = some transvection: dedicated
    # random pool of short words (density ~ N/|G| per pair)
    import random as _r
    rng = _r.Random(20260729 + n)
    keys = sorted(letters)
    cpool = []
    seen_perm = set()
    while len(cpool) < 1500:
        w = [keys[rng.randrange(len(keys))] for _ in range(20)]
        w = simplify(w)
        p = eval_word(w, letters)
        if p and p not in seen_perm:
            seen_perm.add(p)
            cpool.append((w, p))
    comm = None
    tries = 0
    for i in range(len(cpool)):
        if comm:
            break
        u_w, u_p = cpool[i]
        u_inv = pinv(u_p)
        for j in range(len(cpool)):
            tries += 1
            v_w, v_p = cpool[j]
            k = pmul(pmul(u_p, v_p), pmul(u_inv, pinv(v_p)))
            if k in tau_set:
                comm = (u_w, v_w, tau_set[k])
                break
    assert comm, "no commutator witness found in pool"
    u_w, v_w, c0 = comm
    print(f"commutator witness: [u, v] = tau_{c0} "
          f"(|u|={len(u_w)}, |v|={len(v_w)}, tries={tries})")

    # Frobenius witness
    fperm = tuple(index[normalize(tuple(CONJ[x] for x in v))]
                  for v in iso)
    _, fres, flev = sift([], fperm)
    assert fres != tuple(range(N)), "Frobenius must be outer"
    assert pmul(fperm, fperm) == tuple(range(N))
    ffix = [x for x in range(N) if fperm[x] == x]
    assert len(ffix) == cfg["frob_fixed"], len(ffix)
    assert sign_of(fperm) == -1
    for u in range(N):
        assert {fperm[v] for v in nbr[u]} == nbr[fperm[u]]
    print(f"Frobenius witness: outer, involution, {len(ffix)} fixed, "
          f"odd, preserves")

    # Aut chain pins over A = <gens, F>: greedy tight pins with
    # enriched profiles (adjacency to pins PLUS common-neighbour
    # counts with pins — both Aut-invariant), stabilizer generators
    # propagated by Schreier's lemma (perms only, capped).
    from explore_co3 import bsgs_order as _bo
    aperms = [list(g) for g in gens] + [list(fperm)]
    o = _bo(aperms, N, base_hint=(0, 1, 2, 3), rounds=800)
    aval = o[0] if isinstance(o, tuple) else o
    assert aval == cfg["autorder"], (aval, cfg["autorder"])
    print(f"|<gens, F>| = {aval} = 2 * {ORDER}")

    def schreier_stab_gens(gen_perms, pt, cap=300):
        trans = {pt: tuple(range(N))}
        queue = [pt]
        for x in queue:
            for g in gen_perms:
                y = g[x]
                if y not in trans:
                    trans[y] = pmul(trans[x], g)
                    queue.append(y)
        out = []
        seen = {tuple(range(N))}
        for x in trans:
            for g in gen_perms:
                sg = pmul(pmul(trans[x], g), pinv(trans[g[x]]))
                if sg not in seen:
                    seen.add(sg)
                    out.append(sg)
                    if len(out) >= cap:
                        return out, trans
        return out, trans

    def orbit_of(pt, gen_perms):
        orb = {pt}
        queue = [pt]
        for x in queue:
            for g in gen_perms:
                y = g[x]
                if y not in orb:
                    orb.add(y)
                    queue.append(y)
        return orb

    agens = [tuple(g) for g in gens] + [fperm]
    pins = [0]
    stab_gens = agens
    pin_rules = []  # (v, mems, notmems, counts, cand_list)
    remaining = cfg["autorder"] // N
    while remaining > 1:
        stab_gens, _ = schreier_stab_gens(stab_gens, pins[-1])
        assert stab_gens, "stabilizer generation collapsed"
        import itertools as _it
        best = None
        for v in range(N):
            if v in pins:
                continue
            orb = orbit_of(v, stab_gens)
            if len(orb) == 1 or len(orb) > remaining \
                    or remaining % len(orb) != 0:
                continue
            mems = [u for u in pins if v in nbr[u]]
            notmems = [u for u in pins if v not in nbr[u]]
            cands = set(range(N)) - set(pins)
            for u in mems:
                cands &= nbr[u]
            for u in notmems:
                cands -= nbr[u] | {u}
            counts = []
            counts2 = []
            if len(cands) != len(orb):
                for u in pins:
                    c = len(nbr[v] & nbr[u])
                    newc = {w for w in cands
                            if len(nbr[w] & nbr[u]) == c}
                    if len(newc) < len(cands):
                        counts.append((u, c))
                        cands = newc
                    if len(cands) == len(orb):
                        break
            if len(cands) != len(orb):
                for u1, u2 in _it.combinations(pins, 2):
                    c = len(nbr[v] & nbr[u1] & nbr[u2])
                    newc = {w for w in cands
                            if len(nbr[w] & nbr[u1] & nbr[u2]) == c}
                    if len(newc) < len(cands):
                        counts2.append((u1, u2, c))
                        cands = newc
                    if len(cands) == len(orb):
                        break
            if len(cands) == len(orb):
                if best is None or len(orb) > best[0]:
                    best = (len(orb), v, mems, notmems, counts,
                            counts2, sorted(cands))
        assert best is not None, ("no tight pin", pins, remaining)
        osz, v, mems, notmems, counts, counts2, cands = best
        pin_rules.append((v, mems, notmems, counts, counts2, cands))
        pins.append(v)
        remaining //= osz
    prod = N
    for rule in pin_rules:
        prod *= len(rule[-1])
    print(f"pin chain: base {pins}, product {N}*"
          f"{'*'.join(str(len(r[-1])) for r in pin_rules)} = {prod}")
    assert prod == cfg["autorder"], (prod, cfg["autorder"])

    def forced_steps_rich(pins_list):
        det = list(pins_list)
        det_set = set(det)
        steps = []
        while len(det_set) < N:
            progress = False
            for v in range(N):
                if v in det_set:
                    continue
                mems = [u for u in det if v in nbr[u]]
                notmems = [u for u in det if v not in nbr[u]]
                cands = set(range(N)) - det_set
                for u in mems:
                    cands &= nbr[u]
                for u in notmems:
                    cands -= nbr[u] | {u}
                counts = []
                counts2 = []
                if len(cands) > 1:
                    for u in det:
                        c = len(nbr[v] & nbr[u])
                        newc = {w for w in cands
                                if len(nbr[w] & nbr[u]) == c}
                        if len(newc) < len(cands):
                            counts.append((u, c))
                            cands = newc
                        if len(cands) == 1:
                            break
                if len(cands) > 1:
                    import itertools as _i2
                    for u1, u2 in _i2.combinations(det[-12:], 2):
                        c = len(nbr[v] & nbr[u1] & nbr[u2])
                        newc = {w for w in cands
                                if len(nbr[w] & nbr[u1] & nbr[u2]) == c}
                        if len(newc) < len(cands):
                            counts2.append((u1, u2, c))
                            cands = newc
                        if len(cands) == 1:
                            break
                if len(cands) == 1 and v in cands:
                    # excl: pins not adjacent already covered; explicit
                    # exclusions are unnecessary because cands is exact
                    steps.append((v, v, mems, notmems, [], counts,
                                  counts2))
                    det.append(v)
                    det_set.add(v)
                    progress = True
            if not progress:
                raise AssertionError(
                    ("forcing stalled", len(det_set), N))
        return steps

    _snapshot = dict(
        nbr=[sorted(x) for x in nbr], pins=list(pins),
        pin_rules=pin_rules, gen_centres=gen_centres,
        orbit_word=orbit_word, level2_word=level2_word,
        nonedge_word=nonedge_word, level3_word=level3_word,
        tail_words=tail_words, tail_perms=tail_perm_list,
        tail_probe=tail_probe, tail=tail_count, b1=b1, b5=b5, b2=b2,
        orb3=sorted(orb3), o3=o3, comm=comm, fperm=fperm,
        taus=taus, gens=gens, deg=deg,
        orb12=orb12, orb32=orb32,
        gen_swaps=gen_swaps if False else None)
    import pickle
    with open(f"/tmp/u{n}2_data.pkl", "wb") as fh:
        pickle.dump(_snapshot, fh)
    print(f"data snapshot cached to /tmp/u{n}2_data.pkl")

    steps = forced_steps_rich(pins)
    print(f"pin residual: {len(steps)} forced steps to the identity"
          f" ({sum(1 for st in steps if st[5] or st[6])} with counts)")

    def swaps_of(p):
        cycs = cycles_of(p)
        assert all(len(c) == 2 for c in cycs)
        return [tuple(c) for c in cycs]

    gen_swaps = [swaps_of(g) for g in gens]
    f_swaps = swaps_of(fperm)
    print(f"swaps: generators {[len(s) for s in gen_swaps]}, "
          f"frobenius {len(f_swaps)}")

    return dict(
        n=n, cfg=cfg, N=N, deg=deg, iso=iso, nbr=nbr, taus=taus,
        wit_nbr=wit_nbr, wit_far=wit_far,
        gens=gens, gen_centres=gen_centres, b1=b1, b5=b5,
        orb12=orb12, orb32=orb32, b2=b2, orb3=sorted(orb3), o3=o3,
        orbit_word=orbit_word, level2_word=level2_word,
        nonedge_word=nonedge_word, level3_word=level3_word,
        tail_words=tail_words, tail_perms=tail_perm_list,
        tail_probe=tail_probe, tail=tail_count,
        comm=(u_w, v_w, c0), fperm=fperm, pins=pins,
        pin_rules=pin_rules, steps=steps, gen_swaps=gen_swaps,
        f_swaps=f_swaps)


# ---------------------------------------------------------------------------
# Emission helpers
# ---------------------------------------------------------------------------


HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M
context, high reasoning).  Certificate data generated by
`scripts/build_unitary_layer.py`.
-/
"""


def wrap_chain(tokens, sep, first_indent, cont_indent, tail="", width=96):
    lines = []
    cur = first_indent
    for i, tok in enumerate(tokens):
        piece = tok + (sep if i < len(tokens) - 1 else tail)
        if cur.strip() and len(cur) + len(piece) + 1 > width:
            lines.append(cur.rstrip())
            cur = cont_indent + piece
        else:
            cur += ("" if not cur.strip() else " ") + piece
    lines.append(cur.rstrip())
    return "\n".join(lines)


def chunked_table(name, vals, ty, n_in, chunk=40):
    """Chunk defs + dispatch function `name : Fin n_in -> ty`."""
    n = len(vals)
    n_chunks = (n + chunk - 1) // chunk
    parts = []
    for k in range(n_chunks):
        lo, hi = k * chunk, min((k + 1) * chunk, n)
        toks = [str(v) for v in vals[lo:hi]]
        lits = wrap_chain(toks, ",", "  [", "   ", tail="]")
        parts.append(f"""
set_option maxRecDepth 1000000 in
/-- Chunk {k} of `{name}`. -/
def {name}Chunk{k} : List {ty} :=
{lits}
""")
    dispatch = []
    for k in range(n_chunks):
        lo, hi = k * chunk, min((k + 1) * chunk, n)
        if k < n_chunks - 1:
            dispatch.append(f"  if x.val < {hi} then"
                            f" {name}Chunk{k}.getD (x.val - {lo}) 0 else")
        else:
            dispatch.append(f"  {name}Chunk{k}.getD (x.val - {lo}) 0")
    parts.append(f"""
/-- Chunk-dispatched table `{name}`. -/
def {name} (x : Fin {n_in}) : {ty} :=
{chr(10).join(dispatch)}
""")
    return "".join(parts)


def table2d(name, rows, N, rowchunk=24, inner=40):
    """2D chunked table `name : Fin N -> Fin N -> Fin N` with rows
    split into `inner`-sized sublists (two short getD walks)."""
    n_rc = (len(rows) + rowchunk - 1) // rowchunk
    parts = []
    for k in range(n_rc):
        lo, hi = k * rowchunk, min((k + 1) * rowchunk, len(rows))
        rr = []
        for c in range(lo, hi):
            subs = []
            for j in range(0, len(rows[c]), inner):
                subs.append("[" + ", ".join(
                    str(v) for v in rows[c][j:j + inner]) + "]")
            rr.append(wrap_chain(
                subs, ",", f"  | {c} =>\n      [", "      ",
                tail="]", width=94))
        rr.append("  | _ => []")
        parts.append(f"""
set_option maxRecDepth 1000000 in
/-- Rows {lo}..{hi - 1} of `{name}`. -/
def {name}Rows{k} (c : Nat) : List (List (Fin {N})) :=
  match c with
{chr(10).join(rr)}
""")
    dispatch = []
    for k in range(n_rc):
        lo, hi = k * rowchunk, min((k + 1) * rowchunk, len(rows))
        expr = (f"(({name}Rows{k} u.val).getD (v.val / {inner}) []).getD"
                f" (v.val % {inner}) 0")
        if k < n_rc - 1:
            dispatch.append(f"  if u.val < {hi} then {expr} else")
        else:
            dispatch.append(f"  {expr}")
    parts.append(f"""
/-- Chunk-dispatched table `{name}`. -/
def {name} (u v : Fin {N}) : Fin {N} :=
{chr(10).join(dispatch)}
""")
    return "".join(parts)


def flat_perm_table(name, vals, N):
    """Flat-Nat encoded value table plus its application function.

    All N values are packed into one Nat with `bits`-wide fields, so a
    lookup is a single GMP shift and mask -- measured ~120x faster in
    the kernel than walking a chunked list."""
    bits = max(1, (N - 1).bit_length())
    flat = 0
    for i, v in enumerate(vals):
        flat |= int(v) << (bits * i)
    mask = (1 << bits) - 1
    return ("/-- Flat encoding of `" + name + "` (" + str(bits)
            + "-bit fields). -/\ndef " + name + "Flat : Nat :=\n  "
            + str(flat) + "\n\n/-- Table application for `" + name
            + "`. -/\ndef " + name + "App (x : Fin " + str(N)
            + ") : Fin " + str(N) + " :=\n  ⟨((" + name + "Flat >>> ("
            + str(bits) + " * x.val)) &&& " + str(mask) + ") % "
            + str(N) + ",\n    Nat.mod_lt _ (by norm_num)⟩\n")


def flat_rows_table(name, rows, N, chunk=64):
    """A table of flat-encoded permutations, one per row index."""
    bits = max(1, (N - 1).bit_length())
    mask = (1 << bits) - 1
    flats = []
    for r in rows:
        f = 0
        for i, v in enumerate(r):
            f |= int(v) << (bits * i)
        flats.append(str(f))
    tab = chunked_table(name + "Flat", flats, "Nat", N, chunk=chunk)
    app = ("/-- Row-indexed table application for `" + name + "`. -/\n"
           "def " + name + "App (c : Fin " + str(N) + ") (x : Fin "
           + str(N) + ") : Fin " + str(N) + " :=\n  ⟨((" + name
           + "Flat c >>> (" + str(bits) + " * x.val)) &&& " + str(mask)
           + ") % " + str(N) + ",\n    Nat.mod_lt _ (by norm_num)⟩\n")
    return tab + "\n" + app


def shard_ranges(total, parts):
    step = (total + parts - 1) // parts
    return [(lo, min(lo + step, total))
            for lo in range(0, total, step)]


class Emit:
    """Names and formatting bound to one layer."""

    def __init__(self, d):
        self.d = d
        self.N = d["N"]
        self.cfg = d["cfg"]
        self.tag = d["cfg"]["tag"]
        self.pre = self.tag.lower()
        self.ngens = len(d["gens"])
        self.mod = f"FiniteSimpleGroups.Sporadic.Unitary.{self.tag}"
        self.dir = (REPO / "FiniteSimpleGroups" / "Sporadic" /
                    "Unitary" / self.tag)
        self.perm = f"Perm{self.N}"

    def gen_name(self, i):
        return f"{self.pre}e{i}"

    def gen_names(self):
        return [self.gen_name(i) for i in range(1, self.ngens + 1)]

    def fmt_word(self, w):
        return "[" + ", ".join(f"Gen.e{li + 1}" for li in w) + "]"

    def wrap_word(self, w, first, cont):
        toks = [f"Gen.e{li + 1}" for li in w]
        return wrap_chain(toks, ",", first, cont, tail="]")

    def formperm(self, p):
        parts = []
        for cyc in cycles_of(p):
            parts.append("List.formPerm (["
                         + ", ".join(str(x) for x in cyc)
                         + f"] : List (Fin {self.N}))")
        if not parts:
            return "1"
        return (" *\n    ").join(parts)

    def word_table(self, words_by_x, name, doc):
        out = []
        for x in sorted(words_by_x):
            w = words_by_x[x]
            if not w:
                continue
            line = f"  | {x} => {self.fmt_word(w)}"
            if len(line) <= 100:
                out.append(line)
            else:
                out.append(self.wrap_word(w, f"  | {x} => [", "      "))
        out.append("  | _ => []")
        body = "\n".join(out)
        return f"""/-- {doc} -/
def {name} (x : Fin {self.N}) : Word :=
  match x.val with
{body}
"""

    def mask_finset(self, name, xs):
        m = sum(1 << x for x in xs)
        return ("/-- Membership bitmask of `" + name + "`. -/\n"
                "def " + name + "Mask : Nat :=\n  " + str(m) + "\n\n"
                "/-- `" + name + "` as a finset. -/\n"
                "def " + name + " : Finset (Fin " + str(self.N)
                + ") :=\n  Finset.univ.filter fun z =>\n    "
                + name + "Mask.testBit z.val = true\n")

    def finset_lit(self, xs, first="  ({", cont="     "):
        toks = [str(x) for x in xs]
        return wrap_chain(toks, ",", first, cont,
                          tail=f"}} : Finset (Fin {self.N}))")


def gen_basic(E):
    d = E.d
    N = E.N
    body = []
    for i, ck in enumerate(d["gen_centres"], start=1):
        g = d["gens"][i - 1]
        tab = flat_perm_table("e" + str(i), list(g), N)
        body.append(f"""{tab}
set_option maxHeartbeats 409600000 in
-- Involution certificate for the flat table.
set_option maxRecDepth 1000000 in
theorem e{i}App_invol : ∀ x : Fin {N}, e{i}App (e{i}App x) = x := by
  decide +kernel

/-- Generator {i}: the unitary transvection at the isotropic point
`{ck}` (an involution, given by its flat value table). -/
def {E.gen_name(i)} : {E.perm} :=
  ⟨e{i}App, e{i}App, e{i}App_invol, e{i}App_invol⟩

theorem {E.gen_name(i)}_inv : {E.gen_name(i)}⁻¹ = {E.gen_name(i)} :=
  rfl

theorem {E.gen_name(i)}_apply (x : Fin {N}) :
    {E.gen_name(i)} x = e{i}App x := rfl
""")
    mems = "\n\n".join(
        f"""theorem {nm}_mem : {nm} ∈ {E.tag}Subgroup :=
  Subgroup.subset_closure (by simp)""" for nm in E.gen_names())
    gset = ", ".join(E.gen_names())
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Basic definitions for the {E.tag} layer

`{E.tag}` (= `PSU({d["n"]},2)`, order {E.cfg["order"]}) as the subgroup
of `Equiv.Perm (Fin {E.N})` generated by {E.ngens} unitary
transvections of `H({d["n"] - 1},4)` on its {E.N} isotropic points.
Generators are involutions stored as chunked value tables (the table
is its own inverse), keeping every kernel evaluation a table walk.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false

/-- The ambient permutation group for the {E.N}-point action. -/
abbrev {E.perm} : Type := Equiv.Perm (Fin {E.N})
{"".join(body)}
/-- The subgroup generated by the transvections. -/
def {E.tag}Subgroup : Subgroup {E.perm} :=
  Subgroup.closure ({{{gset}}} : Set {E.perm})

instance : Group {E.tag}Subgroup :=
  inferInstance

noncomputable instance : Fintype {E.tag}Subgroup := by
  classical
  infer_instance

{mems}

end {E.tag}
end Sporadic
"""
    (E.dir / "Basic.lean").write_text(text)


def gen_words(E):
    cases = "\n".join(f"  | e{i}" for i in range(1, E.ngens + 1))
    tocases = "\n".join(
        f"  | e{i} => {E.gen_name(i)}" for i in range(1, E.ngens + 1))
    memlist = ", ".join(f"{nm}_mem" for nm in E.gen_names())
    text = f"""{HEADER}import {E.mod}.Basic

/-!
# Words in the {E.tag} generators

A {E.ngens}-letter alphabet of involutive transvections (no inverse
letters needed).
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false

/-- Generator alphabet. -/
inductive Gen where
{cases}
  deriving DecidableEq, Repr

/-- A certificate word over the generator alphabet. -/
abbrev Word : Type :=
  List Gen

namespace Gen

/-- Interpret a generator letter as a permutation. -/
def toPerm : Gen → {E.perm}
{tocases}

/-- Each generator letter evaluates into the subgroup. -/
theorem toPerm_mem (g : Gen) : g.toPerm ∈ {E.tag}Subgroup := by
  cases g <;> simp [toPerm, {memlist}]

end Gen

namespace Word

/-- Evaluate a certificate word as a permutation. -/
def eval : Word → {E.perm}
  | [] => 1
  | g :: rest => eval rest * g.toPerm

@[simp]
theorem eval_nil : eval [] = (1 : {E.perm}) :=
  rfl

@[simp]
theorem eval_cons (g : Gen) (rest : Word) :
    eval (g :: rest) = eval rest * g.toPerm :=
  rfl

/-- A word always evaluates into the subgroup. -/
theorem eval_mem : ∀ w : Word, eval w ∈ {E.tag}Subgroup
  | [] => by simp [eval]
  | g :: rest => by
      exact {E.tag}Subgroup.mul_mem (eval_mem rest) (Gen.toPerm_mem g)

/-- Interpret a word as an element of the generated group. -/
def toSub (w : Word) : {E.tag}Subgroup :=
  ⟨eval w, eval_mem w⟩

@[simp]
theorem toSub_toPerm (w : Word) : (toSub w).1 = eval w :=
  rfl

end Word

end {E.tag}
end Sporadic
"""
    (E.dir / "Words.lean").write_text(text)


def range_sharded(E, name, binder, stmt_body, parts, heartbeats,
                  comment, extra_binders=""):
    """Emit `parts` range-sharded private lemmas over the first binder
    `∀ u : Fin N, lo ≤ u.val → u.val < hi → ...` plus the assembled
    public theorem."""
    N = E.N
    shards = []
    for k, (lo, hi) in enumerate(shard_ranges(N, parts)):
        shards.append(f"""
set_option maxHeartbeats {heartbeats} in
-- {comment} (rows {lo}..{hi - 1}).
set_option maxRecDepth 1000000 in
private theorem {name}_shard{k} :
    ∀ {binder} : Fin {N}, {lo} ≤ {binder}.val → {binder}.val < {hi} →
      {stmt_body} := by
  decide +kernel
""")
    asm = []
    ranges = shard_ranges(N, parts)
    for k, (lo, hi) in enumerate(ranges):
        lb = "(by omega)" if k == 0 else f"h{k}"
        if hi < N:
            asm.append(f"  rcases Nat.lt_or_ge {binder}.val {hi}"
                       f" with h{k + 1} | h{k + 1}")
            asm.append(f"  · exact {name}_shard{k} {binder} {lb}"
                       f" h{k + 1}{extra_binders}")
        else:
            asm.append(f"  exact {name}_shard{k} {binder} {lb}"
                       f" {binder}.isLt{extra_binders}")
    return shards, asm


def row_cert(E, name, parts, heartbeats, comment):
    """Sharded rowOkB certificates plus the assembled row theorem."""
    N = E.N
    ranges = shard_ranges(N, parts)
    shards = []
    for k, (lo, hi) in enumerate(ranges):
        shards.append(
            "\nset_option maxHeartbeats " + str(heartbeats) + " in\n"
            "-- " + comment + " (rows " + str(lo) + ".." + str(hi - 1)
            + ").\nset_option maxRecDepth 1000000 in\n"
            "private theorem " + name + "Ok" + str(k) + " :\n"
            "    SimsChain.rowOkB " + str(N) + " " + name + "Row "
            + str(lo) + " " + str(hi - lo) + " = true := by\n"
            "  decide +kernel\n")
    asm = ["  intro u"]
    for k, (lo, hi) in enumerate(ranges):
        call = ("SimsChain.rowOkB_sound " + str(hi - lo) + " " + str(lo)
                + " " + name + "Ok" + str(k) + " u (by omega) (by omega)")
        if hi < N:
            asm.append("  rcases Nat.lt_or_ge u.val " + str(hi)
                       + " with h" + str(k + 1) + " | h" + str(k + 1))
            asm.append("  · exact " + call)
        else:
            asm.append("  exact " + call)
    thm = ("\ntheorem " + name + "_all : ∀ u : Fin " + str(N) + ", "
           + name + "Row u = true := by\n" + "\n".join(asm) + "\n")
    return "".join(shards) + thm


def gen_graph(E):
    d = E.d
    N = E.N
    nbr = d["nbr"]
    masks = [sum(1 << v for v in sorted(nbr[u])) for u in range(N)]
    mask_tab = chunked_table("nbrMask", [str(m) for m in masks], "Nat",
                             N, chunk=64)
    ps = max(2, N // 100)

    symm = row_cert(E, "symm", ps, 409600000,
                    "Generated symmetry certificate")
    irr = row_cert(E, "irr", 2, 102400000,
                   "Generated irreflexivity certificate")
    diam = row_cert(E, "diam", ps * 2, 819200000,
                    "Generated diameter-two certificate")
    codiam = row_cert(E, "codiam", ps * 2, 819200000,
                      "Generated complement-diameter-two certificate")

    pres_blocks = []
    for i, nm in enumerate(E.gen_names(), start=1):
        pres_blocks.append(
            "\n/-- Adjacency row check for generator " + str(i) + ". -/\n"
            "def pres" + str(i) + "Row (u : Fin " + str(N)
            + ") : Bool :=\n  (List.finRange " + str(N)
            + ").all fun v => adjB (" + nm + " u) (" + nm
            + " v) == adjB u v\n"
            + row_cert(E, "pres" + str(i), ps, 409600000,
                       "Generated adjacency-preservation certificate")
            + "\ntheorem " + nm + "_preserves_adj :\n"
            "    ∀ u v : Fin " + str(N) + ", adjB (" + nm + " u) ("
            + nm + " v) = adjB u v := by\n"
            "  intro u v\n"
            "  exact eq_of_beq (List.all_eq_true.mp (pres" + str(i)
            + "_all u) v (List.mem_finRange v))\n"
            "\ntheorem " + nm + "_preserves_nbrs : PreservesNbrs "
            + nm + " :=\n  preservesNbrs_of_adj " + nm
            + "_preserves_adj\n")

    if d["n"] >= 6:
        suborb_txt = ""
    else:
        suborb_txt = (
            "/-! ## Structural facts for the chain -/\n\n"
            + E.mask_finset("orbNbrSet", d["orb12"]) + "\n"
            + E.mask_finset("orbFarSet", d["orb32"]) + "\n"
            "set_option maxHeartbeats 409600000 in\n"
            "set_option maxRecDepth 1000000 in\n"
            "/-- The neighbours of `0` are the near suborbit. -/\n"
            "theorem nbrs_zero : nbrs 0 = orbNbrSet := by\n"
            "  ext w\n  simp only [mem_nbrs_iff]\n  revert w\n"
            "  decide +kernel\n\n"
            "set_option maxHeartbeats 409600000 in\n"
            "set_option maxRecDepth 1000000 in\n"
            "/-- The non-neighbours of `0` are the far suborbit. -/\n"
            "theorem non_nbrs_zero :\n"
            "    ∀ w : Fin " + str(N) + ", w ∉ nbrs 0 → w ≠ 0 →"
            " w ∈ orbFarSet := by\n"
            "  simp only [mem_nbrs_iff]\n  decide +kernel\n")

    pres_cases = "\n".join(
        "      · exact " + nm + "_preserves_nbrs"
        for nm in E.gen_names())
    rfl_bars = " | ".join(["rfl"] * E.ngens)

    text = f"""{HEADER}import {E.mod}.Words
import FiniteSimpleGroups.Sporadic.Unitary.SimsChain

/-!
# The collinearity graph on {N} points, as vertex bitmasks

Adjacency is a `Nat` bitmask per vertex, so every bulk certificate is a
constant-cost `testBit` fold: symmetry, irreflexivity, both
diameter-two statements (with the witness produced by a Boolean
search), and adjacency preservation for the generators.  The
`Finset`-valued neighbour map used by the downstream layers is the
filter of the adjacency test.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
{mask_tab}
/-- Adjacency test. -/
def adjB (u v : Fin {N}) : Bool :=
  (nbrMask u).testBit v.val

/-- The neighbour map of the collinearity graph. -/
def nbrs (v : Fin {N}) : Finset (Fin {N}) :=
  Finset.univ.filter fun w => adjB v w = true

theorem mem_nbrs_iff {{u w : Fin {N}}} : w ∈ nbrs u ↔ adjB u w = true := by
  simp [nbrs]

/-- A permutation preserves the neighbour map. -/
def PreservesNbrs (g : {E.perm}) : Prop :=
  ∀ v : Fin {N}, (nbrs v).image g = nbrs (g v)

/-- Pointwise adjacency preservation gives neighbour-map preservation. -/
theorem preservesNbrs_of_adj {{g : {E.perm}}}
    (h : ∀ u v : Fin {N}, adjB (g u) (g v) = adjB u v) :
    PreservesNbrs g := by
  intro v
  ext w
  simp only [Finset.mem_image, mem_nbrs_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [h v x]
    exact hx
  · intro hw
    have hgi : g (g⁻¹ w) = w := Equiv.Perm.eq_inv_iff_eq.mp rfl
    refine ⟨g⁻¹ w, ?_, hgi⟩
    rw [← h v (g⁻¹ w), hgi]
    exact hw

/-- Row predicate: symmetry of the adjacency test. -/
def symmRow (u : Fin {N}) : Bool :=
  (List.finRange {N}).all fun v => adjB u v == adjB v u
{symm}
theorem adjB_symm : ∀ u v : Fin {N}, adjB u v = adjB v u := by
  intro u v
  exact eq_of_beq (List.all_eq_true.mp (symm_all u) v
    (List.mem_finRange v))

/-- Adjacency is symmetric. -/
theorem mem_nbrs_symm : ∀ u v : Fin {N}, u ∈ nbrs v → v ∈ nbrs u := by
  intro u v h
  rw [mem_nbrs_iff] at h ⊢
  rw [adjB_symm]
  exact h

/-- Row predicate: irreflexivity. -/
def irrRow (u : Fin {N}) : Bool :=
  !adjB u u
{irr}
/-- No vertex is its own neighbour. -/
theorem not_mem_nbrs_self : ∀ v : Fin {N}, v ∉ nbrs v := by
  intro v hv
  rw [mem_nbrs_iff] at hv
  have h := irr_all v
  rw [irrRow, hv] at h
  exact absurd h (by decide)

/-- Row predicate: a common neighbour exists for every non-edge. -/
def diamRow (u : Fin {N}) : Bool :=
  (List.finRange {N}).all fun v =>
    (u == v) || adjB u v ||
      (List.finRange {N}).any fun w => adjB u w && adjB v w
{diam}
/-- The graph has diameter two. -/
theorem common_nbr_exists :
    ∀ u v : Fin {N}, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin {N}, w ∈ nbrs u ∧ w ∈ nbrs v := by
  intro u v huv hadj
  rw [mem_nbrs_iff] at hadj
  have hv := List.all_eq_true.mp (diam_all u) v (List.mem_finRange v)
  rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
  · rcases Bool.or_eq_true _ _ |>.mp h1 with he | ha
    · exact absurd (eq_of_beq he) huv
    · exact absurd ha hadj
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h2
    obtain ⟨hwu, hwv⟩ := Bool.and_eq_true _ _ |>.mp hw
    exact ⟨w, mem_nbrs_iff.mpr hwu, mem_nbrs_iff.mpr hwv⟩

/-- Row predicate: a common non-neighbour exists for every edge. -/
def codiamRow (u : Fin {N}) : Bool :=
  (List.finRange {N}).all fun v =>
    !adjB u v ||
      (List.finRange {N}).any fun w =>
        !adjB u w && !adjB v w && !(w == u) && !(w == v)
{codiam}
/-- The complement has diameter two. -/
theorem common_non_nbr_exists :
    ∀ u v : Fin {N}, v ∈ nbrs u →
      ∃ w : Fin {N}, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v := by
  intro u v hadj
  rw [mem_nbrs_iff] at hadj
  have hv := List.all_eq_true.mp (codiam_all u) v (List.mem_finRange v)
  rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
  · rw [hadj] at h1
    exact absurd h1 (by decide)
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h2
    obtain ⟨hw3, hwv⟩ := Bool.and_eq_true _ _ |>.mp hw
    obtain ⟨hw2, hwu⟩ := Bool.and_eq_true _ _ |>.mp hw3
    obtain ⟨hnu, hnv⟩ := Bool.and_eq_true _ _ |>.mp hw2
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · rw [mem_nbrs_iff]
      exact fun hc => absurd (hc ▸ hnu) (by decide)
    · rw [mem_nbrs_iff]
      exact fun hc => absurd (hc ▸ hnv) (by decide)
    · exact fun hc => by simp [hc] at hwu
    · exact fun hc => by simp [hc] at hwv
{"".join(pres_blocks)}
/-! ## Closure certificates -/

theorem PreservesNbrs.one : PreservesNbrs (1 : {E.perm}) := by
  intro v
  simp

theorem PreservesNbrs.mul {{g h : {E.perm}}}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs.inv {{g : {E.perm}}}
    (hg : PreservesNbrs g) : PreservesNbrs g⁻¹ := by
  intro v
  have h := hg (g⁻¹ v)
  have hv : g (g⁻¹ v) = v := Equiv.Perm.eq_inv_iff_eq.mp rfl
  rw [hv] at h
  rw [← h, Finset.image_image]
  have hcomp : (⇑g⁻¹ ∘ ⇑g) = id := by
    funext x
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
  rw [hcomp, Finset.image_id]

/-- Every element of the subgroup preserves the neighbour map. -/
theorem {E.tag}_preserves_nbrs {{g : {E.perm}}}
    (hg : g ∈ {E.tag}Subgroup) :
    PreservesNbrs g := by
  exact Subgroup.closure_induction
    (p := fun x _ => PreservesNbrs x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with {rfl_bars}
{pres_cases})
    PreservesNbrs.one
    (fun x y _ _ hx hy => PreservesNbrs.mul hx hy)
    (fun x _ hx => PreservesNbrs.inv hx)
    hg

/-! ## Transport lemmas -/

/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : {E.perm}) (hpres : PreservesNbrs π)
    {{u u' v : Fin {N}}} (hu : π u = u') (hv : v ∈ nbrs u) :
    π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : {E.perm}) (hpres : PreservesNbrs π)
    {{u u' v : Fin {N}}} (hu : π u = u') (hv : v ∉ nbrs u) :
    π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-- Unequal preimages give unequal values. -/
theorem ne_of_value (π : {E.perm}) {{u u' w : Fin {N}}}
    (hu : π u = u') (hw : w ≠ u) : π w ≠ u' := by
  intro h
  exact hw (π.injective (h.trans hu.symm))

/-- Common-neighbour counts with a fixed pin are preserved. -/
theorem common_count_map (π : {E.perm}) (hpres : PreservesNbrs π)
    {{u u' : Fin {N}}} (hu : π u = u') (v : Fin {N}) :
    (nbrs (π v) ∩ nbrs u').card = (nbrs v ∩ nbrs u).card := by
  classical
  rw [← hu, ← hpres v, ← hpres u,
    ← Finset.image_inter _ _ π.injective]
  exact Finset.card_image_of_injective _ π.injective

/-- Triple-intersection counts with two fixed pins are preserved. -/
theorem common_count2_map (π : {E.perm}) (hpres : PreservesNbrs π)
    {{u1 u1' u2 u2' : Fin {N}}} (hu1 : π u1 = u1') (hu2 : π u2 = u2')
    (v : Fin {N}) :
    (nbrs (π v) ∩ nbrs u1' ∩ nbrs u2').card =
      (nbrs v ∩ nbrs u1 ∩ nbrs u2).card := by
  classical
  rw [← hu1, ← hu2, ← hpres v, ← hpres u1, ← hpres u2,
    ← Finset.image_inter _ _ π.injective,
    ← Finset.image_inter _ _ π.injective]
  exact Finset.card_image_of_injective _ π.injective

{suborb_txt}
end {E.tag}
end Sporadic
"""
    (E.dir / "Graph.lean").write_text(text)


def gen_transitivity(E):
    d = E.d
    N = E.N
    b1, b5, b2 = d["b1"], d["b5"], d["b2"]
    tail_lits = []
    for w in d["tail_words"]:
        if not w:
            tail_lits.append("    []")
        else:
            tail_lits.append(E.wrap_word(w, "    [", "     "))
    tail_body = ",\n".join(tail_lits)

    text = f"""{HEADER}import {E.mod}.Graph

/-!
# Transitivity certificates for {E.tag}

Word tables for the {N}-point action along the base
`(0, {b1}, {b2})`, the far-suborbit words, and the {d["tail"]} tail
words, giving the cardinality lower bound
`{N} · {d["deg"]} · {d["o3"]} · {d["tail"]} = {E.cfg["order"]}`.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
set_option maxRecDepth 1000000

{E.word_table(d["orbit_word"], "orbitZeroWord",
              "Words sending `0` to `x`.")}
{E.word_table(d["level2_word"], "levelTwoWord",
              f"Words fixing `0` and sending `{b1}` to `x` (neighbours).")}
{E.word_table(d["nonedge_word"], "nonEdgeWord",
              f"Words fixing `0` and sending `{b5}` to `x` (non-nbrs).")}
{E.word_table(d["level3_word"], "levelThreeWord",
              f"Words fixing `0`, `{b1}` and sending `{b2}` into its orbit.")}
{E.mask_finset("orb3Set", d["orb3"])}
/-- The {d["tail"]} tail words (three-point stabilizer elements). -/
def tailWordList : List Word :=
  [
{tail_body}
  ]

set_option maxHeartbeats 409600000 in
-- Generated word-evaluation certificates.
set_option maxRecDepth 1000000 in
/-- The orbit words send `0` to every point. -/
theorem orbitZeroWord_maps_zero_all :
    ∀ x : Fin {N}, (Word.eval (orbitZeroWord x)) (0 : Fin {N}) = x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The level-two words fix `0`. -/
theorem levelTwoWord_fixes_zero_all :
    ∀ x : Fin {N}, x ∈ nbrs 0 →
      (Word.eval (levelTwoWord x)) (0 : Fin {N}) = 0 := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The level-two words send `{b1}` to the requested neighbour. -/
theorem levelTwoWord_maps_all :
    ∀ x : Fin {N}, x ∈ nbrs 0 →
      (Word.eval (levelTwoWord x)) ({b1} : Fin {N}) = x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The non-edge words fix `0`. -/
theorem nonEdgeWord_fixes_zero_all :
    ∀ x : Fin {N}, x ∉ nbrs 0 → x ≠ 0 →
      (Word.eval (nonEdgeWord x)) (0 : Fin {N}) = 0 := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The non-edge words send `{b5}` to the requested non-neighbour. -/
theorem nonEdgeWord_maps_all :
    ∀ x : Fin {N}, x ∉ nbrs 0 → x ≠ 0 →
      (Word.eval (nonEdgeWord x)) ({b5} : Fin {N}) = x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The level-three words fix `0`. -/
theorem levelThreeWord_fixes_zero_all :
    ∀ x : Fin {N}, x ∈ orb3Set →
      (Word.eval (levelThreeWord x)) (0 : Fin {N}) = 0 := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The level-three words fix `{b1}`. -/
theorem levelThreeWord_fixes_b1_all :
    ∀ x : Fin {N}, x ∈ orb3Set →
      (Word.eval (levelThreeWord x)) ({b1} : Fin {N}) = {b1} := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- The level-three words send `{b2}` into the orbit. -/
theorem levelThreeWord_maps_all :
    ∀ x : Fin {N}, x ∈ orb3Set →
      (Word.eval (levelThreeWord x)) ({b2} : Fin {N}) = x := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tailWordList_length : tailWordList.length = {d["tail"]} := by
  decide

set_option maxHeartbeats 819200000 in
-- Three fixed-point evaluations per word.
set_option maxRecDepth 1000000 in
/-- The tail words fix the base `0`, `{b1}`, `{b2}`. -/
theorem tailWordList_fixes_base :
    ∀ w ∈ tailWordList,
      (Word.eval w) (0 : Fin {N}) = 0 ∧
      (Word.eval w) ({b1} : Fin {N}) = {b1} ∧
      (Word.eval w) ({b2} : Fin {N}) = {b2} := by
  decide +kernel

set_option maxHeartbeats 819200000 in
-- Two probe evaluations per word; the {d["tail"]} probe image pairs
-- are pairwise distinct, which suffices for distinctness of the words.
set_option maxRecDepth 1000000 in
/-- The tail words are separated by the probe pair
`{d["tail_probe"]}`. -/
theorem tailWordList_probe_nodup :
    (tailWordList.map fun w =>
      ((Word.eval w) ({d["tail_probe"][0]} : Fin {N}),
       (Word.eval w) ({d["tail_probe"][1]} : Fin {N}))).Nodup := by
  decide +kernel

end {E.tag}
end Sporadic
"""
    (E.dir / "Transitivity.lean").write_text(text)


def gen_transvections(E):
    d = E.d
    N = E.N
    tau_tab = flat_rows_table("tau", [list(t) for t in d["taus"]], N)

    psn = max(3, N // 60)
    tv_shards, tv_asm = range_sharded(
        E, "tauApp_invol", "c",
        f"∀ x : Fin {N}, tauApp c (tauApp c x) = x",
        psn, 819200000, "Involution certificate for the family table")

    conj_blocks = []
    for i, nm in enumerate(E.gen_names(), start=1):
        sh, asm = range_sharded(
            E, f"conjPt_e{i}", "c",
            f"∀ x : Fin {N},\n"
            f"        e{i}App (tauApp c (e{i}App x)) ="
            f" tauApp ({nm} c) x",
            max(3, N // 60), 819200000,
            "Generated pointwise conjugation certificate")
        conj_blocks.append("".join(sh) + f"""
private theorem conjPt_e{i} :
    ∀ c : Fin {N}, ∀ x : Fin {N},
      e{i}App (tauApp c (e{i}App x)) = tauApp ({nm} c) x := by
  intro c
{chr(10).join(asm)}

/-- Conjugation by `{nm}` transports the transvection family. -/
theorem conj_e{i} :
    ∀ c : Fin {N},
      {nm} * transvectionAt c * {nm}⁻¹ =
        transvectionAt ({nm} c) := by
  intro c
  apply Equiv.ext
  intro x
  exact conjPt_e{i} c x

theorem conj_e{i}Inv :
    ∀ c : Fin {N},
      {nm}⁻¹ * transvectionAt c * {nm} =
        transvectionAt ({nm}⁻¹ c) :=
  conj_letter_inv conj_e{i}
""")

    gen_eq = []
    for i, ck in enumerate(d["gen_centres"], start=1):
        gen_eq.append(f"""
set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
/-- Generator {i} is the transvection at centre `{ck}`. -/
theorem {E.gen_name(i)}_eq_transvectionAt :
    {E.gen_name(i)} = transvectionAt {ck} := by
  apply Equiv.ext
  decide
""")

    u_w, v_w, c0 = d["comm"]
    letters = {i: d["gens"][i] for i in range(len(d["gens"]))}
    u_p = eval_word(u_w, letters)
    v_p = eval_word(v_w, letters)
    tau0 = d["taus"][c0]
    ui, vi = pinv(u_p), pinv(v_p)
    lean_comm = pmul(pmul(pmul(vi, ui), v_p), u_p)
    if lean_comm == tau0:
        cu_w, cv_w = u_w, v_w
    else:
        cu_w, cv_w = inv_word(v_w), inv_word(u_w)
        cu_p2, cv_p2 = eval_word(cu_w, letters), eval_word(cv_w, letters)
        lc = pmul(pmul(pmul(pinv(cv_p2), pinv(cu_p2)), cv_p2), cu_p2)
        assert lc == tau0, "commutator orientation mismatch"

    transporter = []
    for i, ck in enumerate(d["gen_centres"], start=1):
        t = simplify(inv_word(d["orbit_word"][c0])
                     + d["orbit_word"][ck])
        pt = eval_word(t, letters)
        pt = pt if pt else tuple(range(N))
        assert pt[c0] == ck
        transporter.append((i, ck, t))

    trans_defs = []
    for i, ck, t in transporter:
        body = (f"def toC{i}Word : Word :=\n"
                + E.wrap_word(t, "  [", "   "))
        trans_defs.append(f"""
/-- Transporter word `{c0} → {ck}` for generator {i}. -/
{body}

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
theorem toC{i}_maps :
    (Word.eval toC{i}Word) ({c0} : Fin {N}) = {ck} := by
  decide +kernel
""")

    text = f"""{HEADER}import {E.mod}.Transitivity

/-!
# Unitary transvections and their equivariance

The transvection family as a chunked value table (each member is an
involution, so the table is its own inverse), the conjugation
transport certificates, and the perfectness seed
`⁅U, V⁆ = transvectionAt {c0}` with transporter words to the
generator centres.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
{tau_tab}{"".join(tv_shards)}
theorem tauApp_invol :
    ∀ c : Fin {N}, ∀ x : Fin {N}, tauApp c (tauApp c x) = x := by
  intro c
{chr(10).join(tv_asm)}

/-- The transvection with centre `c`. -/
def transvectionAt (c : Fin {N}) : {E.perm} :=
  ⟨tauApp c, tauApp c, tauApp_invol c, tauApp_invol c⟩

theorem transvectionAt_apply (c x : Fin {N}) :
    transvectionAt c x = tauApp c x := rfl

/-- The inverse direction of a conjugation certificate. -/
theorem conj_letter_inv {{g : {E.perm}}}
    (h : ∀ c : Fin {N},
      g * transvectionAt c * g⁻¹ = transvectionAt (g c)) :
    ∀ c : Fin {N},
      g⁻¹ * transvectionAt c * g = transvectionAt (g⁻¹ c) := by
  intro c
  have h' := h (g⁻¹ c)
  have happ : g (g⁻¹ c) = c := Equiv.Perm.eq_inv_iff_eq.mp rfl
  rw [happ] at h'
  rw [← h']
  group
{"".join(conj_blocks)}
/-- A permutation transports the transvection family (equivariantly on
centres), in both directions. -/
def MapsTransvections (g : {E.perm}) : Prop :=
  (∀ c : Fin {N}, g * transvectionAt c * g⁻¹ = transvectionAt (g c)) ∧
  (∀ c : Fin {N}, g⁻¹ * transvectionAt c * g = transvectionAt (g⁻¹ c))

theorem mapsTransvections_one : MapsTransvections 1 := by
  constructor <;> intro c <;> simp

theorem mapsTransvections_mul {{g h : {E.perm}}}
    (hg : MapsTransvections g) (hh : MapsTransvections h) :
    MapsTransvections (g * h) := by
  constructor
  · intro c
    have hstep : g * h * transvectionAt c * (g * h)⁻¹ =
        g * (h * transvectionAt c * h⁻¹) * g⁻¹ := by
      group
    rw [hstep, hh.1 c, hg.1 (h c)]
    rfl
  · intro c
    have hstep : (g * h)⁻¹ * transvectionAt c * (g * h) =
        h⁻¹ * (g⁻¹ * transvectionAt c * g) * h := by
      group
    rw [hstep, hg.2 c, hh.2 (g⁻¹ c)]
    rfl

theorem mapsTransvections_inv {{g : {E.perm}}}
    (hg : MapsTransvections g) : MapsTransvections g⁻¹ := by
  constructor
  · intro c
    simpa using hg.2 c
  · intro c
    simpa using hg.1 c

/-- Every element of the subgroup transports the family. -/
theorem mapsTransvections_of_mem {{g : {E.perm}}}
    (hg : g ∈ {E.tag}Subgroup) :
    MapsTransvections g := by
  refine Subgroup.closure_induction
    (p := fun x _ => MapsTransvections x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with {" | ".join(["rfl"] * E.ngens)}
{chr(10).join(f"    · exact ⟨conj_e{i}, conj_e{i}Inv⟩"
              for i in range(1, E.ngens + 1))}
  · exact mapsTransvections_one
  · intro x y _ _ hx hy
    exact mapsTransvections_mul hx hy
  · intro x _ hx
    exact mapsTransvections_inv hx
{"".join(gen_eq)}
/-- The base transvection is the first generator. -/
theorem transvection_zero_mem : transvectionAt 0 ∈ {E.tag}Subgroup := by
  rw [← {E.gen_name(1)}_eq_transvectionAt]
  exact {E.gen_name(1)}_mem

/-! ## The perfectness seed -/

def commUWord : Word :=
{E.wrap_word(cu_w, "  [", "   ")}

def commVWord : Word :=
{E.wrap_word(cv_w, "  [", "   ")}

/-- Commutator witness `U` (a word evaluation). -/
def commU : {E.perm} :=
  Word.eval commUWord

/-- Commutator witness `V` (a word evaluation). -/
def commV : {E.perm} :=
  Word.eval commVWord

theorem commU_mem : commU ∈ {E.tag}Subgroup :=
  Word.eval_mem _

theorem commV_mem : commV ∈ {E.tag}Subgroup :=
  Word.eval_mem _

set_option maxHeartbeats 819200000 in
set_option maxRecDepth 1000000 in
/-- The seed commutator identity. -/
theorem tauC0_comm_id :
    transvectionAt {c0} = commU * commV * commU⁻¹ * commV⁻¹ := by
  apply Equiv.ext
  decide

theorem tauC0_mem : transvectionAt {c0} ∈ {E.tag}Subgroup := by
  rw [tauC0_comm_id]
  exact {E.tag}Subgroup.mul_mem
    ({E.tag}Subgroup.mul_mem
      ({E.tag}Subgroup.mul_mem commU_mem commV_mem)
      ({E.tag}Subgroup.inv_mem commU_mem))
    ({E.tag}Subgroup.inv_mem commV_mem)
{"".join(trans_defs)}
end {E.tag}
end Sporadic
"""
    (E.dir / "Transvections.lean").write_text(text)


def gen_cardinality(E):
    d = E.d
    N = E.N
    b1, b2, o3, tail = d["b1"], d["b2"], d["o3"], d["tail"]
    deg = d["deg"]
    ORDER = E.cfg["order"]
    text = f"""{HEADER}import {E.mod}.Transvections

/-!
# Cardinality lower bound for {E.tag}

Orbit-stabilizer along the base `0, {b1}, {b2}`:
`{ORDER} = {N} * {deg} * {o3} * {tail} ≤ |{E.tag}|`.
The matching upper bound is in `AutBound.lean` and `Sign.lean`.
-/

set_option maxRecDepth 1000000

namespace Sporadic
namespace {E.tag}

set_option Elab.async false

/-- Stabilizer of the first base point. -/
abbrev Stab0 : Type :=
  MulAction.stabilizer {E.tag}Subgroup (0 : Fin {N})

/-- Stabilizer of the first two base points. -/
abbrev Stab01 : Type :=
  MulAction.stabilizer Stab0 ({b1} : Fin {N})

/-- Stabilizer of the three base points. -/
abbrev StabTail : Type :=
  MulAction.stabilizer Stab01 ({b2} : Fin {N})

theorem first_orbit_witness (x : Fin {N}) :
    ∃ g : {E.tag}Subgroup, g.1 (0 : Fin {N}) = x :=
  ⟨Word.toSub (orbitZeroWord x), by
    simpa using orbitZeroWord_maps_zero_all x⟩

theorem orbit_zero_eq_univ :
    MulAction.orbit {E.tag}Subgroup (0 : Fin {N}) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨g, hg⟩ := first_orbit_witness x
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩

theorem orbit_zero_ncard :
    (MulAction.orbit {E.tag}Subgroup (0 : Fin {N})).ncard = {N} := by
  rw [orbit_zero_eq_univ, Set.ncard_univ]
  simp

theorem card_eq_first_orbit_mul_stabilizer :
    Nat.card {E.tag}Subgroup = {N} * Nat.card Stab0 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      {E.tag}Subgroup (0 : Fin {N})]
  rw [Set.fintypeCard_eq_ncard, orbit_zero_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab0)]

def stab0Element (x : Fin {N}) (hx : x ∈ nbrs 0) : Stab0 :=
  ⟨Word.toSub (levelTwoWord x), by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelTwoWord x)) (0 : Fin {N}) = 0
    exact levelTwoWord_fixes_zero_all x hx⟩

theorem second_orbit_witness (x : Fin {N}) (hx : x ∈ nbrs 0) :
    ∃ g : Stab0, g.1.1 ({b1} : Fin {N}) = x :=
  ⟨stab0Element x hx, by
    change (Word.eval (levelTwoWord x)) ({b1} : Fin {N}) = x
    exact levelTwoWord_maps_all x hx⟩

theorem stab0_orbit_lower :
    {deg} ≤ (MulAction.orbit Stab0 ({b1} : Fin {N})).ncard := by
  have hsub : ↑(nbrs 0) ⊆ MulAction.orbit Stab0 ({b1} : Fin {N}) := by
    intro x hx
    obtain ⟨g, hg⟩ := second_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩
  calc {deg} = (↑(nbrs 0) : Set (Fin {N})).ncard := by
        rw [Set.ncard_coe_finset]
        decide
    _ ≤ (MulAction.orbit Stab0 ({b1} : Fin {N})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_stab0_eq :
    Nat.card Stab0 =
      (MulAction.orbit Stab0 ({b1} : Fin {N})).ncard *
        Nat.card Stab01 := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab0
      ({b1} : Fin {N})]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab01)]

def stab01Element (x : Fin {N}) (hx : x ∈ orb3Set) : Stab01 :=
  let g0 : Stab0 :=
    ⟨Word.toSub (levelThreeWord x), by
      rw [MulAction.mem_stabilizer_iff]
      change (Word.eval (levelThreeWord x)) (0 : Fin {N}) = 0
      exact levelThreeWord_fixes_zero_all x hx⟩
  ⟨g0, by
    rw [MulAction.mem_stabilizer_iff]
    change (Word.eval (levelThreeWord x)) ({b1} : Fin {N}) = {b1}
    exact levelThreeWord_fixes_b1_all x hx⟩

theorem third_orbit_witness (x : Fin {N}) (hx : x ∈ orb3Set) :
    ∃ g : Stab01, g.1.1.1 ({b2} : Fin {N}) = x :=
  ⟨stab01Element x hx, by
    change (Word.eval (levelThreeWord x)) ({b2} : Fin {N}) = x
    exact levelThreeWord_maps_all x hx⟩

theorem stab01_orbit_lower :
    {o3} ≤ (MulAction.orbit Stab01 ({b2} : Fin {N})).ncard := by
  have hsub : ↑orb3Set ⊆ MulAction.orbit Stab01 ({b2} : Fin {N}) := by
    intro x hx
    obtain ⟨g, hg⟩ := third_orbit_witness x (Finset.mem_coe.mp hx)
    exact ⟨g, by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg⟩
  calc {o3} = (↑orb3Set : Set (Fin {N})).ncard := by
        rw [Set.ncard_coe_finset]
        decide
    _ ≤ (MulAction.orbit Stab01 ({b2} : Fin {N})).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_stab01_eq :
    Nat.card Stab01 =
      (MulAction.orbit Stab01 ({b2} : Fin {N})).ncard *
        Nat.card StabTail := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group Stab01
      ({b2} : Fin {N})]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := StabTail)]

/-- The tail elements as members of the three-point stabilizer. -/
noncomputable def tailList : List StabTail :=
  tailWordList.pmap
    (fun w hw =>
      (⟨⟨⟨Word.toSub w, by
            rw [MulAction.mem_stabilizer_iff]
            change (Word.eval w) (0 : Fin {N}) = 0
            exact (tailWordList_fixes_base w hw).1⟩, by
          rw [MulAction.mem_stabilizer_iff]
          change (Word.eval w) ({b1} : Fin {N}) = {b1}
          exact (tailWordList_fixes_base w hw).2.1⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change (Word.eval w) ({b2} : Fin {N}) = {b2}
        exact (tailWordList_fixes_base w hw).2.2⟩ : StabTail))
    (fun _ h => h)

theorem tailList_map_probe :
    tailList.map (fun g : StabTail =>
        (g.1.1.1.1 ({E.d["tail_probe"][0]} : Fin {N}),
         g.1.1.1.1 ({E.d["tail_probe"][1]} : Fin {N}))) =
      tailWordList.map (fun w =>
        ((Word.eval w) ({E.d["tail_probe"][0]} : Fin {N}),
         (Word.eval w) ({E.d["tail_probe"][1]} : Fin {N}))) :=
  rfl

theorem tailList_nodup : tailList.Nodup := by
  have h := tailWordList_probe_nodup
  rw [← tailList_map_probe] at h
  exact h.of_map _

theorem tailList_length : tailList.length = {tail} := by
  rw [tailList, List.length_pmap]
  exact tailWordList_length

theorem stabTail_lower : {tail} ≤ Nat.card StabTail := by
  classical
  haveI : Fintype StabTail := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc {tail} = tailList.length := tailList_length.symm
    _ ≤ Fintype.card StabTail := tailList_nodup.length_le_card

theorem card_lower : {ORDER} ≤ Nat.card {E.tag}Subgroup := by
  have h3 : {o3} * {tail} ≤
      (MulAction.orbit Stab01 ({b2} : Fin {N})).ncard *
        Nat.card StabTail :=
    Nat.mul_le_mul stab01_orbit_lower stabTail_lower
  have h2 : {deg} * ({o3} * {tail}) ≤
      (MulAction.orbit Stab0 ({b1} : Fin {N})).ncard *
        Nat.card Stab01 := by
    rw [card_stab01_eq]
    exact Nat.mul_le_mul stab0_orbit_lower h3
  have h1 : {N} * ({deg} * ({o3} * {tail})) ≤ {N} * Nat.card Stab0 := by
    rw [card_stab0_eq]
    exact Nat.mul_le_mul_left {N} h2
  calc ({ORDER} : ℕ) = {N} * ({deg} * ({o3} * {tail})) := by norm_num
    _ ≤ {N} * Nat.card Stab0 := h1
    _ = Nat.card {E.tag}Subgroup := card_eq_first_orbit_mul_stabilizer.symm

end {E.tag}
end Sporadic
"""
    (E.dir / "Cardinality.lean").write_text(text)


def gen_autbound(E):
    d = E.d
    N = E.N
    pins = d["pins"]
    pin_rules = d["pin_rules"]
    steps = d["steps"]
    deg = d["deg"]
    AUTORDER = E.cfg["autorder"]
    npins = len(pins)

    pin_sections = []
    for li, (v, mems, notmems, counts, counts2, cands) in enumerate(
            pin_rules, start=2):
        lits = wrap_chain([str(x) for x in cands], ",", "  [", "   ",
                          tail="]")
        hyps = []
        for u in mems:
            hyps.append(f"w ∈ nbrs ({u} : Fin {N})")
        for u in notmems:
            hyps.append(f"w ∉ nbrs ({u} : Fin {N})")
            hyps.append(f"w ≠ ({u} : Fin {N})")
        for u, c in counts:
            hyps.append(f"(nbrs w ∩ nbrs ({u} : Fin {N})).card = {c}")
        for u1, u2, c in counts2:
            hyps.append(
                f"(nbrs w ∩ nbrs ({u1} : Fin {N}) ∩"
                f" nbrs ({u2} : Fin {N})).card = {c}")
        hyp_txt = " →\n      ".join(hyps)
        pin_sections.append(f"""
set_option maxRecDepth 1000000 in
/-- Level-{li} candidate list (size {len(cands)}). -/
def pinList{li} : List (Fin {N}) :=
{lits}

set_option maxHeartbeats 819200000 in
-- Generated pin certificate (adjacency and common-count profile).
set_option maxRecDepth 1000000 in
theorem pin{li}_mem :
    ∀ w : Fin {N},
      {hyp_txt} →
      w ∈ pinList{li} := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem pin{li}_length : pinList{li}.length = {len(cands)} := by
  decide
""")

    hname = {p: (f"h{p}", str(p)) for p in pins}
    lemmas = []
    proof = []
    for k, (v, target, mems, notmems, excl, fcounts, fcounts2) in \
            enumerate(steps, start=1):
        assert target == v
        hyps, args = [], []
        for u in mems:
            hyps.append(f"w ∈ nbrs {hname[u][1]}")
            args.append(f"(mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in notmems:
            hyps.append(f"w ∉ nbrs {hname[u][1]}")
            args.append(
                f"(not_mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in excl:
            hyps.append(f"w ≠ {hname[u][1]}")
            args.append(f"(ne_of_value π {hname[u][0]} (by decide))")
        for u, c in fcounts:
            hyps.append(f"(nbrs w ∩ nbrs {hname[u][1]}).card = {c}")
            args.append(
                f"((common_count_map π hpres {hname[u][0]} {v}).trans"
                f" (by decide))")
        for u1, u2, c in fcounts2:
            hyps.append(
                f"(nbrs w ∩ nbrs {hname[u1][1]} ∩"
                f" nbrs {hname[u2][1]}).card = {c}")
            args.append(
                f"((common_count2_map π hpres {hname[u1][0]}"
                f" {hname[u2][0]} {v}).trans (by decide))")
        stmt = wrap_chain(hyps, " →", f"    ∀ w : Fin {N},", "      ",
                          tail=f" → w = {target} := by")
        lemmas.append(f"private theorem force_{k} :\n{stmt}\n"
                      "  decide +kernel\n")
        body = wrap_chain(args, "", f"  force_{k} _", "    ")
        proof.append(f"  have hv{v} : π {v} = {target} :=\n{body}")
        hname[v] = (f"hv{v}", str(target))
    leaf = ["  apply Equiv.ext", "  intro x", "  fin_cases x"]
    for x in range(N):
        leaf.append(f"  · exact {hname[x][0]}")

    fix_hyps = wrap_chain(
        [f"(h{p} : π {p} = {p})" for p in pins], "",
        "    (hpres : PreservesNbrs π)", "    ")

    stab_defs = []
    prev = "AutGammaT"
    for li, p in enumerate(pins, start=1):
        stab_defs.append(f"""
/-- Stabilizer of the first {li} pin(s). -/
abbrev Stab{li}A : Type := MulAction.stabilizer {prev} ({p} : Fin {N})
""")
        prev = f"Stab{li}A"

    depth_lemmas = []
    for li in range(1, npins + 1):
        ones = ".1" * li
        depth_lemmas.append(f"""
theorem s{li}_pres (g : Stab{li}A) : PreservesNbrs g{ones}.1 :=
  g{ones}.2
""")
        for lj in range(li):
            pj = pins[lj]
            inner = ".1" * (li - lj - 1)
            depth_lemmas.append(f"""
theorem s{li}_fixes_{pj} (g : Stab{li}A) : g{ones}.1 {pj} = {pj} := by
  have hfix := MulAction.mem_stabilizer_iff.mp g{inner}.2
  simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hfix
""")

    chain_eqs = []
    prev = "AutGammaT"
    for li, p in enumerate(pins, start=1):
        chain_eqs.append(f"""
theorem card_chain{li} :
    Nat.card {prev} =
      (MulAction.orbit {prev} ({p} : Fin {N})).ncard *
        Nat.card Stab{li}A := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group {prev}
      ({p} : Fin {N})]
  rw [Set.fintypeCard_eq_ncard]
  rw [← Nat.card_eq_fintype_card (α := Stab{li}A)]
""")
        prev = f"Stab{li}A"

    orbit_bounds = [f"""
theorem orbit1_le :
    (MulAction.orbit AutGammaT ({pins[0]} : Fin {N})).ncard ≤ {N} := by
  have h := Set.ncard_le_ncard
    (Set.subset_univ (MulAction.orbit AutGammaT ({pins[0]} : Fin {N})))
    Set.finite_univ
  simpa [Set.ncard_univ] using h
"""]
    for li, (v, mems, notmems, counts, counts2, cands) in enumerate(
            pin_rules, start=2):
        sli = li - 1
        gpath = ".1" * sli
        margs = []
        for u in mems:
            margs.append(
                f"(mem_nbrs_map g{gpath}.1 (s{sli}_pres g)"
                f" (s{sli}_fixes_{u} g) (by decide))")
        for u in notmems:
            margs.append(
                f"(not_mem_nbrs_map g{gpath}.1 (s{sli}_pres g)"
                f" (s{sli}_fixes_{u} g) (by decide))")
            margs.append(
                f"(ne_of_value g{gpath}.1"
                f" (s{sli}_fixes_{u} g) (by decide))")
        for u, c in counts:
            margs.append(
                f"((common_count_map g{gpath}.1 (s{sli}_pres g)"
                f" (s{sli}_fixes_{u} g) {v}).trans (by decide))")
        for u1, u2, c in counts2:
            margs.append(
                f"((common_count2_map g{gpath}.1 (s{sli}_pres g)"
                f" (s{sli}_fixes_{u1} g) (s{sli}_fixes_{u2} g)"
                f" {v}).trans (by decide))")
        arg_txt = wrap_chain(margs, "", f"    (pin{li}_mem _", "      ",
                             tail=")")
        orbit_bounds.append(f"""
theorem orbit{li}_subset :
    MulAction.orbit Stab{sli}A ({v} : Fin {N}) ⊆
      ↑pinList{li}.toFinset := by
  rintro x ⟨g, rfl⟩
  change g{gpath}.1 {v} ∈ (↑pinList{li}.toFinset : Set (Fin {N}))
  refine Finset.mem_coe.mpr (List.mem_toFinset.mpr ?_)
  exact
{arg_txt}

theorem orbit{li}_le :
    (MulAction.orbit Stab{sli}A ({v} : Fin {N})).ncard ≤
      {len(cands)} := by
  have h := Set.ncard_le_ncard orbit{li}_subset
    pinList{li}.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at h
  calc (MulAction.orbit Stab{sli}A ({v} : Fin {N})).ncard
      ≤ pinList{li}.toFinset.card := h
    _ ≤ pinList{li}.length := pinList{li}.toFinset_card_le
    _ = {len(cands)} := pin{li}_length
""")

    tail_args_g = wrap_chain(
        [f"(s{npins}_fixes_{p} g)" for p in pins], "",
        f"    fixed_base_unique _ (s{npins}_pres g)", "      ")
    tail_args_h = wrap_chain(
        [f"(s{npins}_fixes_{p} h)" for p in pins], "",
        f"    fixed_base_unique _ (s{npins}_pres h)", "      ")
    subtype_exts = "\n".join(["  apply Subtype.ext"] * (npins + 1))

    # calc assembly
    sizes = [N] + [len(r[-1]) for r in pin_rules]
    ncard_terms = []
    prev = "AutGammaT"
    for li, p in enumerate(pins, start=1):
        ncard_terms.append(
            f"(MulAction.orbit {prev} ({p} : Fin {N})).ncard")
        prev = f"Stab{li}A"
    expr = f"Nat.card Stab{npins}A"
    for t in reversed(ncard_terms):
        expr = f"{t} *\n        ({expr})"
    bound = "1"
    for c in reversed(sizes):
        bound = f"{c} * ({bound})"
    mulle = "stabLast_le"
    names = ["orbit1_le"] + [f"orbit{li}_le"
                             for li in range(2, npins + 1)]
    for nm in reversed(names):
        mulle = f"Nat.mul_le_mul {nm}\n          ({mulle})"
    rw_chain = ", ".join(f"card_chain{li}" for li in range(1, npins + 1))

    text = f"""{HEADER}import {E.mod}.Cardinality

/-!
# The automorphism bound `|Aut(Γ)| ≤ {AUTORDER}`

Stabilizer chain of the pinned base `{tuple(pins)}` with profile
candidate lists (adjacency plus common-neighbour counts) and a
{len(steps)}-step forced-propagation residual.
-/

set_option maxRecDepth 1000000

namespace Sporadic
namespace {E.tag}

set_option Elab.async false

/-- The automorphism group of the collinearity graph. -/
def AutGamma : Subgroup {E.perm} where
  carrier := {{π | PreservesNbrs π}}
  one_mem' := PreservesNbrs.one
  mul_mem' := fun ha hb => PreservesNbrs.mul ha hb
  inv_mem' := fun ha => PreservesNbrs.inv ha

theorem mem_AutGamma {{π : {E.perm}}} :
    π ∈ AutGamma ↔ PreservesNbrs π :=
  Iff.rfl

/-- `AutGamma` as a type. -/
abbrev AutGammaT : Type := AutGamma

noncomputable instance : Fintype AutGammaT := by
  classical
  infer_instance

theorem le_AutGamma : {E.tag}Subgroup ≤ AutGamma := by
  intro g hg
  exact (mem_AutGamma).mpr ({E.tag}_preserves_nbrs hg)
{"".join(stab_defs)}{"".join(depth_lemmas)}
/-! ## Pin certificates -/
{"".join(pin_sections)}
/-! ## The forced residual -/

{chr(10).join(lemmas)}
set_option maxHeartbeats 819200000 in
-- Forced propagation with {N} case checks.
/-- Fixing the base pins forces the identity. -/
theorem fixed_base_unique (π : {E.perm})
{fix_hyps} :
    π = 1 := by
{chr(10).join(proof)}
{chr(10).join(leaf)}

/-! ## The stabilizer chain -/
{"".join(chain_eqs)}{"".join(orbit_bounds)}
/-- The base-fixing subgroup is trivial. -/
theorem stabLast_le : Nat.card Stab{npins}A ≤ 1 := by
  classical
  haveI : Fintype Stab{npins}A := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_le_one_iff]
  intro g h
  have hg : g{'.1' * npins}.1 = 1 :=
{tail_args_g}
  have hh : h{'.1' * npins}.1 = 1 :=
{tail_args_h}
{subtype_exts}
  exact hg.trans hh.symm

/-! ## The bound -/

theorem card_AutGamma_le : Nat.card AutGammaT ≤ {AUTORDER} := by
  calc Nat.card AutGammaT
      = {expr} := by
        rw [{rw_chain}]
    _ ≤ {bound} := by
        exact {mulle}
    _ = {AUTORDER} := by norm_num

end {E.tag}
end Sporadic
"""
    (E.dir / "AutBound.lean").write_text(text)


def gen_sign(E):
    d = E.d
    N = E.N
    ORDER = E.cfg["order"]
    AUTORDER = E.cfg["autorder"]

    sign_gens = "\n".join(f"""
set_option maxHeartbeats 409600000 in
-- Kernel-computed sign of the table permutation.
set_option maxRecDepth 1000000 in
/-- Generator {i} is even. -/
theorem sign_{nm} : Equiv.Perm.sign {nm} = 1 := by
  decide +kernel
""" for i, nm in enumerate(E.gen_names(), start=1))

    gen_cases = "\n".join(
        f"  · exact ⟨{nm}_preserves_nbrs, sign_{nm}⟩"
        for nm in E.gen_names())

    text = f"""{HEADER}import {E.mod}.AutBound

/-!
# The sign kill: `|{E.tag}| ≤ {ORDER}`

The generators are even while the Frobenius witness (given by its
value table) is odd; signs are computed directly by the kernel on the
table permutations.  Hence the subgroup lies in the even half of
`AutGamma`: `|{E.tag}| ≤ |AutGamma| / 2 ≤ {ORDER}`.
-/

set_option maxRecDepth 1000000

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
{sign_gens}
{chunked_table("frobTab", [f"({v} : Fin {N})" for v in d["fperm"]],
               f"(Fin {N})", N)}
set_option maxHeartbeats 409600000 in
-- Involution certificate for the Frobenius table.
set_option maxRecDepth 1000000 in
theorem frobTab_invol : ∀ x : Fin {N}, frobTab (frobTab x) = x := by
  decide +kernel

/-- The Frobenius witness: the field automorphism of `F₄` acting on
the isotropic points (as a value table). -/
def frob : {E.perm} :=
  ⟨frobTab, frobTab, frobTab_invol, frobTab_invol⟩

set_option maxHeartbeats 819200000 in
-- Generated neighbour-map certificate for the Frobenius witness.
set_option maxRecDepth 1000000 in
theorem frob_preserves : PreservesNbrs frob := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Kernel-computed sign of the table permutation.
set_option maxRecDepth 1000000 in
/-- The Frobenius witness is odd. -/
theorem sign_frob : Equiv.Perm.sign frob = -1 := by
  decide +kernel

/-! ## The even subgroup of AutGamma -/

/-- Adjacency-preserving even permutations. -/
def EvenAut : Subgroup {E.perm} where
  carrier := {{π | PreservesNbrs π ∧ Equiv.Perm.sign π = 1}}
  one_mem' := ⟨PreservesNbrs.one, by simp⟩
  mul_mem' := fun ha hb =>
    ⟨PreservesNbrs.mul ha.1 hb.1, by
      rw [map_mul, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun ha =>
    ⟨PreservesNbrs.inv ha.1, by
      rw [map_inv, ha.2, inv_one]⟩

theorem le_EvenAut : {E.tag}Subgroup ≤ EvenAut := by
  rw [{E.tag}Subgroup, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with {" | ".join(["rfl"] * E.ngens)}
{gen_cases}

/-- Doubling map: `K × Bool` embeds into `AutGamma`. -/
def double : EvenAut × Bool → AutGammaT
  | (k, false) => ⟨k.1, k.2.1⟩
  | (k, true) => ⟨frob * k.1, PreservesNbrs.mul frob_preserves k.2.1⟩

theorem double_injective : Function.Injective double := by
  rintro ⟨k, bk⟩ ⟨l, bl⟩ h
  have hval : (double (k, bk)).1 = (double (l, bl)).1 :=
    congrArg Subtype.val h
  cases bk <;> cases bl
  · exact Prod.ext (Subtype.ext hval) rfl
  · exfalso
    have hsign := congrArg Equiv.Perm.sign hval
    rw [show (double (k, false)).1 = k.1 from rfl,
      show (double (l, true)).1 = frob * l.1 from rfl] at hsign
    rw [k.2.2, map_mul, sign_frob, l.2.2, mul_one] at hsign
    exact (by decide : ¬((1 : ℤˣ) = -1)) hsign
  · exfalso
    have hsign := congrArg Equiv.Perm.sign hval
    rw [show (double (k, true)).1 = frob * k.1 from rfl,
      show (double (l, false)).1 = l.1 from rfl] at hsign
    rw [map_mul, sign_frob, k.2.2, mul_one, l.2.2] at hsign
    exact (by decide : ¬((-1 : ℤˣ) = 1)) hsign
  · have hcancel : frob * k.1 = frob * l.1 := hval
    have : k.1 = l.1 := mul_left_cancel hcancel
    exact Prod.ext (Subtype.ext this) rfl

theorem card_double :
    Nat.card (EvenAut × Bool) = Nat.card EvenAut * 2 := by
  classical
  rw [Nat.card_prod]
  congr 1
  simp [Nat.card_eq_fintype_card]

theorem card_EvenAut_le : Nat.card EvenAut ≤ {ORDER} := by
  classical
  have hinj := Nat.card_le_card_of_injective double double_injective
  rw [card_double] at hinj
  have h := le_trans hinj card_AutGamma_le
  omega

/-- The self-contained upper bound. -/
theorem card_upper : Nat.card {E.tag}Subgroup ≤ {ORDER} := by
  classical
  have hle := Nat.card_le_card_of_injective
    (Subgroup.inclusion le_EvenAut)
    (Subgroup.inclusion_injective le_EvenAut)
  exact le_trans hle card_EvenAut_le

/-- The cardinality of the layer. -/
theorem card_eq : Nat.card {E.tag}Subgroup = {ORDER} :=
  le_antisymm card_upper card_lower

end {E.tag}
end Sporadic
"""
    (E.dir / "Sign.lean").write_text(text)


def gen_simplicity(E):
    d = E.d
    N = E.N
    b1, b5 = d["b1"], d["b5"]
    c0 = d["comm"][2]
    Sub = f"{E.tag}Subgroup"

    gen_comm_cases = []
    for i, ck in enumerate(d["gen_centres"], start=1):
        nm = E.gen_name(i)
        gen_comm_cases.append(f"""
theorem gen{i}_in_commutator :
    (⟨{nm}, {nm}_mem⟩ : {Sub}) ∈
      ⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆ := by
  have hw := (mapsTransvections_of_mem
    (Word.eval_mem toC{i}Word)).1 ({c0} : Fin {N})
  rw [toC{i}_maps] at hw
  have hgen : (⟨{nm}, {nm}_mem⟩ : {Sub}) =
      (Word.toSub toC{i}Word) * ⟨transvectionAt {c0}, tauC0_mem⟩ *
        (Word.toSub toC{i}Word)⁻¹ := by
    apply Subtype.ext
    change {nm} =
      Word.eval toC{i}Word * transvectionAt {c0} *
        (Word.eval toC{i}Word)⁻¹
    rw [hw, {nm}_eq_transvectionAt]
  rw [hgen]
  have hnorm :
      (⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆).Normal :=
    inferInstance
  exact hnorm.conj_mem _ tauC0_in_commutator _
""")

    top_cases = "\n".join(
        f"    · exact gen{i}_in_commutator"
        for i in range(1, E.ngens + 1))
    rfl_bars = " | ".join(["rfl"] * E.ngens)

    dep = "ChainCard" if E.d["n"] >= 6 else "Sign"
    text = f"""{HEADER}import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import {E.mod}.{dep}

/-!
# Simplicity of {E.tag} by the Iwasawa argument

The rank-3 orbital route of the `U42` layer: a nontrivial normal
subgroup moves along an edge or a non-edge, orbital word certificates
plus diameter two (both ways) make it reach every point from `0`,
decomposition against the order-2 transvection group at `0` puts every
commutator inside it, and the seed identity
`⁅U, V⁆ = transvectionAt {c0}` (transported to every generator centre
by conjugation) makes the group perfect.
-/

open scoped commutatorElement

set_option maxRecDepth 1000000

namespace Sporadic
namespace {E.tag}

set_option Elab.async false

theorem perm_apply_inv_self (f : {E.perm}) (x : Fin {N}) :
    f (f⁻¹ x) = x :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

theorem perm_inv_apply_self (f : {E.perm}) (x : Fin {N}) :
    f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ## Orbital transitivity certificates -/

/-- Move the base edge `(0, {b1})` to any ordered edge. -/
theorem edge_witness_from_base (x y : Fin {N}) (hxy : y ∈ nbrs x) :
    ∃ g : {Sub}, g.1 0 = x ∧ g.1 {b1} = y := by
  classical
  set A := Word.toSub (orbitZeroWord x) with hA
  have hA0 : A.1 (0 : Fin {N}) = x := by
    simpa [hA] using orbitZeroWord_maps_zero_all x
  have hAinv : A.1⁻¹ x = 0 := by
    rw [← hA0, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∈ nbrs 0 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv ({E.tag}_preserves_nbrs A.2)
    have := mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  set B := Word.toSub (levelTwoWord z) with hB
  have hBfix : B.1 (0 : Fin {N}) = 0 := by
    simpa [hB] using levelTwoWord_fixes_zero_all z hz
  have hBone : B.1 ({b1} : Fin {N}) = z := by
    simpa [hB] using levelTwoWord_maps_all z hz
  refine ⟨A * B, ?_, ?_⟩
  · change (A.1 * B.1) 0 = x
    rw [Equiv.Perm.mul_apply, hBfix, hA0]
  · change (A.1 * B.1) {b1} = y
    rw [Equiv.Perm.mul_apply, hBone, hzdef, perm_apply_inv_self]

/-- Move any ordered edge to any ordered edge. -/
theorem edge_witness (p q u v : Fin {N}) (hpq : q ∈ nbrs p)
    (huv : v ∈ nbrs u) :
    ∃ g : {Sub}, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := edge_witness_from_base p q hpq
  obtain ⟨g2, h2u, h2v⟩ := edge_witness_from_base u v huv
  have hinvp : g1.1⁻¹ p = 0 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = {b1} := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-- Move the base non-edge `(0, {b5})` to any ordered non-edge. -/
theorem nonedge_witness_from_base (x y : Fin {N})
    (hxy : y ∉ nbrs x) (hne : y ≠ x) :
    ∃ g : {Sub}, g.1 0 = x ∧ g.1 {b5} = y := by
  classical
  set A := Word.toSub (orbitZeroWord x) with hA
  have hA0 : A.1 (0 : Fin {N}) = x := by
    simpa [hA] using orbitZeroWord_maps_zero_all x
  have hAinv : A.1⁻¹ x = 0 := by
    rw [← hA0, perm_inv_apply_self]
  set z := A.1⁻¹ y with hzdef
  have hz : z ∉ nbrs 0 := by
    have hpres : PreservesNbrs A.1⁻¹ :=
      PreservesNbrs.inv ({E.tag}_preserves_nbrs A.2)
    have := not_mem_nbrs_map A.1⁻¹ hpres hAinv hxy
    rwa [← hzdef] at this
  have hz0 : z ≠ 0 := by
    intro h
    apply hne
    have : y = A.1 (0 : Fin {N}) := by
      rw [← h, hzdef, perm_apply_inv_self]
    rw [this, hA0]
  set C := Word.toSub (nonEdgeWord z) with hC
  have hCfix : C.1 (0 : Fin {N}) = 0 := by
    simpa [hC] using nonEdgeWord_fixes_zero_all z hz hz0
  have hC5 : C.1 ({b5} : Fin {N}) = z := by
    simpa [hC] using nonEdgeWord_maps_all z hz hz0
  refine ⟨A * C, ?_, ?_⟩
  · change (A.1 * C.1) 0 = x
    rw [Equiv.Perm.mul_apply, hCfix, hA0]
  · change (A.1 * C.1) {b5} = y
    rw [Equiv.Perm.mul_apply, hC5, hzdef, perm_apply_inv_self]

/-- Move any ordered non-edge to any ordered non-edge. -/
theorem nonedge_witness (p q u v : Fin {N})
    (hpq : q ∉ nbrs p) (hqp : q ≠ p) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ g : {Sub}, g.1 p = u ∧ g.1 q = v := by
  obtain ⟨g1, h1p, h1q⟩ := nonedge_witness_from_base p q hpq hqp
  obtain ⟨g2, h2u, h2v⟩ := nonedge_witness_from_base u v huv hvu
  have hinvp : g1.1⁻¹ p = 0 := by
    rw [← h1p, perm_inv_apply_self]
  have hinvq : g1.1⁻¹ q = {b5} := by
    rw [← h1q, perm_inv_apply_self]
  refine ⟨g2 * g1⁻¹, ?_, ?_⟩
  · change (g2.1 * g1.1⁻¹) p = u
    rw [Equiv.Perm.mul_apply, hinvp, h2u]
  · change (g2.1 * g1.1⁻¹) q = v
    rw [Equiv.Perm.mul_apply, hinvq, h2v]

/-! ## Transitivity of nontrivial normal subgroups -/

theorem exists_moved_of_ne_bot (N' : Subgroup {Sub}) (hbot : N' ≠ ⊥) :
    ∃ n ∈ N', ∃ p : Fin {N}, n.1 p ≠ p := by
  by_contra h
  push Not at h
  apply hbot
  rw [eq_bot_iff]
  intro n hn
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply Equiv.ext
  intro p
  simpa using h n hn p

theorem normal_edge_witness (N' : Subgroup {Sub}) (hN : N'.Normal)
    {{n : {Sub}}} (hnN : n ∈ N') {{p : Fin {N}}} (hadj : n.1 p ∈ nbrs p)
    (u v : Fin {N}) (huv : v ∈ nbrs u) :
    ∃ m ∈ N', m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := edge_witness p (n.1 p) u v hadj huv
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

theorem normal_nonedge_witness (N' : Subgroup {Sub}) (hN : N'.Normal)
    {{n : {Sub}}} (hnN : n ∈ N') {{p : Fin {N}}}
    (hnadj : n.1 p ∉ nbrs p) (hne : n.1 p ≠ p)
    (u v : Fin {N}) (huv : v ∉ nbrs u) (hvu : v ≠ u) :
    ∃ m ∈ N', m.1 u = v := by
  obtain ⟨g, hgp, hgq⟩ := nonedge_witness p (n.1 p) u v hnadj hne huv hvu
  refine ⟨g * n * g⁻¹, hN.conj_mem n hnN g, ?_⟩
  have hinv : g.1⁻¹ u = p := by
    rw [← hgp, perm_inv_apply_self]
  change (g.1 * n.1 * g.1⁻¹) u = v
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, hgq]

/-- A nontrivial normal subgroup reaches every point from `0`. -/
theorem normal_zero_witness (N' : Subgroup {Sub}) (hN : N'.Normal)
    {{n : {Sub}}} (hnN : n ∈ N') {{p : Fin {N}}} (hp : n.1 p ≠ p)
    (x : Fin {N}) :
    ∃ m ∈ N', m.1 0 = x := by
  by_cases hx0 : x = 0
  · exact ⟨1, N'.one_mem, by simp [hx0]⟩
  by_cases hadj : n.1 p ∈ nbrs p
  · by_cases hxadj : x ∈ nbrs 0
    · exact normal_edge_witness N' hN hnN hadj 0 x hxadj
    · obtain ⟨w, hw0, hwx⟩ :=
        common_nbr_exists 0 x (fun h => hx0 h.symm) hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_edge_witness N' hN hnN hadj 0 w hw0
      obtain ⟨m2, hm2N, hm2⟩ := normal_edge_witness N' hN hnN hadj w x
        (mem_nbrs_symm _ _ hwx)
      refine ⟨m2 * m1, N'.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 0 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
  · by_cases hxadj : x ∈ nbrs 0
    · obtain ⟨w, hw0, hwx, hw0', hwx'⟩ :=
        common_non_nbr_exists 0 x hxadj
      obtain ⟨m1, hm1N, hm1⟩ :=
        normal_nonedge_witness N' hN hnN hadj hp 0 w hw0 hw0'
      have hxw : x ∉ nbrs w := fun h => hwx (mem_nbrs_symm _ _ h)
      obtain ⟨m2, hm2N, hm2⟩ :=
        normal_nonedge_witness N' hN hnN hadj hp w x hxw
          (fun h => hwx' h.symm)
      refine ⟨m2 * m1, N'.mul_mem hm2N hm1N, ?_⟩
      change (m2.1 * m1.1) 0 = x
      rw [Equiv.Perm.mul_apply, hm1, hm2]
    · exact normal_nonedge_witness N' hN hnN hadj hp 0 x hxadj hx0

/-! ## The abelian base group TBase -/

/-- The subgroup generated by the transvection at `0` (order 2). -/
def TBase : Subgroup {E.perm} :=
  Subgroup.closure {{transvectionAt 0}}

theorem TBase_le : TBase ≤ {Sub} := by
  rw [TBase, Subgroup.closure_le]
  rintro _ rfl
  exact transvection_zero_mem

/-- `TBase` viewed inside the subgroup. -/
def TT : Subgroup {Sub} :=
  TBase.subgroupOf {Sub}

theorem transvection_zero_mem_TBase : transvectionAt 0 ∈ TBase :=
  Subgroup.subset_closure rfl

/-- The elements of `TBase` commute pairwise. -/
theorem TBase_comm : ∀ a ∈ TBase, ∀ b ∈ TBase, Commute a b := by
  intro a ha
  refine Subgroup.closure_induction
    (p := fun a _ => ∀ b ∈ TBase, Commute a b) ?_ ?_ ?_ ?_ ha
  · rintro _ rfl b hb
    refine Subgroup.closure_induction
      (p := fun b _ => Commute (transvectionAt 0) b) ?_ ?_ ?_ ?_ hb
    · rintro _ rfl
      exact Commute.refl _
    · exact Commute.one_right _
    · intro x y _ _ hx hy
      exact hx.mul_right hy
    · intro x _ hx
      exact hx.inv_right
  · intro b _
    exact Commute.one_left _
  · intro x y _ _ hx hy b hb
    exact (hx b hb).mul_left (hy b hb)
  · intro x _ hx b hb
    exact (hx b hb).inv_left

/-! ## Decomposition g = n * t -/

theorem decompose (N' : Subgroup {Sub}) (hN : N'.Normal)
    (htrans : ∀ c : Fin {N}, ∃ m ∈ N', m.1 0 = c) (g : {Sub}) :
    ∃ n ∈ N', ∃ t ∈ TT, g = n * t := by
  obtain ⟨gp, hgmem⟩ := g
  refine Subgroup.closure_induction
    (p := fun x hx => ∃ n ∈ N', ∃ t ∈ TT,
      (⟨x, hx⟩ : {Sub}) = n * t) ?_ ?_ ?_ ?_ hgmem
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have key : ∀ (c : Fin {N}) (hxe : x = transvectionAt c)
        (hmem : x ∈ {Sub}),
        ∃ n ∈ N', ∃ t ∈ TT, (⟨x, hmem⟩ : {Sub}) = n * t := by
      intro c hxe hmem
      obtain ⟨m, hmN, hm0⟩ := htrans c
      have hminv : m.1⁻¹ c = 0 := by
        rw [← hm0, perm_inv_apply_self]
      have hk' := (mapsTransvections_of_mem m.2).2 c
      rw [hminv] at hk'
      set t : {Sub} := m⁻¹ * ⟨x, hmem⟩ * m with htdef
      have htT : t ∈ TT := by
        rw [TT, Subgroup.mem_subgroupOf]
        have : (t : {E.perm}) = transvectionAt 0 := by
          rw [htdef]
          change m.1⁻¹ * x * m.1 = _
          rw [hxe, ← hk']
        rw [this]
        exact transvection_zero_mem_TBase
      set n : {Sub} := m * t * m⁻¹ * t⁻¹ with hndef
      have hnN : n ∈ N' := by
        rw [hndef]
        have h1 : t * m⁻¹ * t⁻¹ ∈ N' := by
          have := hN.conj_mem m⁻¹ (N'.inv_mem hmN) t
          simpa [mul_assoc] using this
        have := N'.mul_mem hmN h1
        simpa [mul_assoc] using this
      refine ⟨n, hnN, t, htT, ?_⟩
      rw [hndef, htdef]
      group
    rcases hx with {rfl_bars}
{chr(10).join(f"    · exact key _ {E.gen_name(i)}_eq_transvectionAt _"
              for i in range(1, E.ngens + 1))}
  · refine ⟨1, N'.one_mem, 1, TT.one_mem, ?_⟩
    apply Subtype.ext
    simp
  · rintro x y hxm hym ⟨n1, hn1, t1, ht1, hx⟩ ⟨n2, hn2, t2, ht2, hy⟩
    have hxy : (⟨x * y, Subgroup.mul_mem _ hxm hym⟩ : {Sub}) =
        (⟨x, hxm⟩ : {Sub}) * ⟨y, hym⟩ := rfl
    refine ⟨n1 * (t1 * n2 * t1⁻¹),
      N'.mul_mem hn1 (hN.conj_mem n2 hn2 t1),
      t1 * t2, TT.mul_mem ht1 ht2, ?_⟩
    rw [hxy, hx, hy]
    group
  · rintro x hxm ⟨n1, hn1, t1, ht1, hx⟩
    have hxi : (⟨x⁻¹, Subgroup.inv_mem _ hxm⟩ : {Sub}) =
        (⟨x, hxm⟩ : {Sub})⁻¹ := rfl
    refine ⟨t1⁻¹ * n1⁻¹ * t1, ?_, t1⁻¹, TT.inv_mem ht1, ?_⟩
    · have := hN.conj_mem n1⁻¹ (N'.inv_mem hn1) t1⁻¹
      simpa [mul_assoc] using this
    · rw [hxi, hx]
      group

/-! ## Commutators land in N -/

theorem commutator_mem (N' : Subgroup {Sub}) (hN : N'.Normal)
    (htrans : ∀ c : Fin {N}, ∃ m ∈ N', m.1 0 = c) (a b : {Sub}) :
    ⁅a, b⁆ ∈ N' := by
  haveI := hN
  obtain ⟨na, hna, ta, hta, ha⟩ := decompose N' hN htrans a
  obtain ⟨nb, hnb, tb, htb, hb⟩ := decompose N' hN htrans b
  set φ := QuotientGroup.mk' N' with hφ
  have hker : ∀ g : {Sub}, φ g = 1 ↔ g ∈ N' := by
    intro g
    exact QuotientGroup.eq_one_iff g
  have hφa : φ a = φ ta := by
    rw [ha, map_mul, (hker na).mpr hna, one_mul]
  have hφb : φ b = φ tb := by
    rw [hb, map_mul, (hker nb).mpr hnb, one_mul]
  have hcomm : Commute ta tb := by
    have h := TBase_comm ta.1 (Subgroup.mem_subgroupOf.mp hta) tb.1
      (Subgroup.mem_subgroupOf.mp htb)
    exact Subtype.ext h
  have : φ ⁅a, b⁆ = 1 := by
    rw [map_commutatorElement, hφa, hφb, ← map_commutatorElement,
      commutatorElement_eq_one_iff_commute.mpr hcomm, map_one]
  exact (hker _).mp this

/-! ## Perfectness from the seed identity -/

theorem tauC0_commutator :
    (⟨transvectionAt {c0}, tauC0_mem⟩ : {Sub}) =
      ⁅(⟨commU, commU_mem⟩ : {Sub}), ⟨commV, commV_mem⟩⁆ := by
  apply Subtype.ext
  change transvectionAt {c0} = commU * commV * commU⁻¹ * commV⁻¹
  exact tauC0_comm_id

theorem tauC0_in_commutator :
    (⟨transvectionAt {c0}, tauC0_mem⟩ : {Sub}) ∈
      ⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆ := by
  rw [tauC0_commutator]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top _)
{"".join(gen_comm_cases)}
/-- The layer is perfect. -/
theorem top_le_commutator :
    ∀ g : {Sub},
      g ∈ ⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆ := by
  intro g
  obtain ⟨gp, hgmem⟩ := g
  refine Subgroup.closure_induction
    (p := fun x hx => (⟨x, hx⟩ : {Sub}) ∈
      ⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆)
    ?_ ?_ ?_ ?_ hgmem
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with {rfl_bars}
{chr(10).join(f"    · exact gen{i}_in_commutator"
              for i in range(1, E.ngens + 1))}
  · exact Subgroup.one_mem _
  · intro x y hxm hym hx hy
    exact Subgroup.mul_mem _ hx hy
  · intro x hxm hx
    exact Subgroup.inv_mem _ hx

/-! ## Main theorem -/

set_option maxHeartbeats 409600000 in
-- Nontriviality is checked by computation.
set_option maxRecDepth 1000000 in
theorem {E.gen_name(1)}_ne_one : {E.gen_name(1)} ≠ 1 := by
  decide

theorem nontrivial_sub : Nontrivial {Sub} := by
  refine ⟨⟨⟨{E.gen_name(1)}, {E.gen_name(1)}_mem⟩, 1, ?_⟩⟩
  intro h
  exact {E.gen_name(1)}_ne_one (by simpa using congrArg Subtype.val h)

theorem normal_eq_bot_or_eq_top (N' : Subgroup {Sub})
    (hN : N'.Normal) :
    N' = ⊥ ∨ N' = ⊤ := by
  by_cases hbot : N' = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨n, hnN, p, hp⟩ := exists_moved_of_ne_bot N' hbot
  have htrans : ∀ c : Fin {N}, ∃ m ∈ N', m.1 0 = c :=
    fun c => normal_zero_witness N' hN hnN hp c
  have hcomm_le :
      ⁅(⊤ : Subgroup {Sub}), (⊤ : Subgroup {Sub})⁆ ≤ N' := by
    rw [Subgroup.commutator_le]
    intro g₁ _ g₂ _
    exact commutator_mem N' hN htrans g₁ g₂
  refine le_antisymm le_top ?_
  intro g _
  exact hcomm_le (top_le_commutator g)

/-- The layer is a simple group. -/
theorem simple_sub : IsSimpleGroup {Sub} :=
  {{ toNontrivial := nontrivial_sub
    eq_bot_or_eq_top_of_normal := normal_eq_bot_or_eq_top }}

end {E.tag}
end Sporadic
"""
    (E.dir / "Simplicity.lean").write_text(text)


def gen_statement(E):
    ORDER = E.cfg["order"]
    text = f"""{HEADER}import {E.mod}.Simplicity

/-!
# Statement layer for {E.tag}

* `Sporadic.card_{E.tag} : Nat.card Sporadic.{E.tag}.{E.tag}Subgroup =
  {ORDER}`
* `Sporadic.simple_{E.tag} :
  IsSimpleGroup Sporadic.{E.tag}.{E.tag}Subgroup`
-/

namespace Sporadic

/-- The order of the layer (words below, pinned automorphism bound
plus sign kill above). -/
theorem card_{E.tag} : Nat.card {E.tag}.{E.tag}Subgroup = {ORDER} :=
  {E.tag}.card_eq

/-- The layer is simple (Iwasawa-style argument, rank-3 orbital
transitivity). -/
theorem simple_{E.tag} : IsSimpleGroup {E.tag}.{E.tag}Subgroup :=
  {E.tag}.simple_sub

end Sporadic
"""
    (E.dir / "Statement.lean").write_text(text)


def gen_scripts(E):
    tag = E.tag
    if E.d["n"] >= 6:
        mods = ["Basic", "Words", "Graph", "Transitivity",
                "Transvections", "ChainGens", "ChainData", "ChainSift",
                "ChainCard", "Simplicity", "Statement"]
    else:
        mods = ["Basic", "Words", "Graph", "Transitivity",
                "Transvections", "Cardinality", "AutBound", "Sign",
                "Simplicity", "Statement"]
    builds = "\n".join(
        f"build_module {E.mod}.{m}" for m in mods)
    check = f"""#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

forbidden_pattern='(^|[^[:alnum:]_])(sorry|admit|native_decide|sorryAx|axiom|axioms)([^[:alnum:]_]|$)'
scan_sources() {{
  if command -v rg > /dev/null 2>&1; then
    rg -n --glob '*.lean' "$forbidden_pattern" \\
      FiniteSimpleGroups/Sporadic/Unitary/{tag}
  else
    grep -rn -E --include='*.lean' "$forbidden_pattern" \\
      FiniteSimpleGroups/Sporadic/Unitary/{tag}
  fi
}}
if scan_sources; then
  printf 'forbidden proof escape hatch found in {tag} Lean source\\n' >&2
  exit 1
else
  scan_status=$?
  if ((scan_status != 1)); then
    printf 'could not complete the {tag} proof-escape scan\\n' >&2
    exit "$scan_status"
  fi
fi

build_module() {{
  printf 'checking %s\\n' "$1"
  lake --quiet build "+$1"
}}

{builds}

printf 'auditing axioms\\n'
lake env lean scripts/{tag}AxiomAudit.lean

printf '{tag} generated modules verified\\n'
"""
    cpath = REPO / "scripts" / f"check_{tag.lower()}.sh"
    cpath.write_text(check)
    cpath.chmod(0o755)

    audit = f"""import {E.mod}.Statement
import Mathlib.Util.AssertNoSorry

open Lean Meta Elab Command

/--
Fail elaboration unless the named theorem depends only on the three standard
axioms allowed by this repository's verification policy.
-/
elab "assert_only_standard_axioms " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  for ax in axioms do
    unless ax == ``propext ||
        ax == ``Classical.choice ||
        ax == ``Quot.sound do
      throwError "{{n}} has disallowed axiom dependency: {{ax}}"

assert_only_standard_axioms Sporadic.card_{tag}
assert_only_standard_axioms Sporadic.simple_{tag}

#print axioms Sporadic.card_{tag}
#print axioms Sporadic.simple_{tag}
"""
    (REPO / "scripts" / f"{tag}AxiomAudit.lean").write_text(audit)




# ---------------------------------------------------------------------------
# Sims chain emitters (layer 6+: replaces AutBound/Sign)
# ---------------------------------------------------------------------------


def load_sims(n):
    import pickle
    with open(f"/tmp/u{n}2_sims2.pkl", "rb") as fh:
        return pickle.load(fh)


def gen_chain_gens(E, sims):
    """Deep strong generators as value tables with word certificates."""
    d = E.d
    N = E.N
    letters = {i: d["gens"][i] for i in range(len(d["gens"]))}
    parts = []
    names = {}
    for k in range(1, 5):
        base_ws = sims["union_words"][k]
        base_ps = sims["union_perms"][k]
        own = len(sims["union_perms"][k]) - len(sims["union_perms"][k + 1]) \
            if k < 4 else len(sims["union_perms"][k])
        for j in range(own):
            nm = f"sg{k}_{j}"
            w = base_ws[j]
            perm = base_ps[j]
            chk = eval_word(w, letters)
            assert chk == perm, (k, j)
            fwd = flat_perm_table(nm, list(perm), N)
            inv = flat_perm_table(nm + "Inv", list(pinv(perm)), N)
            wlit = E.wrap_word(w, "  [", "   ")
            parts.append(f"""{fwd}{inv}
set_option maxHeartbeats 409600000 in
-- Bijectivity of the flat table pair.
set_option maxRecDepth 1000000 in
private theorem {nm}_leftInv :
    ∀ x : Fin {N}, {nm}InvApp ({nm}App x) = x := by
  decide +kernel

set_option maxHeartbeats 409600000 in
set_option maxRecDepth 1000000 in
private theorem {nm}_rightInv :
    ∀ x : Fin {N}, {nm}App ({nm}InvApp x) = x := by
  decide +kernel

/-- Deep strong generator `{nm}` (level {k}). -/
def {nm} : {E.perm} :=
  ⟨{nm}App, {nm}InvApp, {nm}_leftInv, {nm}_rightInv⟩

theorem {nm}_apply (x : Fin {N}) : {nm} x = {nm}App x := rfl

def {nm}Word : Word :=
{wlit}

set_option maxHeartbeats 819200000 in
-- Boolean-fold word identity connecting the table to the subgroup.
set_option maxRecDepth 1000000 in
private theorem {nm}_swOk :
    SimsChain.permEqB {N} {nm} (Word.eval {nm}Word) = true := by
  decide +kernel

theorem {nm}_eq_word : {nm} = Word.eval {nm}Word :=
  SimsChain.permEqB_sound {nm}_swOk

theorem {nm}_mem : {nm} ∈ {E.tag}Subgroup := by
  rw [{nm}_eq_word]
  exact Word.eval_mem _
""")
            names.setdefault(k, []).append(nm)
    fix_certs = []
    for k in range(1, 5):
        for nm in names[k]:
            fixes = " ∧ ".join(
                f"{nm} ({b} : Fin {N}) = {b}"
                for b in sims["BASE"][:k])
            if k == 1:
                proof = "by decide"
            else:
                proof = "⟨" + ", ".join(["by decide"] * k) + "⟩"
            fix_certs.append(f"""
set_option maxRecDepth 1000000 in
theorem {nm}_fixes : {fixes} :=
  {proof}
""")
    text = f"""{HEADER}import {E.mod}.Transvections
import FiniteSimpleGroups.Sporadic.Unitary.SimsChain

/-!
# Deep strong generators of the {E.tag} stabilizer chain

Value tables, bijectivity and word certificates, and base-fixing
certificates for the strong generators below level 0.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
{"".join(parts)}{"".join(fix_certs)}
end {E.tag}
end Sporadic
"""
    (E.dir / "ChainGens.lean").write_text(text)
    return names


def gen_chain_data(E, sims, names):
    """Orbits, path tables and flat transversal tables.

    Every certificate is a Boolean fold over flat value tables; the
    permutation-level facts are derived once through
    `SimsChain.foldl_perm_apply`."""
    import pickle
    d = E.d
    N = E.N
    tv = pickle.load(open("/tmp/u" + str(d["n"]) + "2_tv.pkl", "rb"))
    parts = []
    gen_lists = {}
    app_lists = {}
    for k in range(5):
        lv = []
        for j in range(k, 5):
            lv += (E.gen_names() if j == 0 else names[j])
        gen_lists[k] = lv
        app_lists[k] = [
            ("e" + str(E.gen_names().index(nm) + 1) + "App")
            if nm in E.gen_names() else (nm + "App")
            for nm in lv]

    for k in range(5):
        O = sims["orbits"][k]
        olits = E.mask_finset("orbit" + str(k) + "Set", O)
        glist = ", ".join(gen_lists[k])
        ng = len(gen_lists[k])
        rows = []
        for x in range(N):
            pth = sims["paths"][k].get(x)
            if pth is None or not pth:
                continue
            toks = [str(gi) for gi in pth]
            rows.append("  | " + str(x) + " => [" + ", ".join(toks) + "]")
        rows.append("  | _ => []")
        pbody = chr(10).join(rows)

        sapp_arms = chr(10).join(
            "  | " + str(i) + " => " + app_lists[k][i] + " y"
            for i in range(ng)) + chr(10) + "  | _ => y"
        sapp_eq_arms = chr(10).join(
            "  | " + str(i) + " => rfl" for i in range(ng)) \
            + chr(10) + "  | n + " + str(ng) + " => rfl"

        tvtab = flat_rows_table("tv" + str(k), tv[k], N)
        tvinv = flat_rows_table("tv" + str(k) + "Inv",
                                [list(pinv(tuple(r))) for r in tv[k]], N)
        ps = max(2, N // 100)
        left = row_cert(E, "tv" + str(k) + "Left", ps, 819200000,
                        "Transversal table bijectivity (left)")
        right = row_cert(E, "tv" + str(k) + "Right", ps, 819200000,
                         "Transversal table bijectivity (right)")
        wordeq = row_cert(E, "tv" + str(k) + "Word", ps, 819200000,
                          "Transversal agrees with its path word")
        clos_blocks = []
        for i in range(ng):
            clos_blocks.append(
                "\n/-- Orbit-closure row for generator " + str(i)
                + ". -/\ndef clos" + str(k) + "_" + str(i)
                + "Row (z : Fin " + str(N) + ") : Bool :=\n  !inOrb"
                + str(k) + " z || inOrb" + str(k) + " ("
                + app_lists[k][i] + " z)\n"
                + row_cert(E, "clos" + str(k) + "_" + str(i), ps,
                           819200000, "Orbit closure certificate"))
        clos_cases = chr(10).join(
            "  · have h := clos" + str(k) + "_" + str(i)
            + "_all z\n"
            "    rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2\n"
            "    · rw [hz0] at h1\n"
            "      exact absurd h1 (by decide)\n"
            "    · exact h2"
            for i in range(ng))
        bars = " | ".join(["rfl"] * ng)

        parts.append(f"""
{olits}
/-- Boolean orbit membership for level {k}. -/
def inOrb{k} (z : Fin {N}) : Bool :=
  orbit{k}SetMask.testBit z.val

theorem mem_orbit{k} {{z : Fin {N}}} :
    z ∈ orbit{k}Set ↔ inOrb{k} z = true := by
  simp [orbit{k}Set, inOrb{k}]

/-- Strong generator list of level {k}. -/
def sList{k} : List {E.perm} :=
  [{glist}]

/-- Table dispatch for the level-{k} strong generators. -/
def sApp{k} (i : Nat) (y : Fin {N}) : Fin {N} :=
  match i with
{sapp_arms}

theorem sApp{k}_eq : ∀ (i : Nat) (y : Fin {N}),
    (sList{k}.getD i 1) y = sApp{k} i y := by
  intro i y
  match i with
{sapp_eq_arms}

/-- Transversal path table of level {k} (generator indices). -/
def pathTab{k} (x : Fin {N}) : List Nat :=
  match x.val with
{pbody}

/-- The level-{k} transversal as a word product. -/
def Tword{k} (x : Fin {N}) : {E.perm} :=
  (pathTab{k} x).foldl (fun p i => sList{k}.getD i 1 * p) 1

/-- The same word, folded on values. -/
def TwordApp{k} (z x : Fin {N}) : Fin {N} :=
  (pathTab{k} z).foldl (fun y i => sApp{k} i y) x

theorem Tword{k}_apply (z x : Fin {N}) :
    Tword{k} z x = TwordApp{k} z x := by
  have hfun : (fun (y : Fin {N}) (i : ℕ) => (sList{k}.getD i 1) y) =
      (fun y i => sApp{k} i y) := by
    funext y i
    exact sApp{k}_eq i y
  rw [Tword{k}, SimsChain.foldl_perm_apply, TwordApp{k}, hfun]
  rfl
{tvtab}
{tvinv}
/-- Row predicate: the flat tables are mutually inverse (left). -/
def tv{k}LeftRow (z : Fin {N}) : Bool :=
  (List.finRange {N}).all fun x => tv{k}InvApp z (tv{k}App z x) == x
{left}
/-- Row predicate: the flat tables are mutually inverse (right). -/
def tv{k}RightRow (z : Fin {N}) : Bool :=
  (List.finRange {N}).all fun x => tv{k}App z (tv{k}InvApp z x) == x
{right}
theorem tv{k}_left (z x : Fin {N}) : tv{k}InvApp z (tv{k}App z x) = x :=
  eq_of_beq (List.all_eq_true.mp (tv{k}Left_all z) x (List.mem_finRange x))

theorem tv{k}_right (z x : Fin {N}) : tv{k}App z (tv{k}InvApp z x) = x :=
  eq_of_beq (List.all_eq_true.mp (tv{k}Right_all z) x (List.mem_finRange x))

/-- The level-{k} transversal, from its flat table. -/
def T{k} (z : Fin {N}) : {E.perm} :=
  ⟨tv{k}App z, tv{k}InvApp z, tv{k}_left z, tv{k}_right z⟩

theorem T{k}_apply (z x : Fin {N}) : T{k} z x = tv{k}App z x := rfl

/-- Row predicate: the flat transversal agrees with its path word. -/
def tv{k}WordRow (z : Fin {N}) : Bool :=
  (List.finRange {N}).all fun x => tv{k}App z x == TwordApp{k} z x
{wordeq}
theorem T{k}_eq_word (z : Fin {N}) : T{k} z = Tword{k} z := by
  apply Equiv.ext
  intro x
  rw [T{k}_apply, Tword{k}_apply]
  exact eq_of_beq (List.all_eq_true.mp (tv{k}Word_all z) x
    (List.mem_finRange x))

set_option maxHeartbeats 819200000 in
set_option maxRecDepth 1000000 in
private theorem tv{k}_base_pt :
    ∀ x : Fin {N}, tv{k}App ({sims["BASE"][k]} : Fin {N}) x = x := by
  decide +kernel

theorem T{k}_base : T{k} ({sims["BASE"][k]} : Fin {N}) = 1 := by
  apply Equiv.ext
  intro x
  exact tv{k}_base_pt x

/-- Row predicate: the transversal reaches its orbit point. -/
def tv{k}MapsRow (z : Fin {N}) : Bool :=
  !inOrb{k} z || (tv{k}App z ({sims["BASE"][k]} : Fin {N}) == z)
{row_cert(E, "tv" + str(k) + "Maps", ps, 819200000,
          "Transversal reaches its orbit point")}
theorem T{k}_maps :
    ∀ x ∈ orbit{k}Set, T{k} x ({sims["BASE"][k]} : Fin {N}) = x := by
  intro x hx
  have h := tv{k}Maps_all x
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · rw [mem_orbit{k}.mp hx] at h1
    exact absurd h1 (by decide)
  · exact eq_of_beq h2
{"".join(clos_blocks)}
theorem orbit{k}_closed :
    ∀ s ∈ sList{k}, ∀ z ∈ orbit{k}Set, s z ∈ orbit{k}Set := by
  intro s hs z hz
  have hz0 := mem_orbit{k}.mp hz
  rw [mem_orbit{k}]
  simp only [sList{k}, List.mem_cons, List.not_mem_nil,
    or_false] at hs
  rcases hs with {bars}
{clos_cases}
""")
    text = f"""{HEADER}import {E.mod}.ChainGens

/-!
# Chain data for {E.tag}: orbits, paths, transversals

Level-by-level orbit finsets (as bitmasks), strong-generator lists with
their table dispatch, path tables, and the transversals as flat value
tables — each certified to agree with its path word, so membership in
the level subgroup follows from the word.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
set_option maxRecDepth 1000000
{"".join(parts)}
end {E.tag}
end Sporadic
"""
    (E.dir / "ChainData.lean").write_text(text)


def gen_chain_sift(E, sims, names):
    """Sift certificates in pure table form.

    For a Schreier element the identity `(T (s z))⁻¹ * s * T z = P` is
    checked in the equivalent product-free shape `s (T z x) = T (s z)
    (P x)`, so the kernel only ever walks flat value tables."""
    N = E.N
    gen_lists = {}
    for k in range(5):
        lv = []
        for j in range(k, 5):
            lv += (E.gen_names() if j == 0 else names[j])
        gen_lists[k] = lv
    app_of = {}
    for k in range(5):
        for idx, nm in enumerate(gen_lists[k]):
            if nm in E.gen_names():
                app_of[(k, idx)] = "e" + str(E.gen_names().index(nm) + 1) + "App"
            else:
                app_of[(k, idx)] = nm + "App"

    parts = []
    mega = []
    for k in range(5):
        ng = len(gen_lists[k])
        for si in range(ng):
            rows = []
            for (x, s_i, factors) in sims["sift_data"][k]:
                if s_i != si:
                    continue
                toks = ["(" + str(j) + ", " + str(y) + ")"
                        for j, y in factors]
                line = "  | " + str(x) + " => [" + ", ".join(toks) + "]"
                if len(line) <= 100:
                    rows.append(line)
                else:
                    rows.append(wrap_chain(toks, ",",
                                           "  | " + str(x) + " => [",
                                           "      ", tail="]"))
            rows.append("  | _ => []")
            parts.append("\nset_option maxRecDepth 1000000 in\n"
                         "/-- Sift factor table for level " + str(k)
                         + ", generator " + str(si) + ". -/\ndef siftFac"
                         + str(k) + "_" + str(si) + " (x : Fin " + str(N)
                         + ") : List (Nat × Nat) :=\n  match x.val with\n"
                         + chr(10).join(rows) + "\n")
            mega.append((k, si))

    disp = []
    for j in range(5):
        disp.append("  | " + str(j) + " => tv" + str(j) + "App y x")
    disp.append("  | _ => x")

    rowdefs = []
    certs = []
    for (k, si) in mega:
        app = app_of[(k, si)]
        rowdefs.append(
            "\n/-- Sift row predicate for level " + str(k)
            + ", generator " + str(si) + ". -/\ndef sift" + str(k)
            + "_" + str(si) + "Row (z : Fin " + str(N) + ") : Bool :=\n"
            "  !inOrb" + str(k) + " z ||\n    (List.finRange " + str(N)
            + ").all fun x =>\n      " + app + " (tv" + str(k)
            + "App z x) ==\n        tv" + str(k) + "App (" + app
            + " z) (facApp" + str(k) + "_" + str(si) + " z x)\n")
        rowdefs[-1] += row_cert(E, "sift" + str(k) + "_" + str(si),
                                max(2, N // 200), 819200000,
                                "Sift certificate (level " + str(k)
                                + ", generator " + str(si) + ")")

    facapps = []
    for (k, si) in mega:
        facapps.append(
            "\n/-- Factor-product application for level " + str(k)
            + ", generator " + str(si) + ". -/\ndef facApp" + str(k)
            + "_" + str(si) + " (z x : Fin " + str(N) + ") : Fin "
            + str(N) + " :=\n  facPerm" + str(k) + "_" + str(si)
            + " z x\n")

    facperms = []
    for (k, si) in mega:
        facperms.append(
            "\n/-- Factor product as a permutation (level " + str(k)
            + ", generator " + str(si) + "). -/\ndef facPerm" + str(k)
            + "_" + str(si) + " (z : Fin " + str(N) + ") : " + E.perm
            + " :=\n  siftProd (siftFac" + str(k) + "_" + str(si)
            + " z)\n")

    inorbs = []

    text = f"""{HEADER}import {E.mod}.ChainData

/-!
# Schreier sift certificates for the {E.tag} chain

Every Schreier element is checked in the product-free shape
`s (T z x) = T (s z) (P x)`, so each point costs a handful of flat
table lookups.
-/

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
set_option maxRecDepth 1000000
{"".join(inorbs)}
/-- Deep transversal by level index, as a permutation. -/
def anyT (j : Nat) (y : Nat) : {E.perm} :=
  let y' : Fin {N} := ⟨y % {N}, Nat.mod_lt _ (by norm_num)⟩
  match j with
  | 0 => T0 y'
  | 1 => T1 y'
  | 2 => T2 y'
  | 3 => T3 y'
  | 4 => T4 y'
  | _ => 1

/-- Product of a recorded factor list (outermost factor first). -/
def siftProd (l : List (Nat × Nat)) : {E.perm} :=
  l.foldr (fun jy p => anyT jy.1 jy.2 * p) 1

/-- Deep transversal application by level index. -/
def anyTApp (j : Nat) (y : Nat) (x : Fin {N}) : Fin {N} :=
  let y' : Fin {N} := ⟨y % {N}, Nat.mod_lt _ (by norm_num)⟩
  match j with
{chr(10).join(disp).replace("tv" + "0App y x", "tv0App y' x").replace("tv1App y x", "tv1App y' x").replace("tv2App y x", "tv2App y' x").replace("tv3App y x", "tv3App y' x").replace("tv4App y x", "tv4App y' x")}
{"".join(parts)}{"".join(facperms)}{"".join(facapps)}{"".join(rowdefs)}
end {E.tag}
end Sporadic
"""
    (E.dir / "ChainSift.lean").write_text(text)
    return mega
    return mega


def gen_chain_card(E, sims, names):
    """Chain assembly: Sims lemma per level, orbit-stabilizer
    induction, exact cardinality."""
    N = E.N
    ORDER = E.cfg["order"]
    BASE = sims["BASE"]
    sizes = [len(sims["orbits"][k]) for k in range(5)]
    gen_lists = {}
    for k in range(5):
        lv = []
        for j in range(k, 5):
            lv += (E.gen_names() if j == 0 else names[j])
        gen_lists[k] = lv
    Knm = ["K0", "K1", "K2", "K3", "K4", f"(⊥ : Subgroup {E.perm})"]

    parts = []
    for k in range(5):
        gset = ", ".join(gen_lists[k])
        parts.append(f"""
/-- The level-{k} chain subgroup. -/
def K{k} : Subgroup {E.perm} :=
  Subgroup.closure ({{{gset}}} : Set {E.perm})
""")
    for k in range(4):
        cases = chr(10).join(
            "  · exact Subgroup.subset_closure (by simp)"
            for _ in gen_lists[k + 1])
        bars = " | ".join(["rfl"] * len(gen_lists[k + 1]))
        parts.append(f"""
theorem K{k + 1}_le_K{k} : K{k + 1} ≤ K{k} := by
  rw [K{k + 1}, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with {bars}
{cases}
""")
    for k in range(5):
        cases = chr(10).join(
            "  · exact Subgroup.subset_closure (by simp)"
            for _ in gen_lists[k])
        bars = " | ".join(["rfl"] * len(gen_lists[k]))
        parts.append(f"""
theorem sList{k}_mem : ∀ g ∈ sList{k}, g ∈ K{k} := by
  intro g hg
  simp only [sList{k}, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with {bars}
{cases}

theorem T{k}_memK : ∀ x, T{k} x ∈ K{k} := by
  intro x
  rw [T{k}_eq_word, Tword{k}]
  exact SimsChain.foldl_getD_mem K{k} sList{k} sList{k}_mem
    (pathTab{k} x) 1 K{k}.one_mem
""")
    # anyT membership per level (k = 0..3)
    for k in range(4):
        arms = []
        for j in range(k + 1, 5):
            comp = " |>.trans ".join(
                [f"K{jj + 1}_le_K{jj}" for jj in range(j - 1, k, -1)])
            if j == k + 1:
                arms.append(f"  · exact T{j}_memK _")
            else:
                les = ""
                cur = f"T{j}_memK _"
                for jj in range(j - 1, k, -1):
                    cur = f"K{jj + 1}_le_K{jj} ({cur})"
                arms.append(f"  · exact {cur}")
        parts.append(f"""
private theorem anyT_mem{k} :
    ∀ j y, {k + 1} ≤ j → j ≤ 4 → anyT j y ∈ K{k + 1} := by
  intro j y h1 h2
  interval_cases j
{chr(10).join(arms)}
""")
        parts.append(f"""
private theorem siftProd_mem{k} (l : List (Nat × Nat))
    (hl : ∀ p ∈ l, {k + 1} ≤ p.1 ∧ p.1 ≤ 4) :
    siftProd l ∈ K{k + 1} := by
  induction l with
  | nil =>
      simp only [siftProd, List.foldr_nil]
      exact K{k + 1}.one_mem
  | cons a rest ih =>
      have ha := anyT_mem{k} a.1 a.2 (hl a (by simp)).1
        (hl a (by simp)).2
      have hr := ih (fun q hq => hl q (List.mem_cons_of_mem a hq))
      simp only [siftProd, List.foldr_cons] at hr ⊢
      exact K{k + 1}.mul_mem ha hr
""")
    # level 4: factors are empty
    ng4 = len(gen_lists[4])
    empty4 = chr(10).join(f"""
set_option maxRecDepth 1000000 in
private theorem fac4_{i}_empty : ∀ z : Fin {N}, siftFac4_{i} z = [] := by
  decide
""" for i in range(ng4))
    parts.append(empty4)

    # facLevels + sift_sound per level/generator
    for k in range(5):
        ng = len(gen_lists[k])
        for i in range(ng):
            nm = gen_lists[k][i]
            if k < 4:
                parts.append(f"""
set_option maxRecDepth 1000000 in
private theorem facLv{k}_{i} :
    ∀ z : Fin {N}, ∀ p ∈ siftFac{k}_{i} z,
      {k + 1} ≤ p.1 ∧ p.1 ≤ 4 := by
  decide
""")
                prodmem = (f"siftProd_mem{k} _ (facLv{k}_{i} z)")
            else:
                prodmem = None
            appnm = ("e" + str(E.gen_names().index(nm) + 1) + "App"
                     if nm in E.gen_names() else nm + "App")
            if k < 4:
                memline = ("  exact siftProd_mem" + str(k)
                           + " _ (facLv" + str(k) + "_" + str(i) + " z)")
            else:
                memline = ("  rw [facPerm4_" + str(i) + ", fac4_"
                           + str(i) + "_empty z]\n"
                           "  exact Subgroup.mem_bot.mpr rfl")
            parts.append(f"""
private theorem siftPt{k}_{i} :
    ∀ z : Fin {N}, inOrb{k} z = true → ∀ x : Fin {N},
      {appnm} (tv{k}App z x) =
        tv{k}App ({appnm} z) (facApp{k}_{i} z x) := by
  intro z hz x
  have h := sift{k}_{i}_all z
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · rw [hz] at h1
    exact absurd h1 (by decide)
  · exact eq_of_beq (List.all_eq_true.mp h2 x (List.mem_finRange x))

private theorem sift_sound{k}_{i} :
    ∀ z ∈ orbit{k}Set,
      (T{k} (({nm} : {E.perm}) z))⁻¹ * {nm} * T{k} z ∈ {Knm[k + 1]} := by
  intro z hz
  have hz0 := mem_orbit{k}.mp hz
  have heq : (T{k} (({nm} : {E.perm}) z))⁻¹ * {nm} * T{k} z =
      facPerm{k}_{i} z := by
    apply Equiv.ext
    intro x
    have hp := siftPt{k}_{i} z hz0 x
    change (T{k} (({nm} : {E.perm}) z))⁻¹
      (({nm} : {E.perm}) (T{k} z x)) = facApp{k}_{i} z x
    change tv{k}InvApp ({appnm} z) ({appnm} (tv{k}App z x)) =
      facApp{k}_{i} z x
    rw [hp]
    exact tv{k}_left _ _
  rw [heq]
{memline}
""")

    # hO / hSch / fixes / stabilizer bridge / card per level
    for k in range(4, -1, -1):
        glist = gen_lists[k]
        ng = len(glist)
        gsetlit = "{" + ", ".join(glist) + "}"
        bars = " | ".join(["rfl"] * ng)
        ho_cases = chr(10).join(
            f"  · exact orbit{k}_closed {glist[i]}"
            f" (by simp [sList{k}]) z hz"
            for i in range(ng))
        sch_cases = chr(10).join(
            f"  · exact sift_sound{k}_{i} z hz"
            for i in range(ng))
        parts.append(f"""
private theorem hO{k} :
    ∀ s ∈ ({gsetlit} : Set {E.perm}), ∀ z ∈ orbit{k}Set,
      s • z ∈ orbit{k}Set := by
  intro s hs z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  simp only [Equiv.Perm.smul_def]
  rcases hs with {bars}
{ho_cases}

private theorem hSch{k} :
    ∀ s ∈ ({gsetlit} : Set {E.perm}), ∀ z ∈ orbit{k}Set,
      (T{k} (s • z))⁻¹ * s * T{k} z ∈ {Knm[k + 1]} := by
  intro s hs z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  simp only [Equiv.Perm.smul_def]
  rcases hs with {bars}
{sch_cases}
""")
    # fixes of K_{k+1} members at b_k
    for k in range(4):
        glist = gen_lists[k + 1]
        bars = " | ".join(["rfl"] * len(glist))
        gen_fix = chr(10).join(
            f"    · exact {nm}_fixes.{'1' if k == 0 else ''}"
            if False else
            f"    · exact fixpick_{k}_{i}"
            for i, nm in enumerate(glist))
        # per-gen fix extraction lemmas
        for i, nm in enumerate(glist):
            # nm has level j >= k+1 so its fixes cover BASE[:j] ∋ BASE[k]
            j = None
            for jj in range(1, 5):
                if nm in names[jj]:
                    j = jj
            proj = ""
            if j == 1:
                access = f"{nm}_fixes" if k == 0 else None
            # generic: fixes is a k-fold conjunction over BASE[:j];
            # component index k (0-based) needs .1/.2 chains
            chainproj = "".join([".2"] * k) + (".1" if k < j - 1 else "")
            parts.append(f"""
private theorem fixpick_{k}_{i} :
    ({nm} : {E.perm}) ({BASE[k]} : Fin {N}) = {BASE[k]} :=
  {nm}_fixes{chainproj}
""")
        parts.append(f"""
private theorem K{k + 1}_fix_b{k} :
    ∀ g ∈ K{k + 1}, (g : {E.perm}) ({BASE[k]} : Fin {N}) = {BASE[k]} := by
  intro g hg
  refine Subgroup.closure_induction
    (p := fun x _ => (x : {E.perm}) ({BASE[k]} : Fin {N}) = {BASE[k]})
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with {bars}
{gen_fix}
  · rfl
  · intro x y _ _ hx hy
    simp [Equiv.Perm.mul_apply, hy, hx]
  · intro x _ hx
    have := congrArg (x⁻¹ : {E.perm}) hx
    simpa using this.symm
""")
    bars_all = " | ".join(["rfl"] * len(gen_lists[0]))
    cases_mem_all = chr(10).join(
        "    \u00b7 exact " + gm + "_mem" for gm in gen_lists[0])
    bars_letters = " | ".join(["rfl"] * E.ngens)
    cases_sub_letters = chr(10).join(
        "    \u00b7 exact Subgroup.subset_closure (by simp)"
        for _ in range(E.ngens))

    # orbit equality, stabilizer bridge, card chain
    for k in range(5):
        parts.append(f"""
/-- The subgroup type of level {k}. -/
abbrev K{k}T : Type := K{k}

noncomputable instance : Fintype K{k}T := by
  classical
  infer_instance

theorem orbit_eq{k} :
    MulAction.orbit K{k}T ({BASE[k]} : Fin {N}) = ↑orbit{k}Set := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have h := SimsChain.smul_mem_orbitSet (K := {Knm[k + 1]})
      hO{k} hSch{k} g.2 (z := ({BASE[k]} : Fin {N})) (by decide)
    simpa [Subgroup.smul_def] using h
  · intro hx
    refine ⟨⟨T{k} x, T{k}_memK x⟩, ?_⟩
    have := T{k}_maps x (Finset.mem_coe.mp hx)
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using this

theorem orbit_ncard{k} :
    (MulAction.orbit K{k}T ({BASE[k]} : Fin {N})).ncard =
      {sizes[k]} := by
  rw [orbit_eq{k}, Set.ncard_coe_finset]
  decide
""")
    for k in range(4):
        parts.append(f"""
/-- The stabilizer at level {k} is the next chain subgroup. -/
noncomputable def stabEquiv{k} :
    MulAction.stabilizer K{k}T ({BASE[k]} : Fin {N}) ≃ K{k + 1}T where
  toFun g :=
    ⟨g.1.1, SimsChain.mem_of_fixes_base (K := K{k + 1})
      hO{k} hSch{k} (by decide) T{k}_base g.1.2
      (by
        have := MulAction.mem_stabilizer_iff.mp g.2
        simpa [Subgroup.smul_def] using this)⟩
  invFun g :=
    ⟨⟨g.1, K{k + 1}_le_K{k} g.2⟩, by
      rw [MulAction.mem_stabilizer_iff]
      have := K{k + 1}_fix_b{k} g.1 g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using this⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv g := by
    apply Subtype.ext
    rfl

theorem card_level{k} :
    Nat.card K{k}T = {sizes[k]} * Nat.card K{k + 1}T := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group K{k}T
      ({BASE[k]} : Fin {N})]
  rw [Set.fintypeCard_eq_ncard, orbit_ncard{k}]
  rw [← Nat.card_eq_fintype_card
    (α := MulAction.stabilizer K{k}T ({BASE[k]} : Fin {N}))]
  rw [Nat.card_congr stabEquiv{k}]
""")
    # level 4: stabilizer trivial
    parts.append(f"""
/-- The level-4 stabilizer is trivial. -/
theorem stab4_card :
    Nat.card
      (MulAction.stabilizer K4T ({BASE[4]} : Fin {N})) = 1 := by
  classical
  rw [Nat.card_eq_one_iff_unique.symm] at *
  · sorry
""")
    parts.pop()  # replace the sorry approach with a subsingleton one
    parts.append(f"""
theorem stab4_subsingleton :
    ∀ g h : MulAction.stabilizer K4T ({BASE[4]} : Fin {N}), g = h := by
  intro g h
  have hg := SimsChain.mem_of_fixes_base
    (K := (⊥ : Subgroup {E.perm})) hO4 hSch4 (by decide) T4_base
    g.1.2 (by
      have := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def] using this)
  have hh := SimsChain.mem_of_fixes_base
    (K := (⊥ : Subgroup {E.perm})) hO4 hSch4 (by decide) T4_base
    h.1.2 (by
      have := MulAction.mem_stabilizer_iff.mp h.2
      simpa [Subgroup.smul_def] using this)
  rw [Subgroup.mem_bot] at hg hh
  apply Subtype.ext
  apply Subtype.ext
  rw [hg, hh]

theorem card_level4 : Nat.card K4T = {sizes[4]} := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group K4T
      ({BASE[4]} : Fin {N})]
  rw [Set.fintypeCard_eq_ncard, orbit_ncard4]
  have h1 : Fintype.card
      (MulAction.stabilizer K4T ({BASE[4]} : Fin {N})) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, by
      rw [MulAction.mem_stabilizer_iff]
      rfl⟩, fun g => (stab4_subsingleton g _)⟩
  rw [h1]

/-- The chain closure is the full subgroup. -/
theorem K0_eq : K0 = {E.tag}Subgroup := by
  apply le_antisymm
  · rw [K0, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with {bars_all}
{cases_mem_all}
  · rw [{E.tag}Subgroup, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with {bars_letters}
{cases_sub_letters}

/-- The certified cardinality of the layer. -/
theorem card_eq : Nat.card {E.tag}Subgroup = {ORDER} := by
  have h : Nat.card K0T = {ORDER} := by
    rw [card_level0, card_level1, card_level2, card_level3,
      card_level4]
  rw [← K0_eq]
  exact h
""")

    text = f"""{HEADER}import {E.mod}.ChainSift
import Mathlib.Tactic.IntervalCases

/-!
# The certified chain cardinality of {E.tag}

Level subgroups, transversal membership, sift soundness, and the
orbit-stabilizer induction:
`|{E.tag}| = {" * ".join(str(x) for x in sizes)} = {ORDER}`.
-/

set_option maxRecDepth 1000000

namespace Sporadic
namespace {E.tag}

set_option Elab.async false
{"".join(parts)}
end {E.tag}
end Sporadic
"""
    (E.dir / "ChainCard.lean").write_text(text)


def main():
    n = int(sys.argv[1])
    d = build_data(n)
    if "--data-only" in sys.argv:
        return
    E = Emit(d)
    E.dir.mkdir(parents=True, exist_ok=True)
    gen_basic(E)
    gen_words(E)
    gen_graph(E)
    gen_transitivity(E)
    gen_transvections(E)
    if n >= 6:
        sims = load_sims(n)
        names = gen_chain_gens(E, sims)
        gen_chain_data(E, sims, names)
        gen_chain_sift(E, sims, names)
        gen_chain_card(E, sims, names)
        print(f"wrote chain modules (gens/data/sift/card) for {E.tag}")
    else:
        gen_cardinality(E)
        gen_autbound(E)
        gen_sign(E)
    gen_simplicity(E)
    gen_statement(E)
    gen_scripts(E)
    print(f"wrote all {E.tag} modules under {E.dir}")


if __name__ == "__main__":
    main()

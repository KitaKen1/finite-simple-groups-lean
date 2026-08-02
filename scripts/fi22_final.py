#!/usr/bin/env python3
"""Assemble and verify the full Fi22: graph, group, order, generators.

Uses the verified double cover from fi22_cover.py (/tmp/fi22_cover.pkl).
Point labels: 0 = *, 1..693 = O1 (isotropic points), 694 + 2*F + eps
for the two lifts of fiber F (0 <= F < 1408).

* full srg(3510, 693, 180, 126) verification;
* transposition permutations via the Fischer line map (complete rows,
  unique third points);
* |<transpositions>| = 64561751654400 by Schreier-Sims;
* a generating pair of order-13 elements for the Sylow endgame.
"""

import pickle
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import bsgs_order, pinv, pmul  # noqa: E402
from explore_fi22 import (  # noqa: E402
    FI22_ORDER, find_u43_multi, orbits_of, popcount, power_to_order,
    random_word, set_orbit_transversal, u62_gens_on_iso)

SEED = 20260801
N = 3510


def main():
    iso, gens = u62_gens_on_iso()
    hits = find_u43_multi(gens, want=1, max_pairs=200)
    sub, s0 = hits[0]
    sets, index, trans, _ = set_orbit_transversal(s0, gens, 693)
    assert len(sets) == 1408
    cov = pickle.load(open("/tmp/fi22_cover.pkl", "rb"))["cov"]

    from explore_unitary import herm
    masks = [0] * N
    for i in range(693):
        masks[0] |= 1 << (1 + i)
        masks[1 + i] |= 1
    for i in range(693):
        vi = iso[i]
        for j in range(i + 1, 693):
            if herm(vi, iso[j]) == 0:
                masks[1 + i] |= 1 << (1 + j)
                masks[1 + j] |= 1 << (1 + i)
    for F in range(1408):
        for eps in (0, 1):
            g = 694 + 2 * F + eps
            for x in sets[F]:
                masks[1 + x] |= 1 << g
                masks[g] |= 1 << (1 + x)
    for a in range(2816):
        m = cov[a]
        ga = 694 + a
        while m:
            low = m & -m
            b = low.bit_length() - 1
            m ^= low
            if b > a:
                masks[ga] |= 1 << (694 + b)
                masks[694 + b] |= 1 << ga
    print("full graph assembled")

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
    print("srg(3510, 693, 180, 126) FULLY VERIFIED")

    def conj_of(p):
        mp = masks[p]
        out = [0] * N
        for s in range(N):
            if s == p or mp >> s & 1:
                out[s] = s
                continue
            common = masks[s] & mp
            t_found = None
            for t in range(N):
                if t == s or t == p:
                    continue
                if masks[t] & common == common:
                    assert t_found is None, (p, s, t_found, t)
                    t_found = t
            assert t_found is not None, (p, s)
            out[s] = t_found
        q = tuple(out)
        assert pmul(q, q) == tuple(range(N))
        return q

    candidates = [1, 694, 900, 1800, 2700, 3300, 350, 2000, 42, 1234]
    fi_gens = []
    used = []
    val = 0
    for p in candidates:
        fi_gens.append(conj_of(p))
        used.append(p)
        print(f"  transposition at point {p} built")
        if len(fi_gens) < 3:
            continue
        o = bsgs_order(fi_gens, N, base_hint=(0, 1, 2), rounds=260)
        val = o[0] if isinstance(o, tuple) else o
        print(f"  |<{used}>| = {val}")
        if val == FI22_ORDER:
            break
    assert val == FI22_ORDER, val
    print(f"Fi22 CONFIRMED: order {val} = 2^17 3^9 5^2 7 11 13")

    rng = random.Random(SEED + 2)
    x13 = None
    while x13 is None:
        x13 = power_to_order(random_word(fi_gens, rng, 6, 16), 13)
    found = False
    for _ in range(200):
        c = random_word(fi_gens, rng, 4, 12)
        y13 = pmul(pmul(pinv(c), x13), c)
        o = bsgs_order([x13, y13], N, base_hint=(0, 1, 2), rounds=260)
        val = o[0] if isinstance(o, tuple) else o
        if val == FI22_ORDER:
            print("two order-13 generators found (conjugate pair)")
            found = True
            pickle.dump(
                {"x13": x13, "y13": y13, "masks": masks},
                open("/tmp/fi22_group.pkl", "wb"))
            break
    assert found, "no order-13 generating pair in 200 trials"
    print("group data saved to /tmp/fi22_group.pkl")
    print("fi22_final: ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Prototype the Sims-verification chain data for U6(2).

Loads the cached U62 snapshot and develops, per level k:
  * short-word strong generators S_k (state-corrected random words for
    k <= 2, shallow products corrected by orbit transversals below);
  * greedy pruning (keep the chain product exact);
  * BFS path transversals over the S_k Schreier graph (paths of
    generator indices);
  * Schreier sift data: for every (x in O_k, s in S_k) the peeled
    decomposition of t_x s t_{sx}^{-1} through the deeper transversals,
    ending at the identity.

Validates everything numerically and reports certificate-size
estimates.  Deterministic (seed 20260731).
"""

import pickle
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from build_unitary_layer import (  # noqa: E402
    pmul, pinv, simplify, inv_word, eval_word, bfs_state_words)

N = 693
ORDER = 9196830720

snap = pickle.load(open("/tmp/u62_data.pkl", "rb"))
gens = [tuple(g) for g in snap["gens"]]
letters = {i: gens[i] for i in range(len(gens))}
ident = tuple(range(N))

BASE = [0, 15, 3, 1, 45]
TARGET_ORBITS = [693, 180, 384, 32, 6]  # from the certified chain


def orbit_of(pt, perms):
    orb = {pt}
    queue = [pt]
    for x in queue:
        for g in perms:
            y = g[x]
            if y not in orb:
                orb.add(y)
                queue.append(y)
    return orb


def chain_product(perms, base):
    """Product of orbit sizes along `base` using Schreier stabilizer
    propagation (perms only, capped generator growth)."""
    from explore_co3 import bsgs_order
    o = bsgs_order([list(p) for p in perms], N, base_hint=tuple(base),
                   rounds=700)
    return o[0] if isinstance(o, tuple) else o


rng = random.Random(20260731)


def random_word(lo=14, hi=26):
    w = [rng.randrange(len(gens)) for _ in range(rng.randrange(lo, hi))]
    return simplify(w)


# ---------------------------------------------------------------------------
# Level generators: S_0 = letters; S_k for k >= 1 by state correction
# ---------------------------------------------------------------------------

print("building state tables for prefixes...")
st1 = bfs_state_words(letters, [BASE[0]], N)
st2 = bfs_state_words(letters, [BASE[0], BASE[1]], N)
st3 = bfs_state_words(letters, [BASE[0], BASE[1], BASE[2]], N)
print(f"state tables: {len(st1)}/{len(st2)}/{len(st3)}")

state_tabs = {1: st1, 2: st2, 3: st3}

level_words = {0: [[i] for i in range(len(gens))]}
level_perms = {0: gens[:]}

def stab_target(k):
    p = 1
    for t in TARGET_ORBITS[k:]:
        p *= t
    return p


for k in (1, 2, 3):
    # random words corrected to fix BASE[:k]
    found_w = []
    found_p = []
    seen = set()
    tries = 0
    while True:
        tries += 1
        if k <= 3:
            u_w = random_word()
            u_p = eval_word(u_w, letters)
            if u_p is None:
                continue
            stt = tuple(u_p[b] for b in BASE[:k])
            v_w = state_tabs[k].get(stt)
            if v_w is None:
                continue
            w = simplify(u_w + inv_word(v_w))
            p = eval_word(w, letters)
            p = p if p else ident
        if p == ident or p in seen:
            continue
        assert all(p[b] == b for b in BASE[:k])
        seen.add(p)
        found_w.append(w)
        found_p.append(p)
        if len(found_p) >= 3 and len(found_p) % 2 == 1:
            if chain_product(found_p, BASE[k:]) == stab_target(k):
                break
        if len(found_p) > 30:
            raise AssertionError(("level gen search stalled", k))
    # greedy prune
    i = 0
    while i < len(found_p) and len(found_p) > 2:
        trial = found_p[:i] + found_p[i + 1:]
        if chain_product(trial, BASE[k:]) == stab_target(k):
            found_p.pop(i)
            found_w.pop(i)
        else:
            i += 1
    level_words[k] = found_w
    level_perms[k] = found_p
    print(f"level {k}: {len(found_p)} gens, word lengths "
          f"{[len(w) for w in found_w]}, tries {tries}")

# level 4: products of level-3 gens corrected by the level-3 transversal
orb3 = sorted(orbit_of(BASE[3], level_perms[3]))
assert len(orb3) == TARGET_ORBITS[3], (len(orb3), TARGET_ORBITS[3])
# BFS transversal over orb3 with level-3 gens (paths of gen indices)
def path_transversal(pt, perms):
    paths = {pt: []}
    queue = [pt]
    for x in queue:
        for gi, g in enumerate(perms):
            y = g[x]
            if y not in paths:
                paths[y] = paths[x] + [gi]
                queue.append(y)
    return paths

paths3 = path_transversal(BASE[3], level_perms[3])

def eval_path(path, perms):
    p = ident
    for gi in path:
        p = pmul(p, perms[gi])
    return p

found_w, found_p = [], []
seen = set()
tries = 0
while True:
    tries += 1
    idxs = [rng.randrange(len(level_perms[3]))
            for _ in range(rng.randrange(2, 5))]
    u_p = ident
    u_w = []
    for gi in idxs:
        u_p = pmul(u_p, level_perms[3][gi])
        u_w = u_w + level_words[3][gi]
    x = u_p[BASE[3]]
    tpath = paths3.get(x)
    if tpath is None:
        continue
    t_p = eval_path(tpath, level_perms[3])
    t_w = []
    for gi in tpath:
        t_w = t_w + level_words[3][gi]
    w = simplify(u_w + inv_word(t_w))
    p = pmul(u_p, pinv(t_p))
    if p == ident or p in seen:
        continue
    assert all(p[b] == b for b in BASE[:4])
    seen.add(p)
    found_w.append(w)
    found_p.append(p)
    if len(found_p) >= 2:
        if chain_product(found_p, BASE[4:]) == stab_target(4):
            break
    if len(found_p) > 30:
        raise AssertionError("level 4 stalled")
i = 0
while i < len(found_p) and len(found_p) > 1:
    trial = found_p[:i] + found_p[i + 1:]
    if chain_product(trial, BASE[4:]) == stab_target(4):
        found_p.pop(i)
        found_w.pop(i)
    else:
        i += 1
level_words[4] = found_w
level_perms[4] = found_p
print(f"level 4: {len(found_p)} gens, word lengths "
      f"{[len(w) for w in found_w]}, tries {tries}")

# ---------------------------------------------------------------------------
# Path transversals for every level + sift data
# ---------------------------------------------------------------------------

orbits = {}
paths = {}
for k in range(5):
    orbits[k] = sorted(orbit_of(BASE[k], level_perms[k]))
    assert len(orbits[k]) == TARGET_ORBITS[k], (k, len(orbits[k]))
    paths[k] = path_transversal(BASE[k], level_perms[k])
    md = max(len(p) for p in paths[k].values())
    print(f"level {k}: orbit {len(orbits[k])}, max path depth {md}")


def sift_element(p, k):
    """Peel p (fixing BASE[:k]) through levels k.. -> list of
    (level, orbit point) transversal factors; returns None if stuck."""
    factors = []
    cur = p
    for j in range(k, 5):
        x = cur[BASE[j]]
        if x == BASE[j]:
            continue
        tp = paths[j].get(x)
        if tp is None:
            return None
        t = eval_path(tp, level_perms[j])
        cur = pmul(cur, pinv(t))
        factors.append((j, x))
    return (factors, cur)


total_certs = 0
total_apps = 0
bad = 0
for k in range(5):
    for x in orbits[k]:
        tx = eval_path(paths[k][x], level_perms[k])
        for si, s in enumerate(level_perms[k]):
            y = s[x]
            ty = eval_path(paths[k][y], level_perms[k])
            sigma = pmul(pmul(tx, s), pinv(ty))
            assert all(sigma[b] == b for b in BASE[:k + 1])
            res = sift_element(sigma, k + 1)
            if res is None:
                bad += 1
                continue
            factors, cur = res
            assert cur == ident, "sift residue nonzero"
            total_certs += 1
            # apps per point: |t_x path| + 1 + |t_y path| + sum factor paths
            apps = len(paths[k][x]) + 1 + len(paths[k][y]) + \
                sum(len(paths[j][xx]) for j, xx in factors)
            total_apps += apps * N
print(f"sift certs: {total_certs} (bad {bad}), "
      f"total point-apps ~{total_apps/1e9:.2f}e9")
print("chain product:", 693 * 180 * 384 * 32 * 6, "== ORDER?",
      693 * 180 * 384 * 32 * 6 == ORDER)

with open("/tmp/u62_sims.pkl", "wb") as fh:
    pickle.dump(dict(BASE=BASE, level_words=level_words,
                     level_perms=level_perms, orbits=orbits,
                     paths=paths), fh)
print("sims snapshot saved")

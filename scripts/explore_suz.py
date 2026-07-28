#!/usr/bin/env python3
"""Bootstrap the Suzuki graph on 1782 points from the verified G2(4) data.

Vertex model: 0 = infinity, 1..416 = the 416-point orbit (shifted by
one), 417..1781 = the 1365 long-root subgroups (mask-sorted family
order, shifted by 417).

Expected structure (srg(1782, 416, 100, 96), Aut = Suz.2):
  * infinity ~ every 416-part vertex;
  * within the 416-part: the verified srg(416, 100, 36, 20);
  * a 416-part vertex u ~ a family vertex j iff u lies in the 96-point
    union of j (this gives mu(inf, j) = 96);
  * family adjacency j ~ j' determined by a numerical rule to be
    discovered (intersection profile of the unions).

G2(4) acts fixing infinity: on the 416-part by the verified
permutations, on the family part by the famTab index actions.  A
mover completing the graph to Suz is searched with the same
backtracking isomorphism machinery used for the G2(4) mover.
"""

import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import pmul, pinv  # noqa: E402

SEED = 20260728
N416 = 416
NF = 1365
NS = 1 + N416 + NF
SCRATCH = Path(__file__).resolve().parent.parent / "suz_scratch"


def load_family():
    from g24_roots import construct_family
    (named, gadj, cls, fix_lists, triples_idx, act_tables,
     ghat, ghat3, tri_tables) = construct_family()
    raw = []
    for tri in triples_idx:
        u = set()
        for i in tri:
            u |= set(fix_lists[i])
        raw.append(sorted(u))
    order = sorted(range(NF), key=lambda j: sum(1 << v for v in raw[j]))
    rank = [0] * NF
    for r, j in enumerate(order):
        rank[j] = r
    unions = [raw[j] for j in order]
    tabs = {}
    for nm in ("g24a", "g24b", "g24c", "g24d", "g24e"):
        old = tri_tables[nm]
        tabs[nm] = [rank[old[order[r]]] for r in range(NF)]
    return named, gadj, unions, tabs, ghat, rank, order, tri_tables


def main():
    random.seed(SEED)
    named, gadj, unions, tabs, ghat, rank, order, tri_tables = \
        load_family()
    usets = [frozenset(u) for u in unions]
    print("family loaded; sample union size", len(unions[0]))

    # family-family intersection profile
    prof = {}
    for _ in range(4000):
        j = random.randrange(NF)
        k = random.randrange(NF)
        if j == k:
            continue
        c = len(usets[j] & usets[k])
        prof[c] = prof.get(c, 0) + 1
    print("union intersection profile (sampled):", dict(sorted(prof.items())))

    # degree accounting: family vertex j needs 416 neighbours total:
    # 96 in the 416-part; so 320 family neighbours per family vertex.
    # Adjacent pair (inf, u): lambda = 100 = neighbours of u in 416-part
    # (the srg-416).  Check u's degree: 1 (inf) + 100 (416-part) needs
    # 315 family neighbours: u ~ j iff u in union j; count per u:
    cnt = [0] * N416
    for j, s in enumerate(usets):
        for v in s:
            cnt[v] += 1
    print("point-in-union counts:", sorted(set(cnt)))

    # candidate family adjacency: the intersection sizes split; find
    # the value c* with per-j count 320
    from collections import Counter
    j0 = random.randrange(NF)
    ccount = Counter(len(usets[j0] & usets[k]) for k in range(NF)
                     if k != j0)
    print("j0 intersection counts:", dict(sorted(ccount.items())))

    SCRATCH.mkdir(exist_ok=True)
    json.dump({"profile": {str(k): v for k, v in prof.items()},
               "cnt": sorted(set(cnt)),
               "j0": {str(k): v for k, v in ccount.items()}},
              open(SCRATCH / "suz_probe.json", "w"))
    print("PROBE OK")


if __name__ == "__main__":
    main()

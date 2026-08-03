"""Turn the layered He chain into the certificate data the Lean emitter needs.

Mirror of co2_chain_data.py, with the rank-3 gamma block replaced by the
rank-5 suborbit block: Stab(BASE[0]) has four nontrivial suborbits of
sizes 136, 136, 425, 1360, and the J1-style simplicity argument needs a
BFS path (over the level-1 strong generators) to every point of each.

Reads /tmp/he_layered.pkl, writes /tmp/he_build.pkl.
"""

import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402

N = 2058
ORDER = 4030387200
SUBORBIT_SIZES = [136, 136, 425, 1360]
IDENT = tuple(range(N))


def bfs_paths(pt, gens):
    tr = {pt: IDENT}
    path = {pt: []}
    frontier = [pt]
    while frontier:
        nxt = []
        for x in frontier:
            for gi, g in enumerate(gens):
                y = g[x]
                if y not in tr:
                    tr[y] = pmul(tr[x], g)
                    path[y] = path[x] + [gi]
                    nxt.append(y)
        frontier = nxt
    return tr, path


def main():
    src = pickle.load(open("/tmp/he_layered.pkl", "rb"))
    base, sizes, levels = src["base"], src["sizes"], src["levels"]
    nlev = len(base)

    tr, paths, union = [], [], []
    for k, lv in enumerate(levels):
        gens = [tuple(g) for g in lv["gens"]]
        t, p = bfs_paths(base[k], gens)
        assert len(t) == sizes[k]
        assert all(t[x] == lv["orbit"][x] for x in t)
        tr.append(t)
        paths.append(p)
        union.append(gens)

    sift = {}
    for k in range(nlev):
        rows = []
        for x in sorted(tr[k]):
            for si, s in enumerate(union[k]):
                y = s[x]
                r = pmul(pmul(tr[k][x], s), pinv(tr[k][y]))
                factors = []
                for j in range(k + 1, nlev):
                    yj = r[base[j]]
                    assert yj in tr[j], f"level {k} gen {si}: sift escaped at {j}"
                    r = pmul(r, pinv(tr[j][yj]))
                    if yj != base[j]:
                        factors.append((j, yj))
                assert r == IDENT, f"level {k} gen {si} pt {x}: residual != 1"
                rows.append((x, si, factors))
        sift[k] = rows
        print(f"level {k}: {len(rows)} sift certificates, "
              f"max factors {max((len(f) for _, _, f in rows), default=0)}",
              flush=True)

    # The four nontrivial suborbits of K1 = Stab(BASE[0]) (rank 5).
    # Each is a single K1-orbit; record a base point and BFS paths over
    # the level-1 strong generators for every point.
    remaining = set(range(N)) - {base[0]}
    suborbits = []
    while remaining:
        pt = min(remaining)
        t, p = bfs_paths(pt, union[1])
        pts = sorted(t)
        assert set(pts) <= remaining, "suborbits overlap"
        remaining -= set(pts)
        suborbits.append({"pt": pt, "orbit": pts, "paths": p,
                          "depth": max(len(w) for w in p.values())})
    got = sorted(len(s["orbit"]) for s in suborbits)
    assert got == sorted(SUBORBIT_SIZES), got
    for s in suborbits:
        print(f"suborbit base {s['pt']}: size {len(s['orbit'])}, "
              f"depth {s['depth']}", flush=True)

    words = {k: levels[k - 1]["next_words"] for k in range(1, nlev)}
    out = {
        "suborbits": suborbits,
        "BASE": base,
        "sizes": sizes,
        "nlev": nlev,
        "gens": union[0],
        "union_perms": union,
        "words": words,
        "orbits": {k: sorted(tr[k]) for k in range(nlev)},
        "paths": {k: paths[k] for k in range(nlev)},
        "sift_data": sift,
    }
    pickle.dump(out, open("/tmp/he_build.pkl", "wb"))
    prod = 1
    for s in sizes:
        prod *= s
    assert prod == ORDER
    print(f"gens per level: {[len(g) for g in union]}", flush=True)
    print(f"path depth per level: "
          f"{[max(len(p) for p in paths[k].values()) for k in range(nlev)]}",
          flush=True)
    print(f"saved /tmp/he_build.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

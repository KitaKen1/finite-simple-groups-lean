"""Turn the layered Fi22 chain into the certificate data the Lean emitter needs.

Reads `/tmp/fi22_layered.pkl` (produced by `fi22_layered_chain.py`) and writes
`/tmp/fi22_build.pkl` holding, per level `k`:

* `union_perms[k]` — that level's strong generators,
* `words[k]`       — for `k >= 1`, each generator as a word over the level
                     `k-1` alphabet `[g0, g0⁻¹, g1, g1⁻¹, ...]`,
* `orbits[k]`      — the orbit of `BASE[k]`,
* `paths[k]`       — a BFS path (generator indices) to every orbit point,
* `sift_data[k]`   — for every (orbit point, generator) pair, the Schreier
                     element written as a product of deeper transversal
                     elements: `[(level, point), ...]`.

Everything is verified here in Python; the Lean side re-derives all of it with
kernel-checked certificates, so this script is a convenience, not a premise.
"""

import pickle
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_unitary_layer import pmul, pinv  # noqa: E402

N = 3510
ORDER = 64561751654400
IDENT = tuple(range(N))


def bfs_paths(pt, gens):
    """Orbit of `pt`; returns (transversal perms, generator-index paths)."""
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
    src = pickle.load(open("/tmp/fi22_layered.pkl", "rb"))
    base, sizes, levels = src["base"], src["sizes"], src["levels"]
    nlev = len(base)

    tr, paths, union = [], [], []
    for k, lv in enumerate(levels):
        gens = [tuple(g) for g in lv["gens"]]
        t, p = bfs_paths(base[k], gens)
        assert len(t) == sizes[k]
        # the BFS here must agree with the transversal the words were built on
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
                # Lean's  (T (s•z))⁻¹ * s * T z , in apply-then order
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

    # The rank-3 suborbits of the point stabiliser K1 = Stab(BASE[0]):
    # {BASE[0]}, the level-1 orbit (693), and everything else (2816).
    delta = set(tr[1])
    rest = sorted(set(range(N)) - {base[0]} - delta)
    assert len(delta) == 693 and len(rest) == 2816, (len(delta), len(rest))
    gpt = rest[0]
    gtr, gpath = bfs_paths(gpt, union[1])
    assert sorted(gtr) == rest, "the 2816 points are not a single suborbit"
    print(f"suborbits: 1 + {len(delta)} + {len(rest)} (Gamma base {gpt}, "
          f"depth {max(len(p) for p in gpath.values())})", flush=True)

    words = {k: levels[k - 1]["next_words"] for k in range(1, nlev)}
    out = {
        "gamma": {"pt": gpt, "orbit": rest, "paths": gpath},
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
    pickle.dump(out, open("/tmp/fi22_build.pkl", "wb"))
    prod = 1
    for s in sizes:
        prod *= s
    assert prod == ORDER
    print(f"gens per level: {[len(g) for g in union]}", flush=True)
    print(f"path depth per level: "
          f"{[max(len(p) for p in paths[k].values()) for k in range(nlev)]}",
          flush=True)
    print(f"saved /tmp/fi22_build.pkl  product={prod}", flush=True)


if __name__ == "__main__":
    main()

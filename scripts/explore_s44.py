"""Sp4(4) on the 85 points of PG(3,4): construction and rank-3 check.

The layer group for He's point stabilizer S4(4):2.  Every point of
PG(3,4) is isotropic for the alternating form, so Sp4(4) acts on all
85 = (4^4-1)/3 projective points; the action is rank 3 with suborbits
1 + 20 + 64 (the perp-plane minus the point, and the rest), and
85 = 5*17 with 21 and 65 both non-divisors — the standard primitivity
divisibility argument applies, then Sylow 17.

|Sp4(4)| = 4^4 * (4^2-1) * (4^4-1) = 979200 = 2^8 * 3^2 * 5^2 * 17.

Generators: symplectic transvections t_v(x) = x + f(x,v) v over a
deterministic list of vectors v until the BSGS order reaches 979200.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, "scripts")

from explore_co3 import bsgs_order, pmul, pinv, porder  # noqa: E402

S44_ORDER = 979200

# ---------------------------------------------------------------- F4
# elements 0,1,2,3 = 0, 1, w, w^2 with w^2 = w + 1
ADD = [[a ^ b for b in range(4)] for a in range(4)]
MUL = [[0, 0, 0, 0],
       [0, 1, 2, 3],
       [0, 2, 3, 1],
       [0, 3, 1, 2]]


def vadd(u, v):
    return tuple(x ^ y for x, y in zip(u, v))


def smul(c, v):
    return tuple(MUL[c][x] for x in v)


def form(u, v):
    # f(u,v) = u1 v3 + u3 v1 + u2 v4 + u4 v2   (alternating, char 2)
    s = 0
    for i, j in ((0, 2), (2, 0), (1, 3), (3, 1)):
        s ^= MUL[u[i]][v[j]]
    return s


# ------------------------------------------------- projective points
def normalize(v):
    for c in v:
        if c:
            inv = next(d for d in range(1, 4) if MUL[c][d] == 1)
            return smul(inv, v)
    return v


PTS = []
SEEN = set()
for a in range(4):
    for b in range(4):
        for c in range(4):
            for d in range(4):
                v = (a, b, c, d)
                if v == (0, 0, 0, 0):
                    continue
                nv = normalize(v)
                if nv not in SEEN:
                    SEEN.add(nv)
                    PTS.append(nv)
assert len(PTS) == 85, len(PTS)
IDX = {v: i for i, v in enumerate(PTS)}


def transvection_perm(w):
    """x -> x + f(x,w) w as a permutation of the 85 points."""
    img = []
    for v in PTS:
        u = vadd(v, smul(form(v, w), w))
        img.append(IDX[normalize(u)])
    p = tuple(img)
    assert sorted(p) == list(range(85))
    return p


def main():
    # deterministic vector list; keep adding transvections until the
    # (Monte-Carlo, seeded) BSGS order reaches |Sp4(4)|
    import random
    random.seed(20260803)
    vecs = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
            (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0),
            (0, 1, 0, 1), (0, 0, 1, 1), (1, 2, 0, 0), (1, 0, 2, 0),
            (1, 0, 0, 2), (1, 1, 1, 1), (1, 2, 3, 1), (1, 3, 2, 1)]
    gens = []
    for w in vecs:
        gens.append(transvection_perm(w))
        val, base, sizes = bsgs_order(list(gens), 85, base_hint=(0, 1),
                                      rounds=200)
        print(f"{len(gens)} transvections: order {val}", flush=True)
        if val == S44_ORDER:
            break
    assert val == S44_ORDER, val

    # try to thin to 2 generators (products of transvections)
    best = None
    for trial in range(4000):
        a = gens[0]
        for _ in range(random.randrange(1, 4)):
            a = pmul(a, random.choice(gens))
        b = gens[1]
        for _ in range(random.randrange(1, 4)):
            b = pmul(b, random.choice(gens))
        v2, _, _ = bsgs_order([a, b], 85, base_hint=(0, 1), rounds=200)
        if v2 == S44_ORDER:
            best = (a, b)
            print(f"2-generator pair found at trial {trial}: "
                  f"orders {porder(a)}, {porder(b)}, "
                  f"product {porder(pmul(a, b))}", flush=True)
            break
    assert best is not None

    a, b = best
    # suborbits of Stab(pt0) — for the rank-3 structure use the perp
    p0 = PTS[0]
    perp = sorted(i for i, v in enumerate(PTS) if i != 0 and
                  form(p0, v) == 0)
    rest = sorted(i for i in range(85) if i != 0 and i not in perp and
                  form(p0, PTS[i]) != 0)
    print(f"perp-suborbit {len(perp)}, open-suborbit {len(rest)}",
          flush=True)
    assert len(perp) == 20 and len(rest) == 64

    import pickle
    pickle.dump({"gens2": [a, b], "transvections": gens,
                 "pts": PTS, "perp": perp},
                open("/tmp/s44_group.pkl", "wb"))
    print("saved /tmp/s44_group.pkl")


if __name__ == "__main__":
    main()

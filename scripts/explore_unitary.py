#!/usr/bin/env python3
"""Bootstrap the unitary tower U4(2) -> U5(2) -> U6(2) over F4.

Everything is built from scratch: F4 arithmetic, the hermitian form
x -> x^2 (the Frobenius of F4/F2), isotropic projective points, and
unitary transvections as generators.  Each layer's permutation action
is on the isotropic points of the hermitian variety; orders are
verified by Schreier-Sims against the known values

  |U4(2)| = 25920      (isotropic points: 45)
  |U5(2)| = 13685760   (isotropic points: 165)
  |U6(2)| = 9196830720 (isotropic points: 693; the rank-3 action
                        with point stabilizer U5(2) is on 672
                        non-isotropic points -- both are probed)

Seed 20260729; deterministic.
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import bsgs_order, pmul, pinv  # noqa: E402

SEED = 20260729

# ---------------------------------------------------------------------------
# F4 = {0, 1, w, w^2} with w^2 = w + 1; encode as 0, 1, 2, 3

ADD = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
MUL = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
CONJ = [0, 1, 3, 2]  # Frobenius x -> x^2
INV = [None, 1, 3, 2]


def vadd(u, v):
    return tuple(ADD[a][b] for a, b in zip(u, v))


def smul(c, v):
    return tuple(MUL[c][a] for a in v)


def herm(u, v):
    """Hermitian form sum u_i * conj(v_i)."""
    s = 0
    for a, b in zip(u, v):
        s = ADD[s][MUL[a][CONJ[b]]]
    return s


def normalize(v):
    """Projective normalization: first nonzero coordinate = 1."""
    for c in v:
        if c != 0:
            ci = INV[c]
            return smul(ci, v)
    return None


def proj_points(n):
    pts = set()
    for x in range(4 ** n):
        v = tuple((x >> (2 * i)) & 3 for i in range(n))
        nv = normalize(v)
        if nv is not None:
            pts.add(nv)
    return sorted(pts)


def isotropic_points(n):
    return [p for p in proj_points(n) if herm(p, p) == 0]


def nonisotropic_points(n):
    return [p for p in proj_points(n) if herm(p, p) != 0]


# ---------------------------------------------------------------------------
# Unitary transvections: t_{a,c}(x) = x + c * h(x, a) * a for isotropic
# a and c with c + conj(c) = 0 (c in {0, 1}? over F4: c + c^2 = 0 iff
# c in F2... c=1: 1+1=0 ok).  General unitary maps preserving h.

def transvection(n, a, c):
    """x -> x + c * h(x,a) * a  (a isotropic, c + conj(c) = 0)."""
    def f(x):
        s = herm(x, a)
        return vadd(x, smul(MUL[c][s], a))
    return f


def lin_to_perm(f, pts, index):
    p = []
    for v in pts:
        w = normalize(f(v))
        p.append(index[w])
    return p


def unitary_gens(n, pts):
    """Permutations of pts from transvections at random isotropic a."""
    index = {v: i for i, v in enumerate(pts)}
    iso = isotropic_points(n)
    random.seed(SEED + n)
    sample = random.sample(iso, min(24, len(iso)))
    gens = []
    for a in sample:
        f = transvection(n, a, 1)
        p = lin_to_perm(f, pts, index)
        if p != list(range(len(pts))):
            gens.append(p)
    return gens


def probe(n, target, label):
    iso = isotropic_points(n)
    noniso = nonisotropic_points(n)
    print(f"[{label}] dim {n}: isotropic {len(iso)}, "
          f"non-isotropic {len(noniso)}")
    for pts, tag in ((iso, "iso"), (noniso, "noniso")):
        gens = unitary_gens(n, pts)
        if not gens:
            print(f"  {tag}: no nontrivial generators")
            continue
        o = bsgs_order(gens, len(pts), base_hint=(0, 1, 2), rounds=200)
        val = o[0] if isinstance(o, tuple) else o
        print(f"  {tag} ({len(pts)} pts, {len(gens)} gens): "
              f"order {val} target {target} ratio "
              f"{val / target if target else '?'}")


def main():
    # |GU_n(2)| / (scalars=3) -> U_n(2) = SU_n(2)/center; transvections
    # generate SU_n(2); the projective action factors through PSU.
    probe(4, 25920, "U4(2)")
    probe(5, 13685760, "U5(2)")
    probe(6, 9196830720, "U6(2)")


if __name__ == "__main__":
    main()

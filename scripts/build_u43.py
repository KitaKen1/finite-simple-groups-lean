#!/usr/bin/env python3
"""Construct U4(3) certificates from first principles.

U4(3) = PSU(4,3) (order 3265920) is the point stabilizer of McL and needs
an Iwasawa-style bootstrap, like PSU(3,3) in the J2 layer.  Unlike the
rank-one layers (L34, U33, L211), the natural 112-point action of U4(3)
is only rank 3, so the transitivity of a nontrivial normal subgroup uses
the edge/non-edge orbital machinery of the J2 top layer on the
srg(112, 30, 2, 10) collinearity graph of the generalized quadrangle
GQ(3,9).

Construction:
  1. GF(9) = GF(3)[i]/(i^2+1), conjugation x -> x^3.
  2. The Hermitian surface H(3,9) on GF(9)^4: 280 isotropic projective
     points, 112 totally isotropic lines (10 points each).
  3. The 560 unitary transvections t_{v,s}: x -> x + s*lam*H(x,v)*v
     (two nontrivial choices per isotropic point v), acting on the 112
     lines; the 20 transvections with centre on a common line commute
     pairwise, and the family `transvectionAt c k` (c : Fin 112,
     k : Fin 20) enumerates them line by line.
  4. FOUR transvections generating U4(3) (three never suffice: their
     centres span at most a 3-space, whose radical they fix), each also
     expressible as a commutator [u, g] = g with u g u^-1 = g^2.
  5. Certificates: conjugation index tables for the eight letters over
     the 560-member family, commutation at the base line, membership
     words, orbit/stabilizer word tables along the chain
     112*30*54*9 with a two-element tail, and non-edge orbit words for
     the rank-3 transitivity argument.

The stabilizer of line 0 (29160 elements) is enumerated by Schreier's
lemma as an independent check: 112 * 29160 = 3265920.  Only the *data*
is trusted from this script; Lean re-verifies every claim by
kernel-checked `decide` proofs.  The matching cardinality upper bound
comes from embedding into the McL point stabilizer (built by
`build_mcl.py`), exactly as U3(3) closes through J2.
"""

import itertools
import random
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
U43DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "McL" / "U43"

N = 112
DIM = 4

# ---------------------------------------------------------------------------
# GF(9) arithmetic: elements are pairs (a, b) = a + b*i with i^2 = -1
# ---------------------------------------------------------------------------


def gadd(x, y):
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)


def gmul(x, y):
    a, b = x
    c, d = y
    return ((a * c + 2 * b * d) % 3, (a * d + b * c) % 3)


def gneg(x):
    return ((-x[0]) % 3, (-x[1]) % 3)


def gconj(x):  # Frobenius x -> x^3
    return (x[0], (-x[1]) % 3)


ZERO = (0, 0)
ONE = (1, 0)
ELEMS = [(a, b) for a in range(3) for b in range(3)]


def ginv(x):
    for y in ELEMS:
        if gmul(x, y) == ONE:
            return y
    raise ZeroDivisionError


# ---------------------------------------------------------------------------
# Permutation helpers (bytes-based, degree <= 255)
# ---------------------------------------------------------------------------

PAD = bytes(range(256))


def pmul(p, q):
    """(p o q)(x) = p[q[x]] on bytes."""
    return q.translate(p + PAD[len(p):])


def pinv(p):
    r = bytearray(len(p))
    for i, v in enumerate(p):
        r[v] = i
    return bytes(r)


def pid(n):
    return bytes(range(n))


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


def inv_name(n):
    return n[:-3] if n.endswith("Inv") else n + "Inv"


# ---------------------------------------------------------------------------
# The Hermitian surface H(3,9)
# ---------------------------------------------------------------------------


def herm(x, y):
    s = ZERO
    for i in range(DIM):
        s = gadd(s, gmul(x[i], gconj(y[i])))
    return s


def normalize(v):
    for c in v:
        if c != ZERO:
            inv = ginv(c)
            return tuple(gmul(inv, x) for x in v)
    return None


def build_points():
    pts = set()
    for v in itertools.product(ELEMS, repeat=DIM):
        if v == (ZERO,) * DIM:
            continue
        if herm(v, v) == ZERO:
            pts.add(normalize(v))
    return sorted(pts)


def build_geometry():
    pts = build_points()
    assert len(pts) == 280
    pidx = {p: i for i, p in enumerate(pts)}

    def line_through(p, q):
        lpts = set()
        for lam in ELEMS:
            v = tuple(gadd(p[t], gmul(lam, q[t])) for t in range(DIM))
            if any(c != ZERO for c in v):
                lpts.add(normalize(v))
        lpts.add(normalize(q))
        return frozenset(pidx[x] for x in lpts)

    lines_set = set()
    for i, j in itertools.combinations(range(280), 2):
        if herm(pts[i], pts[j]) == ZERO:
            lines_set.add(line_through(pts[i], pts[j]))
    lines = sorted(lines_set, key=sorted)
    assert len(lines) == 112
    assert all(len(l) == 10 for l in lines)
    lidx = {l: i for i, l in enumerate(lines)}

    nbr = []
    for i, l in enumerate(lines):
        nb = frozenset(j for j, m in enumerate(lines)
                       if i != j and len(l & m) == 1)
        nbr.append(nb)
    assert all(len(nb) == 30 for nb in nbr)
    for i in range(112):
        for j in range(i + 1, 112):
            c = len(nbr[i] & nbr[j])
            assert c == (2 if j in nbr[i] else 10)
    return pts, pidx, lines, lidx, nbr


# ---------------------------------------------------------------------------
# Transvections
# ---------------------------------------------------------------------------

LAMS = [(0, 1), (0, 2)]


def transvection_matrix(v, lam):
    m = [[ZERO] * DIM for _ in range(DIM)]
    for i in range(DIM):
        for j in range(DIM):
            m[i][j] = gmul(gmul(lam, gconj(v[j])), v[i])
            if i == j:
                m[i][j] = gadd(m[i][j], ONE)
    return tuple(tuple(r) for r in m)


def mat_apply(m, v):
    out = []
    for i in range(DIM):
        s = ZERO
        for j in range(DIM):
            s = gadd(s, gmul(m[i][j], v[j]))
        out.append(s)
    return tuple(out)


def build_transvections(pts, pidx, lines, lidx):
    def line_perm(m):
        imgpt = [pidx[normalize(mat_apply(m, pts[p]))] for p in range(280)]
        perm = bytearray(112)
        for li, l in enumerate(lines):
            perm[li] = lidx[frozenset(imgpt[p] for p in l)]
        return bytes(perm)

    trans = {}
    for c in range(280):
        v = pts[c]
        for k, lam in enumerate(LAMS):
            p = line_perm(transvection_matrix(v, lam))
            assert pmul(p, pmul(p, p)) == pid(112) and p != pid(112)
            trans[(c, k)] = p
    assert len(set(trans.values())) == 560

    # per-line family: the 20 transvections with centre on the line,
    # ordered by (sorted centre, lambda index)
    line_fam = []
    for li, l in enumerate(lines):
        fam = []
        for c in sorted(l):
            for k in range(2):
                fam.append(trans[(c, k)])
        assert len(set(fam)) == 20
        line_fam.append(fam)

    # the global 560-member list: distinct permutations in a stable order
    all_perms = sorted(set(trans.values()))
    perm_idx = {p: i for i, p in enumerate(all_perms)}

    # lineTransIdx: (line, k) -> index into the 560-member list
    line_trans_idx = [[perm_idx[q] for q in fam] for fam in line_fam]

    # commutation at every line (sanity; Lean only needs line 0)
    fam0 = line_fam[0]
    for a, b in itertools.combinations(range(20), 2):
        assert pmul(fam0[a], fam0[b]) == pmul(fam0[b], fam0[a])
    return trans, all_perms, perm_idx, line_fam, line_trans_idx


# ---------------------------------------------------------------------------
# Generators and word machinery
# ---------------------------------------------------------------------------


def rank_of(vecs):
    rows = [list(v) for v in vecs]
    rank = 0
    for col in range(DIM):
        piv = None
        for r in range(rank, len(rows)):
            if rows[r][col] != ZERO:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = ginv(rows[rank][col])
        rows[rank] = [gmul(inv, x) for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and rows[r][col] != ZERO:
                f = rows[r][col]
                rows[r] = [gadd(rows[r][t], gneg(gmul(f, rows[rank][t])))
                           for t in range(DIM)]
        rank += 1
    return rank


def orbit_words(letters, start):
    words = {start: ()}
    frontier = [start]
    while frontier:
        nxt = []
        for x in frontier:
            for name, p in letters.items():
                y = p[x]
                if y not in words:
                    words[y] = words[x] + (name,)
                    nxt.append(y)
        frontier = nxt
    return words


def eval_word(w, letters, n=112):
    p = pid(n)
    for name in w:
        p = pmul(letters[name], p)
    return p


def schreier_stab_enum(letters, fix):
    """Enumerate the stabilizer of `fix` in <letters> with words.

    Word convention (matching Lean's `Word.eval`): the letters of a word
    are applied in list order, so `word_of(p o q) = word_of(q) ++
    word_of(p)`.
    """
    owords = orbit_words(letters, fix)
    assert len(owords) == 112
    tperm = {x: eval_word(w, letters) for x, w in owords.items()}
    sgens = {}
    for x in range(112):
        for name, p in letters.items():
            y = p[x]
            # s = t_y^-1 o p o t_x : apply t_x, then p, then t_y^-1
            s = pmul(pinv(tperm[y]), pmul(p, tperm[x]))
            if s != pid(112) and s not in sgens:
                winv = tuple(inv_name(t) for t in reversed(owords[y]))
                sgens[s] = owords[x] + (name,) + winv
    stab = {pid(112): ()}
    frontier = [pid(112)]
    while frontier:
        nxt = []
        for g in frontier:
            gw = stab[g]
            for s, sw in sgens.items():
                # h = s o g : apply g first, then s
                h = pmul(s, g)
                if h not in stab:
                    stab[h] = gw + sw
                    nxt.append(h)
        frontier = nxt
    # validate the word bookkeeping on a sample
    import itertools as _it
    for g, w in _it.islice(stab.items(), 0, 2000, 97):
        assert eval_word(w, letters) == g, "stabilizer word mismatch"
    return stab, owords


def find_generators(pts, trans, rng):
    """Four transvections generating U4(3), verified by Schreier order."""
    cks = sorted(trans)
    for attempt in range(4000):
        quad = [cks[rng.randrange(len(cks))] for _ in range(4)]
        if rank_of([pts[c] for (c, k) in quad]) != DIM:
            continue
        letters = {}
        for i, ck in enumerate(quad, start=1):
            letters[f"e{i}"] = trans[ck]
            letters[f"e{i}Inv"] = pinv(trans[ck])
        if len(orbit_words(letters, 0)) != 112:
            continue
        stab, owords = schreier_stab_enum(letters, 0)
        if len(stab) == 29160:
            return quad, letters, stab, owords
    raise AssertionError("no generating quadruple found")


# ---------------------------------------------------------------------------
# Main construction
# ---------------------------------------------------------------------------


def shorten(words):
    """Prefer the shortest word per key (BFS already does, but keep API)."""
    return words


def main():
    rng = random.Random(20260725)
    pts, pidx, lines, lidx, nbr = build_geometry()
    trans, all_perms, perm_idx, line_fam, line_trans_idx = \
        build_transvections(pts, pidx, lines, lidx)
    print("geometry built: 280 points, 112 lines, srg(112,30,2,10),"
          " 560 transvections")

    quad, letters, stab0, owords0 = find_generators(pts, trans, rng)
    print("generators (centre, lam):", quad)
    assert 112 * len(stab0) == 3265920

    gens8 = {n: letters[n] for n in
             ("e1", "e1Inv", "e2", "e2Inv", "e3", "e3Inv", "e4", "e4Inv")}
    stab0_list = sorted(stab0)

    # ------------------------------------------------------------------
    # chain: 112 * 30 * 54 * 9 with a 2-element tail
    # ------------------------------------------------------------------
    def stab_of(elems, pt):
        return [g for g in elems if g[pt] == pt]

    def orbits_of(elems, skip):
        seen = set(skip)
        orbs = []
        for x in range(112):
            if x in seen:
                continue
            orb = {x}
            fr = [x]
            while fr:
                y = fr.pop()
                for g in elems:
                    z = g[y]
                    if z not in orb:
                        orb.add(z)
                        fr.append(z)
            orbs.append(sorted(orb))
            seen |= orb
        return orbs

    orbs1 = orbits_of(stab0_list, {0})
    sizes1 = sorted(len(o) for o in orbs1)
    assert sizes1 == [30, 81], sizes1
    orb30 = next(o for o in orbs1 if len(o) == 30)
    orb81 = next(o for o in orbs1 if len(o) == 81)
    assert set(orb30) == set(nbr[0])
    b30 = orb30[0]

    stab01 = stab_of(stab0_list, b30)
    assert len(stab01) == 972
    orbs2 = orbits_of(stab01, {0, b30})
    sizes2 = sorted(len(o) for o in orbs2)
    assert sizes2 == [2, 27, 27, 54], sizes2
    orb54 = next(o for o in orbs2 if len(o) == 54)
    b54 = orb54[0]

    stab012 = stab_of(stab01, b54)
    assert len(stab012) == 18
    orbs3 = orbits_of(stab012, {0, b30, b54})
    orb9 = max(orbs3, key=len)
    assert len(orb9) == 9, sorted(len(o) for o in orbs3)
    b9 = orb9[0]

    tail = stab_of(stab012, b9)
    assert len(tail) == 2
    assert 112 * 30 * 54 * 9 * 2 == 3265920
    print(f"chain base 0, {b30}, {b54}, {b9}; orbits 112/30/54/9; tail 2")

    # word tables
    def words_from_stab(elems_words, base_moves, key_pt):
        table = {}
        for g, w in sorted(elems_words, key=lambda t: len(t[1])):
            x = g[key_pt]
            if x not in table:
                table[x] = w
        return table

    stab0_words = [(g, stab0[g]) for g in stab0_list]
    stab01_words = [(g, stab0[g]) for g in stab01]
    stab012_words = [(g, stab0[g]) for g in stab012]

    l1_words = {x: list(w) for x, w in owords0.items()}
    l2_words = {x: list(w) for x, w in
                words_from_stab(stab0_words, None, b30).items()
                if x in set(orb30)}
    l3_words = {x: list(w) for x, w in
                words_from_stab(stab01_words, None, b54).items()
                if x in set(orb54)}
    l4_words = {x: list(w) for x, w in
                words_from_stab(stab012_words, None, b9).items()
                if x in set(orb9)}
    assert sorted(l2_words) == orb30
    assert sorted(l3_words) == orb54
    assert sorted(l4_words) == orb9

    # non-edge orbit words: stabilizer of 0 moving the base non-neighbour
    b81 = orb81[0]
    ne_words = {x: list(w) for x, w in
                words_from_stab(stab0_words, None, b81).items()
                if x in set(orb81)}
    assert sorted(ne_words) == orb81

    tail_words = [list(stab0[g]) for g in sorted(tail)]
    tail_perms = sorted(tail)
    assert tail_perms[0] == pid(112)

    # distinguishing point for the two tail elements (for Nodup)
    t2 = tail_perms[1]
    dpt = next(x for x in range(112) if t2[x] != x)
    print("tail distinguishing point:", dpt, "->", t2[dpt])

    # ------------------------------------------------------------------
    # conjugation index tables over the 560-member family
    # ------------------------------------------------------------------
    conj_tables = {}
    for name, g in gens8.items():
        gi = pinv(g)
        tbl = []
        for i, t in enumerate(all_perms):
            w = pmul(pmul(g, t), gi)
            tbl.append(perm_idx[w])
        conj_tables[name] = tbl
    print("conjugation tables built for 8 letters over 560 members")

    # line-level equivariance: g . transvectionAt c k . g^-1 =
    #   transvectionAt (g c) (lineConj name c k)
    line_conj = {}
    for name, g in gens8.items():
        tbl = []
        for c in range(112):
            row = []
            gc = g[c]
            for k in range(20):
                i = line_trans_idx[c][k]
                j = conj_tables[name][i]
                k2 = line_trans_idx[gc].index(j)
                row.append(k2)
            tbl.append(row)
        line_conj[name] = tbl
    print("line-level conjugation index tables built")

    # ------------------------------------------------------------------
    # perfectness witnesses: for each generator g, a u with u g u^-1 = g^2
    # ------------------------------------------------------------------
    comm_witness = {}
    for gname in ("e1", "e2", "e3", "e4"):
        g = gens8[gname]
        i = perm_idx[g]
        g2 = pmul(g, g)
        # find a line c containing the centre: g is line_fam[c][k] for the
        # lines c through its centre; pick the first line where it appears
        cline = next(c for c in range(112) if i in line_trans_idx[c])
        # h maps cline -> 0, so h g h^-1 is a transvection at line 0
        hw = tuple(inv_name(t) for t in reversed(owords0[cline]))
        # h = eval(hw) sends ... check: we need h with h[cline] = 0;
        # owords0[cline] maps 0 -> cline, so its inverse works
        h = eval_word(hw, gens8)
        assert h[cline] == 0
        tp = pmul(pmul(h, g), pinv(h))
        tp2 = pmul(tp, tp)
        u1 = None
        for u, uw in stab0.items():
            if pmul(pmul(u, tp), pinv(u)) == tp2:
                u1 = (u, uw)
                break
        assert u1 is not None, ("no flip witness", gname)
        u, uw = u1
        # U = h^-1 u h satisfies U g U^-1 = g^2, so [U, g] = g
        hw_inv = tuple(inv_name(t) for t in reversed(hw))
        Uw = hw + uw + hw_inv
        U = eval_word(Uw, gens8)
        assert pmul(pmul(U, g), pinv(U)) == g2
        comm_witness[gname] = (U, list(Uw))
    print("perfectness witnesses found (u g u^-1 = g^2 for each generator)")

    # membership words for the 20 transvections at line 0
    t0_words = []
    for k in range(20):
        p = line_fam[0][k]
        assert p in stab0
        t0_words.append(list(stab0[p]))

    # ------------------------------------------------------------------
    # emit Lean files
    # ------------------------------------------------------------------
    U43DIR.mkdir(parents=True, exist_ok=True)
    (U43DIR / "GQShards").mkdir(parents=True, exist_ok=True)
    (U43DIR / "TransvShards").mkdir(parents=True, exist_ok=True)
    gen_basic(gens8, quad)
    gen_gqdata(nbr)
    gen_gqshards(nbr)
    gen_gqgraph(nbr, orb30, orb81)
    gen_transitivity(l1_words, l2_words, l3_words, l4_words, ne_words,
                     tail_words, b30, b54, b9, b81, orb30, orb54, orb9,
                     orb81, dpt)
    gen_transvections(all_perms, line_trans_idx, conj_tables, line_conj,
                      gens8, quad, perm_idx, comm_witness, t0_words)
    gen_transv_shards()
    gen_transv_assembly()
    print("wrote generated Lean files under", U43DIR)

    return dict(pts=pts, lines=lines, nbr=nbr, trans=trans,
                all_perms=all_perms, perm_idx=perm_idx,
                line_fam=line_fam, line_trans_idx=line_trans_idx,
                quad=quad, letters=gens8, stab0=stab0, owords0=owords0,
                chain=dict(b30=b30, b54=b54, b9=b9, b81=b81,
                           orb30=orb30, orb54=orb54, orb9=orb9,
                           orb81=orb81),
                l1_words=l1_words, l2_words=l2_words, l3_words=l3_words,
                l4_words=l4_words, ne_words=ne_words,
                tail_words=tail_words, tail_perms=tail_perms, dpt=dpt,
                stab0_list=stab0_list, stab01=stab01, stab012=stab012,
                tail=tail)


# ---------------------------------------------------------------------------
# Lean emission
# ---------------------------------------------------------------------------

HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_u43.py`.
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


def formperm_product(p, n=112):
    parts = []
    for cyc in cycles_of(p):
        toks = [str(x) for x in cyc]
        line = "List.formPerm ([" + ", ".join(toks) + f"] : List (Fin {n}))"
        if len(line) > 92:
            line = wrap_chain(toks, ",", "List.formPerm ([", "      ",
                              tail=f"] : List (Fin {n}))", width=92)
        parts.append(line)
    if not parts:
        return "1"
    return (" *\n    ").join(parts)


def fin_lit(pts, n=112):
    toks = [str(x) for x in sorted(pts)]
    s = "({" + ", ".join(toks) + "}" + f" : Finset (Fin {n}))"
    if len(s) <= 92:
        return s
    return wrap_chain(toks, ",", "({", "      ",
                      tail="}" + f" : Finset (Fin {n}))", width=92)


def fmt_word(w):
    return "[" + ", ".join(f"Gen.{l}" for l in w) + "]"


def word_table(words_by_x, default="[]"):
    out = []
    for x in sorted(words_by_x):
        w = words_by_x[x]
        if not w:
            continue
        line = f"  | {x} => {fmt_word(w)}"
        if len(line) <= 100:
            out.append(line)
        else:
            toks = [f"Gen.{l}" for l in w]
            out.append(wrap_chain(toks, ",", f"  | {x} => [", "      ",
                                  tail="]"))
    out.append(f"  | _ => {default}")
    return "\n".join(out)


def gen_basic(gens8, quad):
    body = []
    for i in range(1, 5):
        ck = quad[i - 1]
        g = gens8[f"e{i}"]
        gi = pinv(g)
        fwd = wrap_chain([str(x) for x in g], ",", "  [", "   ", tail="]")
        inv = wrap_chain([str(x) for x in gi], ",", "  [", "   ",
                         tail="]")
        body.append(f"""
/-- Value table of generator {i}. -/
def u43e{i}Fwd : List (Fin 112) :=
{fwd}

/-- Inverse value table of generator {i}. -/
def u43e{i}Inv : List (Fin 112) :=
{inv}

set_option maxRecDepth 400000 in
private theorem u43e{i}_leftInv :
    ∀ x : Fin 112, (u43e{i}Inv.getD (u43e{i}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem u43e{i}_rightInv :
    ∀ x : Fin 112, (u43e{i}Fwd.getD (u43e{i}Inv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- Generator {i}: the transvection with centre index `{ck[0]}`, lambda
index `{ck[1]}` (order 3), as a table-backed permutation. -/
def u43e{i} : Perm112 :=
  ⟨fun x => u43e{i}Fwd.getD x.1 0, fun x => u43e{i}Inv.getD x.1 0,
    u43e{i}_leftInv, u43e{i}_rightInv⟩
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Basic definitions for the U4(3) layer

`U43` (= `PSU(4,3)`, order 3265920) is formalized as the subgroup of
`Equiv.Perm (Fin 112)` generated by four unitary transvections of the
Hermitian surface `H(3,9)` acting on its 112 totally isotropic lines.
It is the point stabilizer of `McL`; its simplicity is proved by an
Iwasawa-style argument on the rank-3 collinearity graph of `GQ(3,9)`.

Four generators are necessary: any three transvections fix the radical
of the span of their centres, hence generate a proper subgroup.

The permutations are committed as forward/inverse value tables with
kernel-checked bijectivity, so a single application reduces in a few
hundred kernel steps (the `List.formPerm` representation costs an order
of magnitude more per application, which the heavy certificate modules
cannot afford).
-/

namespace Sporadic
namespace U43

/-- The ambient permutation group for the 112-line action. -/
abbrev Perm112 : Type := Equiv.Perm (Fin 112)
{"".join(body)}
/-- The subgroup generated by the four transvections. -/
def U43Subgroup : Subgroup Perm112 :=
  Subgroup.closure ({{u43e1, u43e2, u43e3, u43e4}} : Set Perm112)

instance : Group U43Subgroup :=
  inferInstance

noncomputable instance : Fintype U43Subgroup := by
  classical
  infer_instance

theorem u43e1_mem : u43e1 ∈ U43Subgroup :=
  Subgroup.subset_closure (by simp)

theorem u43e2_mem : u43e2 ∈ U43Subgroup :=
  Subgroup.subset_closure (by simp)

theorem u43e3_mem : u43e3 ∈ U43Subgroup :=
  Subgroup.subset_closure (by simp)

theorem u43e4_mem : u43e4 ∈ U43Subgroup :=
  Subgroup.subset_closure (by simp)

end U43
end Sporadic
"""
    (U43DIR / "Basic.lean").write_text(text)


def gen_gqdata(nbr):
    entries = ",\n".join("    " + fin_lit(nbr[v]) for v in range(112))
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.Words

/-!
# GQ(3,9) collinearity graph data

The neighbour table of the strongly regular graph `srg(112, 30, 2, 10)`:
vertex `i` is the `i`-th totally isotropic line of `H(3,9)`, and two
lines are adjacent iff they meet in a point.  The data is generated by
`scripts/build_u43.py`; Lean checks every claim in the shard modules.
-/

namespace Sporadic
namespace U43
namespace GQ

-- Keep the generated table checks sequential on memory-constrained hosts.
set_option Elab.async false

set_option maxRecDepth 80000 in
/-- The neighbour list of each vertex (proof-free `getD` indexing). -/
def nbrsList : List (Finset (Fin 112)) :=
  [
{entries}
  ]

set_option maxRecDepth 400000 in
theorem nbrsList_length : nbrsList.length = 112 := by
  decide

/-- The neighbours of a vertex. -/
def nbrs (v : Fin 112) : Finset (Fin 112) :=
  nbrsList.getD v.1 ∅

/-- A permutation maps neighbour sets to neighbour sets. -/
def PreservesNbrs (g : Perm112) : Prop :=
  ∀ v : Fin 112, (nbrs v).image g = nbrs (g v)

/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 112`. -/
def HoldsOn (lo hi : Nat) (P : Fin 112 → Prop) : Prop :=
  ∀ v : Fin 112, lo ≤ v.val → v.val < hi → P v

end GQ
end U43
end Sporadic
"""
    (U43DIR / "GQData.lean").write_text(text)


GQ_SHARD_WIDTH = 14


def gen_gqshards(nbr):
    ranges = [(lo, min(lo + GQ_SHARD_WIDTH, 112))
              for lo in range(0, 112, GQ_SHARD_WIDTH)]
    # witness tables: common neighbour / common non-neighbour per pair
    def cn_wit(u, v):
        if v in nbr[u] or u == v:
            return 0
        return min(nbr[u] & nbr[v])

    def cnn_wit(u, v):
        if v not in nbr[u]:
            return 0
        for w in range(112):
            if w != u and w != v and w not in nbr[u] and w not in nbr[v]:
                return w
        raise AssertionError

    previous = "FiniteSimpleGroups.Sporadic.McL.U43.GQData"
    for si, (lo, hi) in enumerate(ranges):
        tag = f"{lo:03d}_{hi:03d}"
        module = ("FiniteSimpleGroups.Sporadic.McL.U43.GQShards."
                  f"Shard{si:02d}")
        cn_rows = ",\n".join(
            wrap_chain([str(cn_wit(u, v)) for v in range(112)], ",",
                       "    [", "     ", tail="]")
            for u in range(lo, hi))
        cnn_rows = ",\n".join(
            wrap_chain([str(cnn_wit(u, v)) for v in range(112)], ",",
                       "    [", "     ", tail="]")
            for u in range(lo, hi))
        text = f"""{HEADER}import {previous}

/-!
# GQ(3,9) kernel-check shard {si + 1}/{len(ranges)}

This module checks every vertex in the half-open range `[{lo}, {hi})`.
The diameter certificates carry committed witness tables, so the kernel
verifies two memberships per pair instead of searching.
-/

namespace Sporadic
namespace U43
namespace GQ
namespace Shards

set_option Elab.async false
"""
        for nm in ("u43e1", "u43e2", "u43e3", "u43e4"):
            text += f"""
set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the bound is sized for a narrow shard.
set_option maxRecDepth 1000000 in
/-- Kernel check for `{nm}` on the vertex range `[{lo}, {hi})`. -/
theorem {nm}_preserves_nbrs_{tag} :
    HoldsOn {lo} {hi} (fun v : Fin 112 =>
      (nbrs v).image {nm} = nbrs ({nm} v)) := by
  unfold HoldsOn
  decide +kernel
"""
        text += f"""
set_option maxHeartbeats 25600000 in
-- Generated finite reduction over every inner vertex for this range.
set_option maxRecDepth 1000000 in
/-- Kernel check of adjacency symmetry for outer vertices in
the range `[{lo}, {hi})`. -/
theorem mem_nbrs_symm_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 112 =>
      ∀ v : Fin 112, u ∈ nbrs v → v ∈ nbrs u) := by
  unfold HoldsOn
  decide +kernel

set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
private def cnWit_{tag} : List (List (Fin 112)) :=
  [
{cn_rows}
  ]

/-- Common-neighbour witness lookup for this range. -/
private def cnw_{tag} (u v : Fin 112) : Fin 112 :=
  (cnWit_{tag}.getD (u.1 - {lo}) []).getD v.1 0

set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the witnesses are committed data.
set_option maxRecDepth 1000000 in
private theorem cn_wit_ok_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 112 =>
      ∀ v : Fin 112, u ≠ v → v ∉ nbrs u →
        cnw_{tag} u v ∈ nbrs u ∧ cnw_{tag} u v ∈ nbrs v) := by
  unfold HoldsOn
  decide +kernel

/-- Any two distinct non-adjacent vertices in the range have a common
neighbour. -/
theorem common_nbr_exists_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 112 =>
      ∀ v : Fin 112, u ≠ v → v ∉ nbrs u →
        ∃ w : Fin 112, w ∈ nbrs u ∧ w ∈ nbrs v) :=
  fun u hlo hhi v hne hnadj =>
    ⟨cnw_{tag} u v, (cn_wit_ok_{tag} u hlo hhi v hne hnadj).1,
      (cn_wit_ok_{tag} u hlo hhi v hne hnadj).2⟩

set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
private def cnnWit_{tag} : List (List (Fin 112)) :=
  [
{cnn_rows}
  ]

/-- Common-non-neighbour witness lookup for this range. -/
private def cnnw_{tag} (u v : Fin 112) : Fin 112 :=
  (cnnWit_{tag}.getD (u.1 - {lo}) []).getD v.1 0

set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the witnesses are committed data.
set_option maxRecDepth 1000000 in
private theorem cnn_wit_ok_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 112 =>
      ∀ v : Fin 112, v ∈ nbrs u →
        cnnw_{tag} u v ∉ nbrs u ∧ cnnw_{tag} u v ∉ nbrs v ∧
          cnnw_{tag} u v ≠ u ∧ cnnw_{tag} u v ≠ v) := by
  unfold HoldsOn
  decide +kernel

/-- Any two adjacent vertices in the range have a common non-neighbour
distinct from both. -/
theorem common_non_nbr_exists_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 112 =>
      ∀ v : Fin 112, v ∈ nbrs u →
        ∃ w : Fin 112, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v) :=
  fun u hlo hhi v hadj =>
    ⟨cnnw_{tag} u v, (cnn_wit_ok_{tag} u hlo hhi v hadj).1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.2.1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.2.2⟩

end Shards
end GQ
end U43
end Sporadic
"""
        (U43DIR / "GQShards" / f"Shard{si:02d}.lean").write_text(text)
        previous = module
    return ranges


def gen_gqgraph(nbr, orb30, orb81):
    ranges = [(lo, min(lo + GQ_SHARD_WIDTH, 112))
              for lo in range(0, 112, GQ_SHARD_WIDTH)]
    last = ("FiniteSimpleGroups.Sporadic.McL.U43.GQShards."
            f"Shard{len(ranges) - 1:02d}")
    block_args = "\n".join(
        f"    (h{i} : HoldsOn {lo} {hi} P)" for i, (lo, hi) in
        enumerate(ranges))
    block_steps = []
    accumulated = "h0"
    for i, (_, hi) in enumerate(ranges[1:], start=1):
        name = f"h0_{i}"
        block_steps.append(
            f"  have {name} : HoldsOn 0 {hi} P := "
            f"holdsOn_union {accumulated} h{i}")
        accumulated = name

    text = f"""{HEADER}import {last}

/-!
# The GQ(3,9) graph certificate workspace

Shard assembly: the per-range kernel checks are combined into the full
statements used by the transitivity and simplicity arguments.
-/

namespace Sporadic
namespace U43
namespace GQ

private theorem holdsOn_union {{lo mid hi : Nat}} {{P : Fin 112 → Prop}}
    (h₁ : HoldsOn lo mid P) (h₂ : HoldsOn mid hi P) :
    HoldsOn lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

private theorem holdsOn_all {{P : Fin 112 → Prop}}
    (h : HoldsOn 0 112 P) : ∀ v : Fin 112, P v := by
  intro v
  exact h v (Nat.zero_le _) v.isLt

private theorem holdsOn_blocks {{P : Fin 112 → Prop}}
{block_args} :
    ∀ v : Fin 112, P v := by
{chr(10).join(block_steps)}
  exact holdsOn_all {accumulated}
"""
    for nm in ("u43e1", "u43e2", "u43e3", "u43e4"):
        shard_args = "\n".join(
            f"    Shards.{nm}_preserves_nbrs_{lo:03d}_{hi:03d}"
            for lo, hi in ranges)
        text += f"""
/-- The exhaustive shards verify the neighbour-map certificate for
`{nm}`. -/
theorem {nm}_preserves_nbrs : PreservesNbrs {nm} := by
  unfold PreservesNbrs
  exact holdsOn_blocks
{shard_args}
"""
    for stem, concl in (
            ("mem_nbrs_symm",
             "∀ u v : Fin 112, u ∈ nbrs v → v ∈ nbrs u"),):
        shard_args = "\n".join(
            f"    Shards.mem_nbrs_symm_{lo:03d}_{hi:03d}"
            for lo, hi in ranges)
        text += f"""
/-- Adjacency is symmetric. -/
theorem mem_nbrs_symm : {concl} := by
  have h := holdsOn_blocks (P := fun u : Fin 112 =>
    ∀ v : Fin 112, u ∈ nbrs v → v ∈ nbrs u)
{shard_args}
  intro u v huv
  exact h u v huv
"""
    shard_args = "\n".join(
        f"    Shards.common_nbr_exists_{lo:03d}_{hi:03d}"
        for lo, hi in ranges)
    text += f"""
/-- The graph has diameter two. -/
theorem common_nbr_exists :
    ∀ u v : Fin 112, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 112, w ∈ nbrs u ∧ w ∈ nbrs v := by
  have h := holdsOn_blocks (P := fun u : Fin 112 =>
    ∀ v : Fin 112, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 112, w ∈ nbrs u ∧ w ∈ nbrs v)
{shard_args}
  intro u v huv hadj
  exact h u v huv hadj
"""
    shard_args = "\n".join(
        f"    Shards.common_non_nbr_exists_{lo:03d}_{hi:03d}"
        for lo, hi in ranges)
    text += f"""
/-- The complement has diameter two. -/
theorem common_non_nbr_exists :
    ∀ u v : Fin 112, v ∈ nbrs u →
      ∃ w : Fin 112, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v := by
  have h := holdsOn_blocks (P := fun u : Fin 112 =>
    ∀ v : Fin 112, v ∈ nbrs u →
      ∃ w : Fin 112, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v)
{shard_args}
  intro u v hadj
  exact h u v hadj

/-! ## Closure certificates -/

theorem PreservesNbrs.one : PreservesNbrs (1 : Perm112) := by
  intro v
  simp

theorem PreservesNbrs.mul {{g h : Perm112}}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs.inv {{g : Perm112}}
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

/-- Every element of the generated subgroup preserves the neighbour map. -/
theorem U43_preserves_nbrs {{g : Perm112}} (hg : g ∈ U43Subgroup) :
    PreservesNbrs g := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesNbrs x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact u43e1_preserves_nbrs
      · exact u43e2_preserves_nbrs
      · exact u43e3_preserves_nbrs
      · exact u43e4_preserves_nbrs)
    PreservesNbrs.one
    (fun x y _ _ hx hy => PreservesNbrs.mul hx hy)
    (fun x _ hx => PreservesNbrs.inv hx)
    hg

/-! ## Transport lemmas -/

/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : Perm112) (hpres : PreservesNbrs π)
    {{u u' v : Fin 112}} (hu : π u = u') (hv : v ∈ nbrs u) :
    π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : Perm112) (hpres : PreservesNbrs π)
    {{u u' v : Fin 112}} (hu : π u = u') (hv : v ∉ nbrs u) :
    π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-! ## Structural facts for the chain -/

/-- The 30 neighbours of the base line `0`. -/
def orb30Set : Finset (Fin 112) :=
  {fin_lit(orb30)}

/-- The 81 non-neighbours of the base line `0`. -/
def orb81Set : Finset (Fin 112) :=
  {fin_lit(orb81)}

set_option maxRecDepth 400000 in
/-- The neighbours of `0` are exactly the 30-orbit. -/
theorem nbrs_zero : nbrs 0 = orb30Set := by
  decide

set_option maxRecDepth 400000 in
/-- The non-neighbours of `0` are exactly the 81-orbit. -/
theorem non_nbrs_zero :
    ∀ w : Fin 112, w ∉ nbrs 0 → w ≠ 0 → w ∈ orb81Set := by
  decide

end GQ
end U43
end Sporadic
"""
    (U43DIR / "GQGraph.lean").write_text(text)


def fmt_word_wrapped(w, first_indent="    "):
    lit = fmt_word(w)
    if len(first_indent) + len(lit) <= 96:
        return first_indent + lit
    toks = [f"Gen.{l}" for l in w]
    return wrap_chain(toks, ",", first_indent + "[", first_indent + "  ",
                      tail="]", width=92)


def gen_transitivity(l1_words, l2_words, l3_words, l4_words, ne_words,
                     tail_words, b30, b54, b9, b81, orb30, orb54, orb9,
                     orb81, dpt):
    tail_lits = ",\n".join(fmt_word_wrapped(w) for w in tail_words)
    orb54_lit = fin_lit(orb54)
    orb9_lit = fin_lit(orb9)
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.GQGraph

/-!
# Transitivity certificates for U43

Word tables for the 112-line action along the chain
`0 ({b30}) {b54} {b9}` with orbit sizes `112, 30, 54, 9` and a
two-element tail, plus the non-edge orbit table (stabilizer of `0`
moving `{b81}` through the 81 non-neighbours) used by the rank-3
simplicity argument.  The cardinality lower bound is
`112 * 30 * 54 * 9 * 2 = 3265920`; the matching upper bound closes
through the McL point stabilizer.
-/

namespace Sporadic
namespace U43

open GQ

/-- The level-three orbit (54 vertices). -/
def orb54Set : Finset (Fin 112) :=
  {orb54_lit}

/-- The level-four orbit (9 vertices). -/
def orb9Set : Finset (Fin 112) :=
  {orb9_lit}

/-- Words sending `0` to `x`. -/
def orbitZeroWord (x : Fin 112) : Word :=
  match x.val with
{word_table(l1_words)}

/-- Words fixing `0` and sending `{b30}` to any neighbour of `0`. -/
def levelTwoWord (x : Fin 112) : Word :=
  match x.val with
{word_table(l2_words)}

/-- Words fixing `0, {b30}` and sending `{b54}` through the 54-orbit. -/
def levelThreeWord (x : Fin 112) : Word :=
  match x.val with
{word_table(l3_words)}

/-- Words fixing `0, {b30}, {b54}` and sending `{b9}` through the
9-orbit. -/
def levelFourWord (x : Fin 112) : Word :=
  match x.val with
{word_table(l4_words)}

/-- Words fixing `0` and sending `{b81}` to any non-neighbour of `0`. -/
def nonEdgeWord (x : Fin 112) : Word :=
  match x.val with
{word_table(ne_words)}

/-- The two tail words (the final two-element stabilizer). -/
def tailWordList : List Word :=
  [
{tail_lits}
  ]

set_option maxRecDepth 400000 in
/-- The orbit words send `0` to every point. -/
theorem orbitZeroWord_maps_zero_all :
    ∀ x : Fin 112, (Word.eval (orbitZeroWord x)) (0 : Fin 112) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The level-two words fix `0`. -/
theorem levelTwoWord_fixes_zero_all :
    ∀ x : Fin 112, x ∈ nbrs 0 →
      (Word.eval (levelTwoWord x)) (0 : Fin 112) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The level-two words send `{b30}` to the requested neighbour. -/
theorem levelTwoWord_maps_all :
    ∀ x : Fin 112, x ∈ nbrs 0 →
      (Word.eval (levelTwoWord x)) ({b30} : Fin 112) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The level-three words fix `0`. -/
theorem levelThreeWord_fixes_zero_all :
    ∀ x : Fin 112, x ∈ orb54Set →
      (Word.eval (levelThreeWord x)) (0 : Fin 112) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The level-three words fix `{b30}`. -/
theorem levelThreeWord_fixes_b30_all :
    ∀ x : Fin 112, x ∈ orb54Set →
      (Word.eval (levelThreeWord x)) ({b30} : Fin 112) = {b30} := by
  decide

set_option maxRecDepth 400000 in
/-- The level-three words send `{b54}` to the requested vertex. -/
theorem levelThreeWord_maps_all :
    ∀ x : Fin 112, x ∈ orb54Set →
      (Word.eval (levelThreeWord x)) ({b54} : Fin 112) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The level-four words fix `0`. -/
theorem levelFourWord_fixes_zero_all :
    ∀ x : Fin 112, x ∈ orb9Set →
      (Word.eval (levelFourWord x)) (0 : Fin 112) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The level-four words fix `{b30}`. -/
theorem levelFourWord_fixes_b30_all :
    ∀ x : Fin 112, x ∈ orb9Set →
      (Word.eval (levelFourWord x)) ({b30} : Fin 112) = {b30} := by
  decide

set_option maxRecDepth 400000 in
/-- The level-four words fix `{b54}`. -/
theorem levelFourWord_fixes_b54_all :
    ∀ x : Fin 112, x ∈ orb9Set →
      (Word.eval (levelFourWord x)) ({b54} : Fin 112) = {b54} := by
  decide

set_option maxRecDepth 400000 in
/-- The level-four words send `{b9}` to the requested vertex. -/
theorem levelFourWord_maps_all :
    ∀ x : Fin 112, x ∈ orb9Set →
      (Word.eval (levelFourWord x)) ({b9} : Fin 112) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The non-edge words fix `0`. -/
theorem nonEdgeWord_fixes_zero_all :
    ∀ x : Fin 112, x ∉ nbrs 0 → x ≠ 0 →
      (Word.eval (nonEdgeWord x)) (0 : Fin 112) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The non-edge words send `{b81}` to the requested non-neighbour. -/
theorem nonEdgeWord_maps_all :
    ∀ x : Fin 112, x ∉ nbrs 0 → x ≠ 0 →
      (Word.eval (nonEdgeWord x)) ({b81} : Fin 112) = x := by
  decide

set_option maxRecDepth 400000 in
theorem tailWordList_length : tailWordList.length = 2 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix the four base points. -/
theorem tailWordList_fixes_base :
    ∀ w ∈ tailWordList,
      (Word.eval w) (0 : Fin 112) = 0 ∧
      (Word.eval w) ({b30} : Fin 112) = {b30} ∧
      (Word.eval w) ({b54} : Fin 112) = {b54} ∧
      (Word.eval w) ({b9} : Fin 112) = {b9} := by
  decide

set_option maxRecDepth 400000 in
/-- The two tail words evaluate to distinct permutations (they differ at
`{dpt}`). -/
theorem tailWordList_evals_nodup :
    (tailWordList.map Word.eval).Nodup := by
  decide

end U43
end Sporadic
"""
    (U43DIR / "Transitivity.lean").write_text(text)


TRANS_SHARD_WIDTH = 8
INV_SHARD_WIDTH = 16

LETTERS8 = ("e1", "e1Inv", "e2", "e2Inv", "e3", "e3Inv", "e4", "e4Inv")


def letter_lhs_rhs(name):
    if name.endswith("Inv"):
        return f"u43{name[:-3]}⁻¹", f"u43{name[:-3]}"
    return f"u43{name}", f"u43{name}⁻¹"


def gen_transvections(all_perms, line_trans_idx, conj_tables, line_conj,
                      gens8, quad, perm_idx, comm_witness, t0_words):
    """Table-backed permutations: value/inverse chunks + kernel-cheap
    Equiv.mk, then the light certificates."""
    # ------------------------------------------------------------------
    # TransvData: forward/inverse value chunks and the dispatch Equiv
    # ------------------------------------------------------------------
    fwd_rows = [wrap_chain([str(x) for x in p], ",", "    [", "     ",
                           tail="]") for p in all_perms]
    inv_rows = [wrap_chain([str(x) for x in pinv(p)], ",", "    [",
                           "     ", tail="]") for p in all_perms]
    CHUNK = 70
    chunk_defs = []
    for kind, rows in (("Fwd", fwd_rows), ("Inv", inv_rows)):
        for ci in range(8):
            body = ",\n".join(rows[ci * CHUNK:(ci + 1) * CHUNK])
            chunk_defs.append(
                "set_option maxHeartbeats 25600000 in\n"
                "-- Large generated data literal; elaboration only, no"
                " proof content.\n"
                "set_option maxRecDepth 400000 in\n"
                f"/-- {kind} value rows for transvections"
                f" `{ci * 70}`..`{ci * 70 + 69}`. -/\n"
                f"def transv{kind}Chunk{ci} : List (List (Fin 112)) :=\n"
                "  [\n"
                f"{body}\n"
                "  ]\n")
    chunk_body = "\n".join(chunk_defs)

    def dispatch(kind):
        lines = [f"/-- The {kind.lower()} value of the `i`-th transvection"
                 " at `x` (chunked dispatch). -/",
                 f"def transv{kind} (i : Fin 560) (x : Fin 112) : Fin 112 :="]
        for ci in range(7):
            off = "" if ci == 0 else f" - {ci * 70}"
            lines.append(
                f"  {'if' if ci == 0 else 'else if'} i.1 < {ci * 70 + 70}"
                f" then (transv{kind}Chunk{ci}.getD (i.1{off}) []).getD"
                " x.1 0")
        lines.append(
            f"  else (transv{kind}Chunk7.getD (i.1 - 490) []).getD x.1 0")
        return "\n".join(lines)

    ranges = [(lo, min(lo + INV_SHARD_WIDTH, 560))
              for lo in range(0, 560, INV_SHARD_WIDTH)]
    inv_shards = "\n".join(
        f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a narrow family range.
set_option maxRecDepth 400000 in
private theorem transv_inv_{lo:03d}_{hi:03d} :
    HoldsOnT {lo} {hi} (fun i : Fin 560 => ∀ x : Fin 112,
      transvInv i (transvFwd i x) = x ∧ transvFwd i (transvInv i x) = x) := by
  unfold HoldsOnT
  decide +kernel
""" for (lo, hi) in ranges)
    inv_chain_lines = [
        f"  have hc0 : HoldsOnT 0 {ranges[0][1]} (fun i : Fin 560 =>"
        " ∀ x : Fin 112,\n"
        "      transvInv i (transvFwd i x) = x ∧"
        " transvFwd i (transvInv i x) = x) :=\n"
        f"    transv_inv_{ranges[0][0]:03d}_{ranges[0][1]:03d}"]
    inv_acc = "hc0"
    for i, (lo, hi) in enumerate(ranges[1:], start=1):
        inv_chain_lines.append(
            f"  have hc{i} : HoldsOnT 0 {hi} _ :=\n"
            f"    holdsOnT_union {inv_acc} "
            f"transv_inv_{lo:03d}_{hi:03d}")
        inv_acc = f"hc{i}"
    inv_chain = "\n".join(inv_chain_lines)

    line_idx_rows = []
    for c in range(112):
        toks = [str(x) for x in line_trans_idx[c]]
        line_idx_rows.append(wrap_chain(
            toks, ",", "    [", "     ", tail="]"))
    line_idx_body = ",\n".join(line_idx_rows)

    fwd_chunk_body = "\n".join(chunk_defs[:8])
    inv_chunk_body = "\n".join(chunk_defs[8:])

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.Transitivity

/-!
# Unitary transvections of `H(3,9)`: forward value tables

The 560 distinct unitary transvections as permutations of the 112
lines, committed as forward value chunks (`getD` dispatch).  The
inverse tables and the kernel-checked bijectivity live in the follow-up
modules `TransvDataI` and `TransvDataB`.
-/

namespace Sporadic
namespace U43

open GQ

set_option Elab.async false

/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 560`. -/
def HoldsOnT (lo hi : Nat) (P : Fin 560 → Prop) : Prop :=
  ∀ i : Fin 560, lo ≤ i.val → i.val < hi → P i

theorem holdsOnT_union {{lo mid hi : Nat}} {{P : Fin 560 → Prop}}
    (h₁ : HoldsOnT lo mid P) (h₂ : HoldsOnT mid hi P) :
    HoldsOnT lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

{fwd_chunk_body}
{dispatch("Fwd")}

end U43
end Sporadic
"""
    (U43DIR / "TransvData.lean").write_text(text)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvData

/-!
# Unitary transvections of `H(3,9)`: inverse value tables
-/

namespace Sporadic
namespace U43

set_option Elab.async false

{inv_chunk_body}
{dispatch("Inv")}

end U43
end Sporadic
"""
    (U43DIR / "TransvDataI.lean").write_text(text)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvDataI

/-!
# Unitary transvections of `H(3,9)`: bijectivity and the family

Kernel-checked bijectivity of the committed value tables, the
table-backed permutations `transvectionPerm`, the per-line family
`transvectionAt`, and the equivariance property `MapsTransvections`.
-/

namespace Sporadic
namespace U43

open GQ

set_option Elab.async false

{inv_shards}
private theorem transv_inv_all :
    ∀ i : Fin 560, ∀ x : Fin 112,
      transvInv i (transvFwd i x) = x ∧
        transvFwd i (transvInv i x) = x := by
{inv_chain}
  intro i
  exact {inv_acc} i (Nat.zero_le _) i.isLt

/-- The `i`-th transvection as a table-backed permutation. -/
def transvectionPerm (i : Fin 560) : Perm112 :=
  ⟨transvFwd i, transvInv i,
    fun x => (transv_inv_all i x).1, fun x => (transv_inv_all i x).2⟩

set_option maxHeartbeats 12800000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- For each line, the indices of the 20 transvections with centre on
that line. -/
def lineTransIdxList : List (List (Fin 560)) :=
  [
{line_idx_body}
  ]

/-- The `k`-th transvection index at line `c`. -/
def lineTransIdx' (c : Fin 112) (k : Fin 20) : Fin 560 :=
  (lineTransIdxList.getD c.1 []).getD k.1 0

/-- The `k`-th transvection at line `c`. -/
def transvectionAt (c : Fin 112) (k : Fin 20) : Perm112 :=
  transvectionPerm (lineTransIdx' c k)

/-- A permutation maps the transvection family to itself (equivariantly
on lines), in both directions. -/
def MapsTransvections (g : Perm112) : Prop :=
  (∀ (c : Fin 112) (k : Fin 20), ∃ k',
    g * transvectionAt c k * g⁻¹ = transvectionAt (g c) k') ∧
  (∀ (c : Fin 112) (k : Fin 20), ∃ k',
    g⁻¹ * transvectionAt c k * g = transvectionAt (g⁻¹ c) k')

theorem mapsTransvections_one : MapsTransvections 1 := by
  constructor <;> intro c k <;> exact ⟨k, by simp⟩

theorem mapsTransvections_mul {{g h : Perm112}}
    (hg : MapsTransvections g) (hh : MapsTransvections h) :
    MapsTransvections (g * h) := by
  constructor
  · intro c k
    obtain ⟨k1, hk1⟩ := hh.1 c k
    obtain ⟨k2, hk2⟩ := hg.1 (h c) k1
    refine ⟨k2, ?_⟩
    have : g * h * transvectionAt c k * (g * h)⁻¹ =
        g * (h * transvectionAt c k * h⁻¹) * g⁻¹ := by
      group
    rw [this, hk1, hk2]
    rfl
  · intro c k
    obtain ⟨k1, hk1⟩ := hg.2 c k
    obtain ⟨k2, hk2⟩ := hh.2 (g⁻¹ c) k1
    refine ⟨k2, ?_⟩
    have : (g * h)⁻¹ * transvectionAt c k * (g * h) =
        h⁻¹ * (g⁻¹ * transvectionAt c k * g) * h := by
      group
    rw [this, hk1, hk2]
    have : (g * h)⁻¹ c = h⁻¹ (g⁻¹ c) := rfl
    rw [this]

theorem mapsTransvections_inv {{g : Perm112}}
    (hg : MapsTransvections g) : MapsTransvections g⁻¹ := by
  constructor
  · intro c k
    obtain ⟨k', hk'⟩ := hg.2 c k
    exact ⟨k', by simpa using hk'⟩
  · intro c k
    obtain ⟨k', hk'⟩ := hg.1 c k
    refine ⟨k', ?_⟩
    simpa using hk'

end U43
end Sporadic
"""
    (U43DIR / "TransvDataB.lean").write_text(text)

    # ------------------------------------------------------------------
    # TransvTables: unchanged shape (index tables only)
    # ------------------------------------------------------------------
    parts = [f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvDataB

/-!
# Conjugation index tables

For each of the eight letters, the committed index table over the
560-member transvection family and the line-level `(c, k)` table.  Data
only; the kernel checks live in the `TransvShards` modules.
-/

namespace Sporadic
namespace U43

set_option Elab.async false
"""]
    for name in LETTERS8:
        nm = name[0].upper() + name[1:]
        lhs, _ = letter_lhs_rhs(name)
        tbl = conj_tables[name]
        chunk_lits = []
        for ci in range(8):
            toks = [str(x) for x in tbl[ci * 70:(ci + 1) * 70]]
            chunk_lits.append(wrap_chain(toks, ",", "  [", "   ",
                                         tail="]"))
        chunk_text = "\n".join(
            f"""set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
/-- Conjugation index chunk {ci} for `{lhs}`. -/
def conjIdx{nm}C{ci} : List (Fin 560) :=
{chunk_lits[ci]}
""" for ci in range(8))
        disp_lines = [f"/-- Conjugation index dispatch for `{lhs}`. -/",
                      f"def conjDisp{nm} (i : Fin 560) : Fin 560 :="]
        for ci in range(7):
            off = "" if ci == 0 else f" - {ci * 70}"
            disp_lines.append(
                f"  {'if' if ci == 0 else 'else if'} i.1 < {ci * 70 + 70}"
                f" then conjIdx{nm}C{ci}.getD (i.1{off}) 0")
        disp_lines.append(f"  else conjIdx{nm}C7.getD (i.1 - 490) 0")
        disp_text = "\n".join(disp_lines)
        rows = []
        for c in range(112):
            rtoks = [str(x) for x in line_conj[name][c]]
            rows.append(wrap_chain(rtoks, ",", "    [", "     ", tail="]"))
        body = ",\n".join(rows)
        parts.append(f"""
{chunk_text}
{disp_text}

set_option maxHeartbeats 25600000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- Line-level index table for conjugation by `{lhs}`. -/
def lineConj{nm} : List (List (Fin 20)) :=
  [
{body}
  ]
""")
    parts.append("""
end U43
end Sporadic
""")
    (U43DIR / "TransvTables.lean").write_text("".join(parts))

    # ------------------------------------------------------------------
    # TransvCertsA: commutation + membership words (k-sharded)
    # ------------------------------------------------------------------
    t0_lits = []
    for k, w in enumerate(t0_words):
        lit = fmt_word(w)
        if len(f"  | {k} => {lit}") <= 100:
            t0_lits.append(f"  | {k} => {lit}")
        else:
            t0_lits.append(wrap_chain([f"Gen.{l}" for l in w], ",",
                                      f"  | {k} => [", "      ", tail="]"))
    t0_body = "\n".join(t0_lits) + "\n  | _ => []"

    kblocks_args = "\n".join(
        f"    (h{i} : HoldsOnK {2 * i} {2 * i + 2} P)" for i in range(10))
    kblocks_steps = "\n".join(
        (f"  have h0_{i} : HoldsOnK 0 {2 * i + 2} P := "
         f"holdsOnK_union h0_{i - 1} h{i}" if i > 1 else
         "  have h0_1 : HoldsOnK 0 4 P := holdsOnK_union h0 h1")
        for i in range(1, 10))
    comm_shards = "\n".join(
        f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a two-row commutation range.
set_option maxRecDepth 400000 in
private theorem comm_zero_{lo}_{lo + 2} :
    HoldsOnK {lo} {lo + 2} (fun k : Fin 20 => ∀ k' : Fin 20,
      transvectionAt 0 k * transvectionAt 0 k' =
        transvectionAt 0 k' * transvectionAt 0 k) := by
  unfold HoldsOnK
  decide +kernel
""" for lo in range(0, 20, 2))
    comm_args = "\n".join(
        f"    comm_zero_{lo}_{lo + 2}" for lo in range(0, 20, 2))
    word_shards = "\n".join(
        f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a two-word evaluation range.
set_option maxRecDepth 400000 in
private theorem word_eval_{lo}_{lo + 2} :
    HoldsOnK {lo} {lo + 2} (fun k : Fin 20 =>
      Word.eval (transvectionZeroWord k) = transvectionAt 0 k) := by
  unfold HoldsOnK
  decide +kernel
""" for lo in range(0, 20, 2))
    word_args = "\n".join(
        f"    word_eval_{lo}_{lo + 2}" for lo in range(0, 20, 2))

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvTables

/-!
# Transvection certificates, part A

Kernel checks: commutation of the 20 transvections at the base line and
membership words for the base-line transvections, sharded over rows.
-/

namespace Sporadic
namespace U43

open GQ

set_option Elab.async false

/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 20`. -/
def HoldsOnK (lo hi : Nat) (P : Fin 20 → Prop) : Prop :=
  ∀ k : Fin 20, lo ≤ k.val → k.val < hi → P k

theorem holdsOnK_union {{lo mid hi : Nat}} {{P : Fin 20 → Prop}}
    (h₁ : HoldsOnK lo mid P) (h₂ : HoldsOnK mid hi P) :
    HoldsOnK lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

theorem holdsOnK_blocks {{P : Fin 20 → Prop}}
{kblocks_args} :
    ∀ k : Fin 20, P k := by
{kblocks_steps}
  intro k
  exact h0_9 k (Nat.zero_le _) k.isLt

/-- Membership words for the 20 transvections at line `0`. -/
def transvectionZeroWord (k : Fin 20) : Word :=
  match k.val with
{t0_body}

{comm_shards}
/-- The 20 transvections at the base line pairwise commute. -/
theorem transvection_comm_zero_eq :
    ∀ k k' : Fin 20,
      transvectionAt 0 k * transvectionAt 0 k' =
        transvectionAt 0 k' * transvectionAt 0 k := by
  exact holdsOnK_blocks
{comm_args}

/-- The 20 transvections at the base line pairwise commute. -/
theorem transvection_comm_zero (k k' : Fin 20) :
    Commute (transvectionAt 0 k) (transvectionAt 0 k') :=
  transvection_comm_zero_eq k k'

{word_shards}
theorem transvectionZeroWord_eval :
    ∀ k : Fin 20, Word.eval (transvectionZeroWord k) = transvectionAt 0 k := by
  exact holdsOnK_blocks
{word_args}

theorem transvection_zero_mem (k : Fin 20) :
    transvectionAt 0 k ∈ U43Subgroup := by
  rw [← transvectionZeroWord_eval]
  exact Word.eval_mem_U43Subgroup _

end U43
end Sporadic
"""
    (U43DIR / "TransvCertsA.lean").write_text(text)

    # ------------------------------------------------------------------
    # TransvCertsB: generator identities and flip witnesses
    # ------------------------------------------------------------------
    gen_eq = []
    for i in range(1, 5):
        gi = perm_idx[gens8[f"e{i}"]]
        ci = next(c for c in range(112) if gi in line_trans_idx[c])
        ki = line_trans_idx[ci].index(gi)
        gen_eq.append(f"""
set_option maxHeartbeats 25600000 in
-- The 112-point generator-identity certificate is intentionally checked
-- by computation.
set_option maxRecDepth 400000 in
/-- Generator {i} is the family member with index `{gi}`. -/
theorem u43e{i}_eq_transvection : u43e{i} = transvectionPerm {gi} := by
  apply Equiv.ext
  decide +kernel

set_option maxHeartbeats 25600000 in
-- The 112-point generator-identity certificate is intentionally checked
-- by computation.
set_option maxRecDepth 400000 in
/-- Generator {i} as a member of the line-level family. -/
theorem u43e{i}_eq_transvectionAt :
    u43e{i} = transvectionAt {ci} {ki} := by
  apply Equiv.ext
  decide +kernel
""")

    comm_defs = []
    for i, gname in enumerate(("e1", "e2", "e3", "e4"), start=1):
        U, Uw = comm_witness[gname]
        fwd = wrap_chain([str(x) for x in U], ",", "  [", "   ", tail="]")
        inv = wrap_chain([str(x) for x in pinv(U)], ",", "  [", "   ",
                         tail="]")
        comm_defs.append(f"""
/-- Value table of the flip witness for generator {i}. -/
def commU{i}Fwd : List (Fin 112) :=
{fwd}

/-- Inverse value table of the flip witness for generator {i}. -/
def commU{i}InvT : List (Fin 112) :=
{inv}

set_option maxRecDepth 400000 in
private theorem commU{i}_leftInv :
    ∀ x : Fin 112, (commU{i}InvT.getD (commU{i}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem commU{i}_rightInv :
    ∀ x : Fin 112, (commU{i}Fwd.getD (commU{i}InvT.getD x.1 0).1 0) = x := by
  decide +kernel

/-- Flip witness for generator {i}: `commU{i} * u43e{i} * commU{i}⁻¹ =
u43e{i}^2`, so `u43e{i} = ⁅commU{i}, u43e{i}⁆`. -/
def commU{i} : Perm112 :=
  ⟨fun x => commU{i}Fwd.getD x.1 0, fun x => commU{i}InvT.getD x.1 0,
    commU{i}_leftInv, commU{i}_rightInv⟩

def commU{i}Word : Word :=
{fmt_word_wrapped(Uw, "  ")}

set_option maxHeartbeats 25600000 in
-- The word-evaluation certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
theorem commU{i}_eval : Word.eval commU{i}Word = commU{i} := by
  apply Equiv.ext
  decide +kernel

theorem commU{i}_mem : commU{i} ∈ U43Subgroup := by
  rw [← commU{i}_eval]
  exact Word.eval_mem_U43Subgroup _

set_option maxHeartbeats 25600000 in
-- The commutator-identity certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
/-- Generator {i} is the commutator `⁅commU{i}, u43e{i}⁆`. -/
theorem u43e{i}_comm_id :
    u43e{i} = commU{i} * u43e{i} * commU{i}⁻¹ * u43e{i}⁻¹ := by
  apply Equiv.ext
  decide +kernel
""")

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvCertsA

/-!
# Transvection certificates, part B

Kernel checks: the generator identities (each generator as a member of
the line-level family) and the flip witnesses making each generator a
commutator (perfectness).
-/

namespace Sporadic
namespace U43

set_option Elab.async false
{"".join(gen_eq)}{"".join(comm_defs)}
end U43
end Sporadic
"""
    (U43DIR / "TransvCertsB.lean").write_text(text)
    for stale in ("Transvections.lean", "TransvCerts.lean"):
        p = U43DIR / stale
        if p.exists():
            p.unlink()


def gen_transv_shards():
    """One module per letter: width-8 conjugation ranges (each kernel
    check stays within the per-decide budget), the chained assembly,
    the line-level compatibility, and the letter-level equivariance."""
    ranges = [(lo, min(lo + TRANS_SHARD_WIDTH, 560))
              for lo in range(0, 560, TRANS_SHARD_WIDTH)]
    previous = "FiniteSimpleGroups.Sporadic.McL.U43.TransvCertsB"
    for si, name in enumerate(LETTERS8):
        nm = name[0].upper() + name[1:]
        lhs, rhs = letter_lhs_rhs(name)
        module = ("FiniteSimpleGroups.Sporadic.McL.U43.TransvShards."
                  f"Shard{si:02d}")
        text = f"""{HEADER}import {previous}

/-!
# Conjugation certificates for `{lhs}` (shard {si + 1}/8)

Kernel checks that conjugation by `{lhs}` permutes the 560-member
transvection family according to the committed index dispatch, in
width-8 ranges, plus the line-level compatibility certificate.
-/

namespace Sporadic
namespace U43

set_option Elab.async false
"""
        for (lo, hi) in ranges:
            text += f"""
set_option maxHeartbeats 12800000 in
-- Generated finite reduction over a width-8 family range.
set_option maxRecDepth 1000000 in
private theorem conj_{name}_{lo:03d}_{hi:03d} :
    HoldsOnT {lo} {hi} (fun i : Fin 560 =>
      {lhs} * transvectionPerm i * {rhs} =
        transvectionPerm (conjDisp{nm} i)) := by
  unfold HoldsOnT
  decide +kernel
"""
        chain_lines = [
            f"  have hc0 : HoldsOnT 0 {ranges[0][1]} (fun i : Fin 560 =>\n"
            f"      {lhs} * transvectionPerm i * {rhs} =\n"
            f"        transvectionPerm (conjDisp{nm} i)) :=\n"
            f"    conj_{name}_{ranges[0][0]:03d}_{ranges[0][1]:03d}"]
        acc = "hc0"
        for i, (lo, hi) in enumerate(ranges[1:], start=1):
            chain_lines.append(
                f"  have hc{i} : HoldsOnT 0 {hi} _ :=\n"
                f"    holdsOnT_union {acc} conj_{name}_{lo:03d}_{hi:03d}")
            acc = f"hc{i}"
        chain = "\n".join(chain_lines)
        text += f"""
/-- Conjugation by `{lhs}` permutes the transvection family. -/
theorem conj_{name} :
    ∀ i : Fin 560,
      {lhs} * transvectionPerm i * {rhs} =
        transvectionPerm (conjDisp{nm} i) := by
{chain}
  intro i
  exact {acc} i (Nat.zero_le _) i.isLt

set_option maxHeartbeats 51200000 in
-- Generated index-compatibility certificate (pure index arithmetic).
set_option maxRecDepth 1000000 in
/-- Line-level compatibility for `{lhs}`. -/
theorem lineConj_{name}_compat :
    ∀ (c : Fin 112) (k : Fin 20),
      conjDisp{nm} (lineTransIdx' c k) =
        lineTransIdx' ({lhs} c) (((lineConj{nm}.getD c.1 []).getD k.1 0)) := by
  decide +kernel

/-- Letter-level equivariance for `{lhs}`. -/
theorem conj_at_{name} :
    ∀ (c : Fin 112) (k : Fin 20), ∃ k',
      {lhs} * transvectionAt c k * {rhs} = transvectionAt ({lhs} c) k' := by
  intro c k
  refine ⟨(lineConj{nm}.getD c.1 []).getD k.1 0, ?_⟩
  rw [transvectionAt, transvectionAt, conj_{name} (lineTransIdx' c k),
    lineConj_{name}_compat c k]

end U43
end Sporadic
"""
        (U43DIR / "TransvShards" / f"Shard{si:02d}.lean").write_text(text)
        previous = module


def gen_transv_assembly():
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.TransvShards.Shard07

/-!
# Transvection equivariance assembly

Closure induction over the eight letter-level certificates: every
element of `U43Subgroup` permutes the transvection family.  This is the
engine of the Iwasawa-style simplicity proof.
-/

namespace Sporadic
namespace U43

/-- The letter-level certificates provide the equivariance data. -/
theorem conj_letter_maps (g : Perm112)
    (h : ∀ (c : Fin 112) (k : Fin 20), ∃ k',
      g * transvectionAt c k * g⁻¹ = transvectionAt (g c) k')
    (hinv : ∀ (c : Fin 112) (k : Fin 20), ∃ k',
      g⁻¹ * transvectionAt c k * g = transvectionAt (g⁻¹ c) k') :
    MapsTransvections g := by
  refine ⟨h, ?_⟩
  intro c k
  obtain ⟨k', hk'⟩ := hinv c k
  exact ⟨k', hk'⟩

private theorem conj_at_e1Inv' :
    ∀ (c : Fin 112) (k : Fin 20), ∃ k',
      u43e1⁻¹ * transvectionAt c k * u43e1 =
        transvectionAt (u43e1⁻¹ c) k' :=
  conj_at_e1Inv

/-- Every element of `U43Subgroup` permutes the transvection family. -/
theorem mapsTransvections_of_mem {{g : Perm112}} (hg : g ∈ U43Subgroup) :
    MapsTransvections g := by
  refine Subgroup.closure_induction
    (p := fun x _ => MapsTransvections x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨conj_at_e1, conj_at_e1Inv⟩
    · exact ⟨conj_at_e2, conj_at_e2Inv⟩
    · exact ⟨conj_at_e3, conj_at_e3Inv⟩
    · exact ⟨conj_at_e4, conj_at_e4Inv⟩
  · exact mapsTransvections_one
  · intro x y _ _ hx hy
    exact mapsTransvections_mul hx hy
  · intro x _ hx
    exact mapsTransvections_inv hx

end U43
end Sporadic
"""
    (U43DIR / "TransvAssembly.lean").write_text(text)


if __name__ == "__main__":
    main()

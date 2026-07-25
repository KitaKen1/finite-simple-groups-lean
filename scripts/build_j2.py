#!/usr/bin/env python3
"""Construct J2 (Hall-Janko) certificates on top of U3(3).

The Hall-Janko graph on 100 vertices is built from the 28-point Hermitian
unital of the U33 layer:

  vertices 0..35  : the 36 "heptads" (the 7-point orbits of the 36
                    subgroups L2(7) <= U3(3), one U33-orbit),
  vertices 36..98 : the 63 secant lines of the unital (4-point subsets),
  vertex   99     : the extra vertex *.

  * ~ every heptad; the remaining adjacencies are the unique U33-invariant
  choice making the graph strongly regular srg(100, 36, 14, 12).

Its automorphism group is J2:2 with J2 of order 604800 = 100 * |U3(3)|.

Only the *data* is trusted from this script; Lean re-verifies every claim
by kernel-checked `decide` proofs.
"""

import itertools
import random
from pathlib import Path

import build_u33
from build_u33 import (pmul, pinv, pid, cycles_of, gadd, gmul, gconj,
                       ginv, herm, normalize, ZERO, ONE, ELEMS)

REPO = Path(__file__).resolve().parent.parent
J2DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "J2"

N = 100
STAR = 99


def sign_of(p):
    return (-1) ** sum(len(c) - 1 for c in cycles_of(p))


# ---------------------------------------------------------------------------
# Step 1: the two U33-invariant subset families on the unital
# ---------------------------------------------------------------------------

def find_36_family(group, secants, rng):
    """The 36 U33-images of an L2(7)-invariant 21-set of secants."""
    group_list = sorted(group)

    def order_of(p):
        k, q = 1, p
        while q != pid(28):
            q = pmul(q, p)
            k += 1
        return k

    invs = [g for g in group_list if order_of(g) == 2]
    sevens = [g for g in group_list if order_of(g) == 7]
    l27 = None
    for _ in range(4000):
        a = invs[rng.randrange(len(invs))]
        b = sevens[rng.randrange(len(sevens))]
        s = {pid(28)}
        fr = [pid(28)]
        gg = [a, b, pinv(b)]
        while fr and len(s) <= 168:
            nxt = []
            for g in fr:
                for tt in gg:
                    h = pmul(tt, g)
                    if h not in s:
                        s.add(h)
                        nxt.append(h)
            fr = nxt
        if len(s) == 168:
            l27 = sorted(s)
            break
    assert l27 is not None, "no L2(7) found"

    def sec_img(g, s):
        return tuple(sorted(g[x] for x in s))

    left = set(secants)
    orbs = []
    while left:
        s0 = min(left)
        orb = {s0}
        fr = [s0]
        while fr:
            s = fr.pop()
            for g in l27:
                s2 = sec_img(g, s)
                if s2 not in orb:
                    orb.add(s2)
                    fr.append(s2)
        orbs.append(sorted(orb))
        left -= orb
    assert sorted(len(o) for o in orbs) == [21, 42]
    base = frozenset(next(o for o in orbs if len(o) == 21))

    fam = {base}
    fr = [base]
    gens_all = group_list  # closure over the group (any generating subset)
    while fr:
        f = fr.pop()
        for g in gens_all[:80]:
            f2 = frozenset(sec_img(g, s) for s in f)
            if f2 not in fam:
                fam.add(f2)
                fr.append(f2)
    changed = True
    while changed:
        changed = False
        for f in list(fam):
            for g in gens_all[::61]:
                f2 = frozenset(sec_img(g, s) for s in f)
                if f2 not in fam:
                    fam.add(f2)
                    changed = True
    assert len(fam) == 36, len(fam)
    sidx0 = {s: i for i, s in enumerate(secants)}
    # represent each family member as a sorted tuple of secant indices
    return sorted(tuple(sorted(sidx0[s] for s in f)) for f in fam)


def find_secants():
    """The 63 secant lines of the unital (4-point intersections)."""
    pts = build_unital_points()
    secants = set()
    for i, j in itertools.combinations(range(28), 2):
        line_pts = set()
        p, q = pts[i], pts[j]
        for lam in ELEMS:
            v = tuple(gadd(p[t], gmul(lam, q[t])) for t in range(3))
            if v != (ZERO, ZERO, ZERO):
                nv = normalize(v)
                if herm(nv, nv) == ZERO:
                    line_pts.add(nv)
        nq = normalize(q)
        if herm(nq, nq) == ZERO:
            line_pts.add(nq)
        idxs = tuple(sorted(pts.index(x) for x in line_pts))
        assert len(idxs) == 4
        secants.add(idxs)
    assert len(secants) == 63, len(secants)
    return sorted(secants)


def build_unital_points():
    return build_u33.build_unital()


# ---------------------------------------------------------------------------
# Step 2: the Hall-Janko graph as the unique srg completion
# ---------------------------------------------------------------------------

def orbitals(objs, gens_sub):
    """Orbits of the (permutation-induced) action on ordered pairs."""
    index = {o: i for i, o in enumerate(objs)}
    n = len(objs)
    perms = []
    for g in gens_sub:
        perms.append(tuple(index[tuple(sorted(g[x] for x in o))]
                           for o in objs))
    seen = [[False] * n for _ in range(n)]
    orbs = []
    for i in range(n):
        for j in range(n):
            if i != j and not seen[i][j]:
                orb = {(i, j)}
                fr = [(i, j)]
                while fr:
                    (a, b) = fr.pop()
                    for p in perms:
                        c = (p[a], p[b])
                        if c not in orb:
                            orb.add(c)
                            fr.append(c)
                for (a, b) in orb:
                    seen[a][b] = True
                orbs.append(orb)
    return orbs


def cross_orbitals(objs1, objs2, gens_sub):
    index1 = {o: i for i, o in enumerate(objs1)}
    index2 = {o: i for i, o in enumerate(objs2)}
    perms1, perms2 = [], []
    for g in gens_sub:
        perms1.append(tuple(index1[tuple(sorted(g[x] for x in o))]
                            for o in objs1))
        perms2.append(tuple(index2[tuple(sorted(g[x] for x in o))]
                            for o in objs2))
    seen = [[False] * len(objs2) for _ in range(len(objs1))]
    orbs = []
    for i in range(len(objs1)):
        for j in range(len(objs2)):
            if not seen[i][j]:
                orb = {(i, j)}
                fr = [(i, j)]
                while fr:
                    (a, b) = fr.pop()
                    for p1, p2 in zip(perms1, perms2):
                        c = (p1[a], p2[b])
                        if c not in orb:
                            orb.add(c)
                            fr.append(c)
                for (a, b) in orb:
                    seen[a][b] = True
                orbs.append(orb)
    return orbs


def main():
    rng = random.Random(20260711)
    data = build_u33.main()
    group = data["group"]
    letters = data["letters"]
    gens28 = [letters["e1"], letters["e2"], letters["e3"]]

    secants = find_secants()
    fam36 = find_36_family(group, secants, rng)
    print("36-family (21-secant sets):", len(fam36), " secants:", len(secants))

    # vertex layout: 0..35 family members, 36..98 secants, 99 = *
    fidx = {f: i for i, f in enumerate(fam36)}
    sidx = {s: 36 + i for i, s in enumerate(secants)}
    sidx0 = {s: i for i, s in enumerate(secants)}

    def sec_img(g, s):
        return tuple(sorted(g[x] for x in s))

    def vperm(g):
        # permutation of the 100 vertices induced by g in U33
        sperm = {i: sidx0[sec_img(g, s)] for s, i in sidx0.items()}
        p = [0] * N
        for f, i in fidx.items():
            p[i] = fidx[tuple(sorted(sperm[x] for x in f))]
        for s, i in sidx.items():
            p[i] = 36 + sperm[sidx0[s]]
        p[STAR] = STAR
        return tuple(p)

    # orbitals of U33 on the parts (objects act through secant indices)
    def obj_perms(objs, kind):
        out = []
        index = {o: i for i, o in enumerate(objs)}
        for g in gens28:
            sperm = {i: sidx0[sec_img(g, s)] for s, i in sidx0.items()}
            if kind == "sec":
                out.append(tuple(index[sec_img(g, o)] for o in objs))
            else:
                out.append(tuple(index[tuple(sorted(sperm[x] for x in o))]
                                 for o in objs))
        return out

    def orbitals2(objs, kind):
        perms = obj_perms(objs, kind)
        n = len(objs)
        seen = [[False] * n for _ in range(n)]
        orbs = []
        for i in range(n):
            for j in range(n):
                if i != j and not seen[i][j]:
                    orb = {(i, j)}
                    fr = [(i, j)]
                    while fr:
                        (a, b) = fr.pop()
                        for pp in perms:
                            c = (pp[a], pp[b])
                            if c not in orb:
                                orb.add(c)
                                fr.append(c)
                    for (a, b) in orb:
                        seen[a][b] = True
                    orbs.append(orb)
        return orbs

    def cross_orbitals2(objs1, kind1, objs2, kind2):
        p1s = obj_perms(objs1, kind1)
        p2s = obj_perms(objs2, kind2)
        seen = [[False] * len(objs2) for _ in range(len(objs1))]
        orbs = []
        for i in range(len(objs1)):
            for j in range(len(objs2)):
                if not seen[i][j]:
                    orb = {(i, j)}
                    fr = [(i, j)]
                    while fr:
                        (a, b) = fr.pop()
                        for pp1, pp2 in zip(p1s, p2s):
                            c = (pp1[a], pp2[b])
                            if c not in orb:
                                orb.add(c)
                                fr.append(c)
                    for (a, b) in orb:
                        seen[a][b] = True
                    orbs.append(orb)
        return orbs

    hh = orbitals2(fam36, "fam")
    ss = orbitals2(secants, "sec")
    hs = cross_orbitals2(fam36, "fam", secants, "sec")
    print("orbital sizes: 36x36", sorted(len(o) for o in hh),
          " 63x63", sorted(len(o) for o in ss),
          " 36x63", sorted(len(o) for o in hs))

    def try_completion(hh_pick, hs_pick, ss_pick):
        nbrs = [set() for _ in range(N)]
        for i in range(36):
            nbrs[STAR].add(i)
            nbrs[i].add(STAR)
        for orb in hh_pick:
            for (a, b) in orb:
                nbrs[a].add(b)
                nbrs[b].add(a)
        for orb in hs_pick:
            for (a, b) in orb:
                nbrs[a].add(36 + b)
                nbrs[36 + b].add(a)
        for orb in ss_pick:
            for (a, b) in orb:
                nbrs[36 + a].add(36 + b)
                nbrs[36 + b].add(36 + a)
        if any(len(nbrs[v]) != 36 for v in range(N)):
            return None
        for u in range(N):
            for v in range(u + 1, N):
                c = len(nbrs[u] & nbrs[v])
                if v in nbrs[u]:
                    if c != 14:
                        return None
                else:
                    if c != 12:
                        return None
        return [frozenset(x) for x in nbrs]

    result = None
    hh_opts = [combo for r in range(1, len(hh) + 1)
               for combo in itertools.combinations(hh, r)
               if sum(len(o) for o in combo) == 36 * 14]
    hs_opts = [combo for r in range(1, len(hs) + 1)
               for combo in itertools.combinations(hs, r)
               if sum(len(o) for o in combo) == 36 * 21]
    ss_opts = [combo for r in range(1, len(ss) + 1)
               for combo in itertools.combinations(ss, r)
               if sum(len(o) for o in combo) == 63 * 24]
    print("candidate unions:", len(hh_opts), len(hs_opts), len(ss_opts))
    for hh_pick in hh_opts:
        for hs_pick in hs_opts:
            for ss_pick in ss_opts:
                r = try_completion(hh_pick, hs_pick, ss_pick)
                if r is not None:
                    result = r
                    break
            if result:
                break
        if result:
            break
    assert result is not None, "no srg completion found"
    nbrs = result
    print("srg(100, 36, 14, 12) completed and verified")

    j1, j2_, j3 = (vperm(g) for g in gens28)
    for g in (j1, j2_, j3):
        for u in range(N):
            assert {g[v] for v in nbrs[u]} == set(nbrs[g[u]]), "not an automorphism"
    print("induced U33 generators preserve the graph; signs:",
          sign_of(j1), sign_of(j2_), sign_of(j3))

    # ------------------------------------------------------------------
    # Step 3: a generator moving *, and the outer involution
    # ------------------------------------------------------------------
    from build_hs import find_automorphism, propagate, forced_steps

    j4 = None
    for _ in range(400):
        pre = {STAR: rng.randrange(99)}
        g = find_automorphism(nbrs, rng, prescribed=pre)
        if g is not None:
            j4 = g
            break
    assert j4 is not None, "no automorphism moving * found"
    for u in range(N):
        assert {j4[v] for v in nbrs[u]} == set(nbrs[j4[u]])
    print("j4 found: sign", sign_of(j4))

    # the whole-group U33 word table transfers to the 100-vertex action
    all_words28 = data["all_words"]
    u33_100 = {}
    for p28, w in all_words28.items():
        u33_100[vperm(p28)] = w
    stab_star = sorted(u33_100)
    assert len(stab_star) == 6048

    # orbit of * under the four generators
    orbit = {STAR}
    frontier = [STAR]
    for gset in [(j1, j2_, j3, j4, pinv(j4))]:
        while frontier:
            x = frontier.pop()
            for g in gset:
                if g[x] not in orbit:
                    orbit.add(g[x])
                    frontier.append(g[x])
    assert orbit == set(range(N)), len(orbit)
    print("orbit of * under <a,b,c,d> is all 100 vertices"
          " => |G| >= 100 * 6048 = 604800")

    # ------------------------------------------------------------------
    # Step 4: stabilizer chain discovery with pin-certifiable bounds
    # ------------------------------------------------------------------
    def candidates(v, fixed):
        cands = set(range(N)) - set(fixed.values())
        for u, iu in fixed.items():
            if v in nbrs[u]:
                cands &= nbrs[iu]
            else:
                cands -= nbrs[iu] | {iu}
        cands.add(fixed.get(v, None)) if v in fixed else None
        return cands

    def stab_of(elems, pts):
        return [g for g in elems if all(g[p] == p for p in pts)]

    base = [STAR, 0]
    stab2 = stab_of(stab_star, [0])
    print("stab(*, fam-vertex 0):", len(stab2), "= 168")
    # orbits of the two-point stabilizer on the rest
    def orbits_of(elems, pts):
        left = set(range(N)) - set(pts)
        orbs = []
        while left:
            x = min(left)
            orb = {x}
            fr = [x]
            while fr:
                y = fr.pop()
                for g in elems:
                    if g[y] not in orb:
                        orb.add(g[y])
                        fr.append(g[y])
            orbs.append(sorted(orb))
            left -= orb
        return orbs

    fixed = {STAR: STAR, 0: 0}
    chain = [(STAR, 100), (0, 36)]
    stab = stab2
    while len(stab) > 1:
        orbs = orbits_of(stab, list(fixed))
        # prefer a level whose ambient candidate set equals the orbit
        pick = None
        for orb in sorted(orbs, key=len, reverse=True):
            v = orb[0]
            cand = candidates(v, fixed)
            if cand == set(orb):
                pick = (v, orb)
                break
        if pick is None:
            break  # switch to the explicit-list tail
        v, orb = pick
        chain.append((v, len(orb)))
        fixed[v] = v
        stab = stab_of(stab, [v])
        print(f"  level: fix {v}, orbit {len(orb)}, stab {len(stab)}")
    prod = 1
    for (_, s) in chain:
        prod *= s
    print("chain:", chain, " product =", prod,
          " remaining stabilizer:", len(stab))
    assert prod * len(stab) == 604800

    # explicit-list tail: enumerate ALL adjacency-preserving completions of
    # the partial base and record their signs; the group elements are the
    # even ones
    completions = propagate(nbrs, list(fixed))
    print("base-fixing completions:", len(completions),
          " signs:", [sign_of(c) for c in completions])
    even_comps = [c for c in completions if sign_of(c) == 1]
    assert sorted(even_comps) == sorted(stab), \
        "even completions differ from the group stabilizer"
    print("even completions = the", len(stab), "group stabilizer elements")
    tau = next((c for c in completions if sign_of(c) == -1), None)

    # ------------------------------------------------------------------
    # Step 5: word tables
    # ------------------------------------------------------------------
    letters100 = {"a": j1, "aInv": pinv(j1), "b": j2_, "bInv": pinv(j2_),
                  "c": j3, "cInv": pinv(j3), "d": j4, "dInv": pinv(j4)}

    # level 1: BFS over the eight letters, * -> x
    l1_words = {STAR: []}
    frontier = [STAR]
    while frontier:
        nxt = []
        for x in frontier:
            for lname, lp in letters100.items():
                y = lp[x]
                if y not in l1_words:
                    l1_words[y] = l1_words[x] + [lname]
                    nxt.append(y)
        frontier = nxt
    assert sorted(l1_words) == list(range(N))

    # levels 2/3 + the secant orbit table: words in a,b,c (U33 elements)
    def u33_letter_word(w28):
        # U33 words use letters e1..e3Inv; rename to a..cInv
        ren = {"e1": "a", "e1Inv": "aInv", "e2": "b", "e2Inv": "bInv",
               "e3": "c", "e3Inv": "cInv"}
        return [ren[l] for l in w28]

    by_len = sorted(u33_100.items(), key=lambda kv: len(kv[1]))
    l2_words = {}
    for p, w in by_len:
        x = p[0]
        if x not in l2_words:
            l2_words[x] = u33_letter_word(w)
    assert sorted(l2_words) == list(range(36))

    l3_words = {}
    for p, w in by_len:
        if p[0] == 0:
            x = p[38]
            if x not in l3_words:
                l3_words[x] = u33_letter_word(w)
    orb42 = sorted(l3_words)
    assert len(orb42) == 42
    assert candidates(38, {STAR: STAR, 0: 0}) == set(orb42)

    sec_words = {}
    for p, w in by_len:
        x = p[36]
        if x not in sec_words:
            sec_words[x] = u33_letter_word(w)
    assert sorted(sec_words) == list(range(36, 99))

    # the four tail-stabilizer elements, as words
    tail_words = [u33_letter_word(u33_100[p]) for p in sorted(stab)]

    # minimal pin constraints for the 42-orbit bound at level 3
    def pin_constraints(v, fixed_pts, target_set):
        cur = set(range(N))
        mems, notmems, excl = [], [], []
        used = set()
        while True:
            excl = [u for u in fixed_pts if u in cur and u not in target_set]
            leftover = cur - set(excl) - target_set
            if not leftover:
                return mems, notmems, excl
            best = None
            for u in fixed_pts:
                if u in used:
                    continue
                if v in nbrs[u]:
                    red = cur & nbrs[u]
                    kind = "mem"
                else:
                    red = cur - (nbrs[u] | {u})
                    kind = "not"
                if len(red) < len(cur) and (best is None
                                            or len(red) < len(best[0])):
                    best = (red, u, kind)
            assert best is not None, "pin failed"
            cur, u, kind = best
            used.add(u)
            (mems if kind == "mem" else notmems).append(u)

    l3_pin = pin_constraints(38, [STAR, 0], set(orb42))
    print("level-3 pin constraints:", l3_pin)

    # ------------------------------------------------------------------
    # Step 6: emit Lean files
    # ------------------------------------------------------------------
    (J2DIR / "Certificates").mkdir(parents=True, exist_ok=True)
    gen_permutations((j1, j2_, j3, j4))
    gen_graph(nbrs, orb42)
    gen_chain(l1_words, l2_words, l3_words, sec_words, tail_words, orb42)
    gen_final(nbrs, sorted(stab), completions)
    gen_families(secants, fam36, gens28, data)
    print("wrote generated Lean files under", J2DIR)

    return dict(data=data, fam36=fam36, secants=secants, nbrs=nbrs,
                gens100=(j1, j2_, j3, j4), vperm=vperm, rng=rng,
                chain=chain, fixed=fixed, stab_tail=sorted(stab),
                completions=completions, tau=tau, u33_100=u33_100,
                l1_words=l1_words, l2_words=l2_words, l3_words=l3_words,
                sec_words=sec_words, tail_words=tail_words, orb42=orb42,
                l3_pin=l3_pin, gens28=gens28)


HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_j2.py`.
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


def formperm_product(p, n=100):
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


def fin_lit(pts, n=100):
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


def gen_permutations(gens):
    names = ["j2a", "j2b", "j2c", "j2d"]
    docs = ["first", "second", "third", "fourth"]
    body = []
    for nm, doc, g in zip(names, docs, gens):
        body.append(f"""
/-- The {doc} generator{" (moves `*`)" if nm == "j2d" else
        " (a `U33` generator acting on the 100 vertices, fixing `*`)"}. -/
def {nm} : Perm100 :=
  {formperm_product(g)}
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import FiniteSimpleGroups.Sporadic.HS.Basic

/-!
# Explicit degree-100 permutations for J2

The first three generators are the `U33` generators acting on the 100
vertices of the Hall-Janko graph (on the 36-member family and the 63
secants by the subset actions, fixing `* = 99`).  The fourth generator is
an (even) automorphism of the graph moving `*`, found by
`scripts/build_j2.py`.  They are input data for certificates, not trusted
mathematical facts: Lean re-verifies the order and graph certificates.
-/

namespace Sporadic
{"".join(body)}
end Sporadic
"""
    (J2DIR / "Permutations.lean").write_text(text)


def gen_graph(nbrs, orb42):
    entries = ",\n".join("    " + fin_lit(nbrs[v]) for v in range(N))
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.GeneratedSubgroup

/-!
# The Hall-Janko graph certificate workspace

The neighbour table below is the Hall-Janko graph `srg(100, 36, 14, 12)`
built on the `U33` layer: vertices `0..35` are the members of the
36-element family of 21-secant sets, `36 + i` is the `i`-th secant of the
Hermitian unital, and `99` is the extra vertex `*`; `*` is adjacent to the
36 family members, and the remaining adjacencies are the unique
`U33`-invariant strongly regular completion.  Its automorphism group is
`J2:2`.

The data is generated by `scripts/build_j2.py`; it is not trusted: Lean
checks the finite claims recorded here, including the neighbour-map
certificates for all four generators.
-/

namespace Sporadic
namespace J2Certificates
namespace Graph

set_option maxRecDepth 40000 in
/-- The neighbour list of each vertex (proof-free `getD` indexing). -/
def nbrsList : List (Finset (Fin 100)) :=
  [
{entries}
  ]

set_option maxRecDepth 400000 in
theorem nbrsList_length : nbrsList.length = 100 := by
  decide

/-- The neighbours of a vertex. -/
def nbrs (v : Fin 100) : Finset (Fin 100) :=
  nbrsList.getD v.1 ∅

/-- A permutation maps neighbour sets to neighbour sets. -/
def PreservesNbrs (g : Perm100) : Prop :=
  ∀ v : Fin 100, (nbrs v).image g = nbrs (g v)
"""
    for nm in ("j2a", "j2b", "j2c", "j2d"):
        text += f"""
set_option maxHeartbeats 25600000 in
-- The 100-vertex neighbour-map certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Lean verifies the neighbour-map certificate for `{nm}`. -/
theorem {nm}_preserves_nbrs : PreservesNbrs {nm} := by
  intro v
  revert v
  decide +kernel
"""
    text += f"""
theorem PreservesNbrs.one : PreservesNbrs (1 : Perm100) := by
  intro v
  simp

theorem PreservesNbrs.mul {{g h : Perm100}}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs.inv {{g : Perm100}}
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
theorem J2_preserves_nbrs (g : J2) : PreservesNbrs g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesNbrs x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact j2a_preserves_nbrs
      · exact j2b_preserves_nbrs
      · exact j2c_preserves_nbrs
      · exact j2d_preserves_nbrs)
    PreservesNbrs.one
    (fun x y _ _ hx hy => PreservesNbrs.mul hx hy)
    (fun x _ hx => PreservesNbrs.inv hx)
    g.2

/-! ## Transport lemmas for propagation -/

/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : Perm100) (hpres : PreservesNbrs π)
    {{u u' v : Fin 100}} (hu : π u = u') (hv : v ∈ nbrs u) : π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : Perm100) (hpres : PreservesNbrs π)
    {{u u' v : Fin 100}} (hu : π u = u') (hv : v ∉ nbrs u) : π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-- Distinct points have distinct images. -/
theorem ne_of_value (π : Perm100) {{u w e : Fin 100}}
    (hu : π u = e) (hne : w ≠ u) : π w ≠ e := fun h =>
  hne (π.injective (h.trans hu.symm))

/-! ## Structural pins used by the stabilizer chain -/

/-- The 36 family vertices. -/
def famVertices : Finset (Fin 100) :=
  {fin_lit(list(range(36)))}

/-- The 42-vertex level-three orbit. -/
def orb42Set : Finset (Fin 100) :=
  {fin_lit(orb42)}

set_option maxRecDepth 400000 in
/-- The neighbours of `*` are exactly the 36 family vertices. -/
theorem nbrs_star : nbrs 99 = famVertices := by
  decide

set_option maxHeartbeats 3200000 in
-- The 100-vertex pin certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The 42-point level-three orbit pin. -/
theorem pin_orb42 :
    ∀ w : Fin 100, w ∉ nbrs 99 → w ≠ 99 → w ∉ nbrs 0 → w ≠ 0 →
      w ∈ orb42Set := by
  decide

set_option maxRecDepth 400000 in
/-- Adjacency is symmetric (in the direction the chain needs). -/
theorem mem_nbrs_symm :
    ∀ u v : Fin 100, u ∈ nbrs v → v ∈ nbrs u := by
  decide +kernel

set_option maxHeartbeats 51200000 in
-- The 100x100 diameter-two certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Any two distinct non-adjacent vertices have a common neighbour. -/
theorem common_nbr_exists :
    ∀ u v : Fin 100, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 100, w ∈ nbrs u ∧ w ∈ nbrs v := by
  decide +kernel

set_option maxHeartbeats 51200000 in
-- The 100x100 complement certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Any two adjacent vertices have a common non-neighbour distinct from
both. -/
theorem common_non_nbr_exists :
    ∀ u v : Fin 100, v ∈ nbrs u →
      ∃ w : Fin 100, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v := by
  decide +kernel

end Graph
end J2Certificates
end Sporadic
"""
    (J2DIR / "Certificates" / "Graph.lean").write_text(text)


def gen_chain(l1_words, l2_words, l3_words, sec_words, tail_words, orb42):
    tail_lits = ",\n".join("    " + fmt_word(w) for w in tail_words)
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.Certificates.Words
import FiniteSimpleGroups.Sporadic.J2.Certificates.Graph

/-!
# Stabilizer-chain certificates

Verified data for the cardinality route with base `*(99), 0, 38` and orbit
sizes `100, 36, 42`, and a four-element final stabilizer:

* the orbit of `*` has size `100` (BFS words over all four generators);
* the stabilizer of `*` moves the family vertex `0` through the 36 family
  vertices (= the neighbours of `*`; words in the `U33` letters);
* the stabilizer of `*, 0` moves the secant vertex `38` through a
  42-vertex orbit, pinned by the graph certificate `pin_orb42`;
* the stabilizer of the full base has exactly the four listed elements
  (`FinalStabilizer.lean` bounds it above; `tailWordList` below bounds it
  below).

`secantWord` (fixing `*`, moving `36` through the 63 secant vertices) is
used by the rank-3 simplicity argument.
-/

namespace Sporadic
namespace J2Certificates
namespace StabilizerChain

open Graph

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product : 100 * 36 * 42 * 4 = 604800 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `*` to `x`. -/
def levelOneWord (x : Fin 100) : Word :=
  match x.val with
{word_table(l1_words)}

/-- Words fixing `*` and sending `0` to any family vertex. -/
def levelTwoWord (x : Fin 100) : Word :=
  match x.val with
{word_table(l2_words)}

/-- Words fixing `*, 0` and sending `38` through its 42-vertex orbit. -/
def levelThreeWord (x : Fin 100) : Word :=
  match x.val with
{word_table(l3_words)}

/-- Words fixing `*` and sending `36` to any secant vertex. -/
def secantWord (x : Fin 100) : Word :=
  match x.val with
{word_table(sec_words)}

/-- The four final-stabilizer words. -/
def tailWordList : List Word :=
  [
{tail_lits}
  ]

set_option maxRecDepth 400000 in
/-- The first-step certificate words send `*` to every vertex. -/
theorem levelOneWord_maps_star_all :
    ∀ x : Fin 100, (Word.eval (levelOneWord x)) (99 : Fin 100) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words fix `*`. -/
theorem levelTwoWord_fixes_99_all :
    ∀ x : Fin 100, x ∈ nbrs 99 →
      (Word.eval (levelTwoWord x)) (99 : Fin 100) = 99 := by
  decide

set_option maxRecDepth 400000 in
/-- The second-step certificate words send `0` to the requested vertex. -/
theorem levelTwoWord_maps_0_all :
    ∀ x : Fin 100, x ∈ nbrs 99 →
      (Word.eval (levelTwoWord x)) (0 : Fin 100) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `*`. -/
theorem levelThreeWord_fixes_99_all :
    ∀ x : Fin 100, x ∈ orb42Set →
      (Word.eval (levelThreeWord x)) (99 : Fin 100) = 99 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `0`. -/
theorem levelThreeWord_fixes_0_all :
    ∀ x : Fin 100, x ∈ orb42Set →
      (Word.eval (levelThreeWord x)) (0 : Fin 100) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The third-step certificate words send `38` to the requested vertex. -/
theorem levelThreeWord_maps_38_all :
    ∀ x : Fin 100, x ∈ orb42Set →
      (Word.eval (levelThreeWord x)) (38 : Fin 100) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The secant words fix `*`. -/
theorem secantWord_fixes_99_all :
    ∀ x : Fin 100, x ∉ nbrs 99 → x ≠ 99 →
      (Word.eval (secantWord x)) (99 : Fin 100) = 99 := by
  decide

set_option maxRecDepth 400000 in
/-- The secant words send `36` to the requested vertex. -/
theorem secantWord_maps_36_all :
    ∀ x : Fin 100, x ∉ nbrs 99 → x ≠ 99 →
      (Word.eval (secantWord x)) (36 : Fin 100) = x := by
  decide

set_option maxRecDepth 400000 in
theorem tailWordList_length : tailWordList.length = 4 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `*`. -/
theorem tailWordList_fixes_99 :
    ∀ w ∈ tailWordList, (Word.eval w) (99 : Fin 100) = 99 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `0`. -/
theorem tailWordList_fixes_0 :
    ∀ w ∈ tailWordList, (Word.eval w) (0 : Fin 100) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The tail words fix `38`. -/
theorem tailWordList_fixes_38 :
    ∀ w ∈ tailWordList, (Word.eval w) (38 : Fin 100) = 38 := by
  decide

set_option maxHeartbeats 1600000 in
-- The pairwise-distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The evaluations of the four tail words are pairwise distinct. -/
theorem tailWordList_evals_nodup :
    (tailWordList.map Word.eval).Nodup := by
  decide

end StabilizerChain
end J2Certificates
end Sporadic
"""
    (J2DIR / "Certificates" / "StabilizerChain.lean").write_text(text)


def gen_final(nbrs, stab_tail, completions):
    from build_hs import forced_steps

    base = {STAR: STAR, 0: 0, 38: 38}

    # build the split tree: shared forced prefix, then recursive splits
    lemmas = []
    kcount = [0]

    def emit_steps(steps, hname, proof, indent):
        for (v, target, mems, notmems, excl) in steps:
            kcount[0] += 1
            k = kcount[0]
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
            assert len(hyps) <= 6
            stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 100,", "      ",
                              tail=f" → w = {target} := by")
            lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n  decide\n")
            body = wrap_chain(args, "", f"{indent}  stepQ_{k} _", indent + "    ")
            proof.append(f"{indent}have hv{v} : π {v} = {target} :=\n{body}")
            hname[v] = (f"hv{v}", str(target))

    # recursively explore: forced steps, then split on the best vertex
    leaves = []

    def explore(images, hname, proof, indent, depth):
        img = dict(images)
        # forced steps (with certificates) as far as possible
        steps, img2 = forced_steps_partial(nbrs, img)
        emit_steps(steps, hname, proof, indent)
        img = img2
        if len(img) == N:
            leaves.append((tuple(img[v] for v in __import__("builtins")
                                 .range(N)), proof, indent, dict(hname)))
            return
        # split on the vertex with the smallest candidate set
        best_v, best_c = None, None
        for v in range(N):
            if v in img:
                continue
            cands = set(range(N)) - set(img.values())
            for u, iu in img.items():
                if v in nbrs[u]:
                    cands &= nbrs[iu]
                else:
                    cands -= nbrs[iu] | {iu}
            if best_c is None or len(cands) < len(best_c):
                best_v, best_c = v, cands
        cands = sorted(best_c)
        # split certificate: constraints pin π best_v into cands
        mems, notmems, excl = pin_constraints_general(
            nbrs, best_v, img, set(cands))
        kcount[0] += 1
        k = kcount[0]
        hyps, args = [], []
        for u in mems:
            hyps.append(f"w ∈ nbrs {hname[u][1]}")
            args.append(f"(mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in notmems:
            hyps.append(f"w ∉ nbrs {hname[u][1]}")
            args.append(f"(not_mem_nbrs_map π hpres {hname[u][0]} (by decide))")
        for u in excl:
            hyps.append(f"w ≠ {hname[u][1]}")
            args.append(f"(ne_of_value π {hname[u][0]} (by decide))")
        assert len(hyps) <= 6, len(hyps)
        concl = " ∨ ".join(f"w = {c}" for c in cands)
        stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 100,", "      ",
                          tail=f" → {concl} := by")
        lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n  decide\n")
        body = wrap_chain(args, "", f"{indent}  stepQ_{k} (π {best_v})",
                          indent + "    ")
        proof.append(f"{indent}have hsplit{depth} : "
                     + " ∨ ".join(f"π {best_v} = {c}" for c in cands)
                     + f" :=\n{body}")
        pat = " | ".join(f"hv{best_v}" for _ in cands)
        proof.append(f"{indent}rcases hsplit{depth} with {pat}")
        branches = []
        for c in cands:
            bproof = []
            hn = dict(hname)
            hn[best_v] = (f"hv{best_v}", str(c))
            img2b = dict(img)
            img2b[best_v] = c
            explore(img2b, hn, bproof, indent + "  ", depth + 1)
            branches.append(bproof)
        proof.append((indent, branches))

    def verify_cert(nbrs_, img, mems, notmems, excl, targets):
        """The emitted Lean implication must hold standalone over Fin N."""
        for w in range(N):
            if all(w in nbrs_[img[u]] for u in mems) \
                    and all(w not in nbrs_[img[u]] for u in notmems) \
                    and all(w != img[u] for u in excl) \
                    and w not in targets:
                return False
        return True

    def lean_pin(nbrs_, v, img, known, target_set, budget):
        """Greedy hypothesis selection with the emitted (Lean) semantics:
        a `not` hypothesis removes only `nbrs (img u)`, never `img u`
        itself; explicit exclusions handle the image points."""
        mems, notmems = [], []
        used = set()
        while True:
            lean_cur = set(range(N))
            for u in mems:
                lean_cur &= nbrs_[img[u]]
            for u in notmems:
                lean_cur -= nbrs_[img[u]]
            excl = [u for u in known
                    if img[u] in lean_cur and img[u] not in target_set]
            leftover = lean_cur - {img[u] for u in excl} - target_set
            if not leftover and len(mems) + len(notmems) + len(excl) <= budget:
                return mems, notmems, excl
            best = None
            for u in known:
                if u in used:
                    continue
                if v in nbrs_[u]:
                    red = lean_cur & nbrs_[img[u]]
                    kind = "mem"
                else:
                    red = lean_cur - nbrs_[img[u]]
                    kind = "not"
                if len(red) < len(lean_cur) and (best is None
                                                 or len(red) < len(best[0])):
                    best = (red, u, kind)
            if best is None or len(mems) + len(notmems) >= budget - 1:
                return None
            _, u, kind = best
            used.add(u)
            (mems if kind == "mem" else notmems).append(u)

    def forced_steps_partial(nbrs_, images):
        try:
            steps, img = forced_steps(nbrs_, images)
            for (v, target, mems, notmems, excl) in steps:
                assert verify_cert(nbrs_, img, mems, notmems, excl, {target})
            return steps, img
        except AssertionError:
            pass
        # partial version: stop when stuck
        img = dict(images)
        steps = []
        progress = True
        while progress and len(img) < N:
            progress = False
            for v in range(N):
                if v in img:
                    continue
                known = list(img)
                cands = set(range(N)) - set(img.values())
                for u in known:
                    if v in nbrs_[u]:
                        cands &= nbrs_[img[u]]
                    else:
                        cands -= nbrs_[img[u]] | {img[u]}
                if len(cands) != 1:
                    continue
                target = next(iter(cands))
                res = lean_pin(nbrs_, v, img, known, {target}, 6)
                if res is None:
                    continue
                mems, notmems, excl = res
                assert verify_cert(nbrs_, img, mems, notmems, excl, {target}), \
                    ("invalid step certificate", v, target)
                steps.append((v, target, mems, notmems, excl))
                img[v] = target
                progress = True
                break
        return steps, img

    def pin_constraints_general(nbrs_, v, img, target_set):
        res = lean_pin(nbrs_, v, img, list(img), target_set, 5)
        assert res is not None, "split pin failed"
        mems, notmems, excl = res
        assert verify_cert(nbrs_, img, mems, notmems, excl, target_set), \
            ("invalid split certificate", v)
        return mems, notmems, excl

    hname0 = {STAR: ("h99", "99"), 0: ("h0", "0"), 38: ("h38", "38")}
    proof0 = []
    explore(dict(base), hname0, proof0, "  ", 0)

    # flatten the proof tree into text with rcases bullets
    stab_sorted = stab_tail
    q_index = {p: i for i, p in enumerate(stab_sorted)}

    def leaf_ending(perm, hname, indent):
        lines = []
        if sign_of(perm) == -1:
            lines.append(f"{indent}exfalso")
            lines.append(f"{indent}have hodd : π = oddComp{oddindex[perm]} := by")
            lines.append(f"{indent}  apply Equiv.ext")
            lines.append(f"{indent}  intro x")
            lines.append(f"{indent}  fin_cases x")
            for x in range(N):
                lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
            lines.append(f"{indent}rw [hodd, oddComp{oddindex[perm]}_sign] at hsign")
            lines.append(f"{indent}exact absurd hsign (by decide)")
        else:
            i = q_index[perm]
            ors = []
            for k in range(4):
                ors.append("Or.inl" if k == i else "Or.inr")
            # build the right injection chain
            inj = ""
            for k in range(i):
                inj += "Or.inr ("
            inj += "Or.inl" if i < 3 else ""
            lines.append(f"{indent}have heq : π = tailComp{i} := by")
            lines.append(f"{indent}  apply Equiv.ext")
            lines.append(f"{indent}  intro x")
            lines.append(f"{indent}  fin_cases x")
            for x in range(N):
                lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
            if i == 0:
                lines.append(f"{indent}exact Or.inl heq")
            elif i == 1:
                lines.append(f"{indent}exact Or.inr (Or.inl heq)")
            elif i == 2:
                lines.append(f"{indent}exact Or.inr (Or.inr (Or.inl heq))")
            else:
                lines.append(f"{indent}exact Or.inr (Or.inr (Or.inr heq))")
        return lines

    oddindex = {}
    odd_defs = []
    for c in completions:
        if sign_of(c) == -1:
            oddindex[c] = len(oddindex)
    for c, i in oddindex.items():
        odd_defs.append(f"""
/-- Odd completion {i} (an element of `J2:2 \\\\ J2`). -/
def oddComp{i} : Perm100 :=
  {formperm_product(c)}

set_option maxRecDepth 400000 in
theorem oddComp{i}_sign : Equiv.Perm.sign oddComp{i} = -1 := by
  decide
""")
    tail_defs = []
    for i, p in enumerate(stab_sorted):
        tail_defs.append(f"""
/-- Final-stabilizer element {i}. -/
def tailComp{i} : Perm100 :=
  {formperm_product(p)}
""")

    def render(proof, out):
        for item in proof:
            if isinstance(item, str):
                out.append(item)
            else:
                indent, branches = item
                for b in branches:
                    out.append(f"{indent}·")
                    sub = []
                    render(b, sub)
                    # indent branch content by two more spaces handled already
                    out.extend(sub)

    # leaves were collected during explore; attach endings at leaf positions
    # instead: re-render with endings — the explore stored leaves in order,
    # and each leaf's proof list is the branch list; append endings there
    for (perm, proof, indent, hname) in leaves:
        proof.extend(leaf_ending(perm, hname, indent))

    body_lines = []
    render(proof0, body_lines)
    body = "\n".join(body_lines)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.Certificates.Graph

/-!
# The final stabilizer certificate

This file proves that an even degree-100 permutation preserving the
Hall-Janko neighbour map and fixing the base `99, 0, 38` is one of the
four listed elements of the group stabilizer.  The full automorphism group
of the graph is `J2:2`: the eight adjacency-preserving completions of the
base split into the four (even) group elements and four odd outer
elements, and the parity certificate excludes the latter.

All propagation steps are Lean-checked `decide` certificates generated by
`scripts/build_j2.py`.
-/

namespace Sporadic
namespace J2Certificates
namespace FinalStabilizer

open Graph

-- The propagation step certificates unfold the 100-entry neighbour table.
set_option maxRecDepth 100000
{"".join(tail_defs)}{"".join(odd_defs)}
{chr(10).join(lemmas)}
set_option maxHeartbeats 51200000 in
-- The eight-leaf forced propagation is elaboration-heavy.
/--
Any even degree-100 permutation that preserves the neighbour map and fixes
`99, 0, 38` is one of the four final-stabilizer elements.
-/
theorem fixed_base_cases (π : Perm100)
    (hpres : PreservesNbrs π) (hsign : Equiv.Perm.sign π = 1)
    (h99 : π 99 = 99) (h0 : π 0 = 0) (h38 : π 38 = 38) :
    π = tailComp0 ∨ π = tailComp1 ∨ π = tailComp2 ∨ π = tailComp3 := by
{body}

set_option maxRecDepth 400000 in
/-- The first tail element is the identity. -/
theorem tailComp0_eq_one : tailComp0 = 1 := by
  apply Equiv.ext
  decide

end FinalStabilizer
end J2Certificates
end Sporadic
"""
    (J2DIR / "Certificates" / "FinalStabilizer.lean").write_text(text)
    return len(leaves)


def gen_families(secants, fam36, gens28, data):
    letters = data["letters"]

    def sec_img(g, s):
        return tuple(sorted(g[x] for x in s))

    sec_lits = ",\n".join(
        "    " + fin_lit(s, n=28) for s in secants)
    fam_lits = []
    for f in fam36:
        secs = ["{" + ", ".join(str(x) for x in secants[i]) + "}"
                for i in f]
        lit = wrap_chain(secs, ",", "    ({", "      ",
                         tail="} : Finset (Finset (Fin 28)))", width=94)
        fam_lits.append(lit)
    fam_body = ",\n".join(fam_lits)

    # index tables for the six letters on both families
    sidx = {s: i for i, s in enumerate(secants)}
    fidx = {f: i for i, f in enumerate(fam36)}
    letter_perm = {"e1": "u33e1", "e1Inv": "u33e1⁻¹", "e2": "u33e2",
                   "e2Inv": "u33e2⁻¹", "e3": "u33e3", "e3Inv": "u33e3⁻¹"}
    tabs = []
    for lname in ["e1", "e1Inv", "e2", "e2Inv", "e3", "e3Inv"]:
        g = letters[lname]
        sec_tab = [sidx[sec_img(g, s)] for s in secants]
        fam_tab = []
        for f in fam36:
            imgf = tuple(sorted(sidx[sec_img(g, secants[i])] for i in f))
            fam_tab.append(fidx[imgf])
        tabs.append((lname, sec_tab, fam_tab))

    def idxlist(nums, ty):
        toks = [str(x) for x in nums]
        return wrap_chain(toks, ",", "  [", "   ", tail="]")

    parts = [f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.U33.Basic

/-!
# The two U33-invariant families behind the Hall-Janko graph

The 63 secants of the Hermitian unital (4-point subsets of `Fin 28`) and
the 36-member family of 21-secant sets (the L2(7)-invariant secant sets,
one `U33`-orbit).  `U33` acts on both by taking images; the block-index
certificates below make these actions available to the Lean-side
construction of the 100-vertex representation `χ : U33 →* Perm100`.
-/

namespace Sporadic
namespace J2Certificates
namespace Families

open U33

/-- The 63 secants. -/
def secantList : List (Finset (Fin 28)) :=
  [
{sec_lits}
  ]

set_option maxRecDepth 400000 in
theorem secantList_length : secantList.length = 63 := by
  decide

set_option maxHeartbeats 3200000 in
-- The 63-secant distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
theorem secantList_nodup : secantList.Nodup := by
  decide +kernel

/-- The secant with index `i` (proof-free indexing). -/
def secantAt (i : Fin 63) : Finset (Fin 28) :=
  secantList.getD i.1 ∅

theorem secantAt_eq_getElem (i : Fin 63) :
    secantAt i = secantList[i.1]'(by rw [secantList_length]; exact i.2) := by
  rw [secantAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [secantList_length]; exact i.2)]
  rfl

/-- The secants as a finset. -/
def secants : Finset (Finset (Fin 28)) :=
  secantList.toFinset

theorem secantAt_mem (i : Fin 63) : secantAt i ∈ secants := by
  rw [secants, secantAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_secantList_exists_at {{B : Finset (Fin 28)}}
    (hB : B ∈ secantList) : ∃ i : Fin 63, B = secantAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hB
  have hn' : n < 63 := by rwa [secantList_length] at hn
  exact ⟨⟨n, hn'⟩, (secantAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The 36-member family (each member is a set of 21 secants). -/
def famList : List (Finset (Finset (Fin 28))) :=
  [
{fam_body}
  ]

set_option maxRecDepth 400000 in
theorem famList_length : famList.length = 36 := by
  decide

set_option maxHeartbeats 12800000 in
-- The 36-family distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
theorem famList_nodup : famList.Nodup := by
  decide +kernel

/-- The family member with index `i` (proof-free indexing). -/
def famAt (i : Fin 36) : Finset (Finset (Fin 28)) :=
  famList.getD i.1 ∅

theorem famAt_eq_getElem (i : Fin 36) :
    famAt i = famList[i.1]'(by rw [famList_length]; exact i.2) := by
  rw [famAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [famList_length]; exact i.2)]
  rfl

/-- The family as a finset. -/
def fams : Finset (Finset (Finset (Fin 28))) :=
  famList.toFinset

theorem famAt_mem (i : Fin 36) : famAt i ∈ fams := by
  rw [fams, famAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_famList_exists_at {{F : Finset (Finset (Fin 28))}}
    (hF : F ∈ famList) : ∃ i : Fin 36, F = famAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hF
  have hn' : n < 36 := by rwa [famList_length] at hn
  exact ⟨⟨n, hn'⟩, (famAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The image of a secant under a degree-28 permutation. -/
def secMap (g : Perm28) (s : Finset (Fin 28)) : Finset (Fin 28) :=
  s.image g

/-- The image of a family member. -/
def famMap (g : Perm28) (F : Finset (Finset (Fin 28))) :
    Finset (Finset (Fin 28)) :=
  F.image (secMap g)

@[simp]
theorem secMap_one (s : Finset (Fin 28)) : secMap (1 : Perm28) s = s := by
  ext x
  simp [secMap]

@[simp]
theorem secMap_mul (g h : Perm28) (s : Finset (Fin 28)) :
    secMap (g * h) s = secMap g (secMap h s) := by
  ext x
  simp [secMap]

@[simp]
theorem famMap_one (F : Finset (Finset (Fin 28))) :
    famMap (1 : Perm28) F = F := by
  ext s
  simp [famMap]

@[simp]
theorem famMap_mul (g h : Perm28) (F : Finset (Finset (Fin 28))) :
    famMap (g * h) F = famMap g (famMap h F) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [secMap_mul]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ht)
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [← secMap_mul]
    exact Finset.mem_image_of_mem _ hu

/-- A permutation preserves both families. -/
def PreservesFamilies (g : Perm28) : Prop :=
  ((∀ s ∈ secantList, secMap g s ∈ secants) ∧
    (∀ s ∈ secantList, secMap g⁻¹ s ∈ secants)) ∧
  ((∀ F ∈ famList, famMap g F ∈ fams) ∧
    (∀ F ∈ famList, famMap g⁻¹ F ∈ fams))
"""]
    for (lname, sec_tab, fam_tab) in tabs:
        nm = lname[0].upper() + lname[1:]
        parts.append(f"""
/-- Secant-index certificate for `{letter_perm[lname]}`. -/
def secIdx{nm} : List (Fin 63) :=
{idxlist(sec_tab, 63)}

/-- Family-index certificate for `{letter_perm[lname]}`. -/
def famIdx{nm} : List (Fin 36) :=
{idxlist(fam_tab, 36)}

set_option maxHeartbeats 6400000 in
-- The 63-secant image certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
theorem secMap_{lname} :
    ∀ i : Fin 63, secMap ({letter_perm[lname]}) (secantAt i) =
      secantAt (secIdx{nm}.getD i.1 0) := by
  decide +kernel

set_option maxHeartbeats 12800000 in
-- The 36-family image certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
theorem famMap_{lname} :
    ∀ i : Fin 36, famMap ({letter_perm[lname]}) (famAt i) =
      famAt (famIdx{nm}.getD i.1 0) := by
  decide +kernel
""")
    parts.append("""
theorem forall_sec_of_at (g : Perm28) (idx : List (Fin 63))
    (h : ∀ i : Fin 63, secMap g (secantAt i) = secantAt (idx.getD i.1 0)) :
    ∀ s ∈ secantList, secMap g s ∈ secants := by
  intro s hs
  obtain ⟨i, rfl⟩ := mem_secantList_exists_at hs
  rw [h i]
  exact secantAt_mem _

theorem forall_fam_of_at (g : Perm28) (idx : List (Fin 36))
    (h : ∀ i : Fin 36, famMap g (famAt i) = famAt (idx.getD i.1 0)) :
    ∀ F ∈ famList, famMap g F ∈ fams := by
  intro F hF
  obtain ⟨i, rfl⟩ := mem_famList_exists_at hF
  rw [h i]
  exact famAt_mem _

theorem preservesFamilies_one : PreservesFamilies 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro s hs <;>
    simp only [inv_one, secMap_one, famMap_one] <;>
    exact List.mem_toFinset.mpr hs

theorem mem_secantList_of_mem {s : Finset (Fin 28)} (h : s ∈ secants) :
    s ∈ secantList :=
  List.mem_toFinset.mp h

theorem mem_famList_of_mem {F : Finset (Finset (Fin 28))} (h : F ∈ fams) :
    F ∈ famList :=
  List.mem_toFinset.mp h

theorem preservesFamilies_mul {g h : Perm28}
    (hg : PreservesFamilies g) (hh : PreservesFamilies h) :
    PreservesFamilies (g * h) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro s hs
    rw [secMap_mul]
    exact hg.1.1 _ (mem_secantList_of_mem (hh.1.1 s hs))
  · intro s hs
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, secMap_mul]
    exact hh.1.2 _ (mem_secantList_of_mem (hg.1.2 s hs))
  · intro F hF
    rw [famMap_mul]
    exact hg.2.1 _ (mem_famList_of_mem (hh.2.1 F hF))
  · intro F hF
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, famMap_mul]
    exact hh.2.2 _ (mem_famList_of_mem (hg.2.2 F hF))

theorem preservesFamilies_inv {g : Perm28}
    (hg : PreservesFamilies g) : PreservesFamilies g⁻¹ := by
  refine ⟨⟨hg.1.2, ?_⟩, hg.2.2, ?_⟩
  · simpa using hg.1.1
  · simpa using hg.2.1

/-- Every element of `U33Subgroup` preserves both families. -/
theorem U33_preserves_families {g : Perm28} (hg : g ∈ U33Subgroup) :
    PreservesFamilies g := by
  refine Subgroup.closure_induction
    (p := fun x _ => PreservesFamilies x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨forall_sec_of_at _ _ secMap_e1, forall_sec_of_at _ _ secMap_e1Inv⟩,
        forall_fam_of_at _ _ famMap_e1, forall_fam_of_at _ _ famMap_e1Inv⟩
    · exact ⟨⟨forall_sec_of_at _ _ secMap_e2, forall_sec_of_at _ _ secMap_e2Inv⟩,
        forall_fam_of_at _ _ famMap_e2, forall_fam_of_at _ _ famMap_e2Inv⟩
    · exact ⟨⟨forall_sec_of_at _ _ secMap_e3, forall_sec_of_at _ _ secMap_e3Inv⟩,
        forall_fam_of_at _ _ famMap_e3, forall_fam_of_at _ _ famMap_e3Inv⟩
  · exact preservesFamilies_one
  · intro x y _ _ hx hy
    exact preservesFamilies_mul hx hy
  · intro x _ hx
    exact preservesFamilies_inv hx

end Families
end J2Certificates
end Sporadic
""")
    (J2DIR / "Certificates" / "Families.lean").write_text("".join(parts))


if __name__ == "__main__":
    main()

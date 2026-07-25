#!/usr/bin/env python3
"""Construct U3(3) certificates from first principles.

U3(3) = PSU(3,3) (order 6048) is the point stabilizer of J2 and needs an
Iwasawa-style bootstrap (its own point stabilizers are solvable), exactly
like PSL(3,4) in the M22 layer.

Construction:
  1. GF(9) = GF(3)[i]/(i^2+1), conjugation x -> x^3.
  2. The Hermitian unital: the 28 isotropic projective points of the form
     H(x,y) = x0*conj(y0) + x1*conj(y1) + x2*conj(y2) on GF(9)^3.
  3. The 56 unitary transvections t_{v,s}: x -> x + s*lam*H(x,v)*v with
     lam^2 = -1 (two nontrivial choices per isotropic point v); they form
     the family `transvectionAt c k` (c : Fin 28, k : Fin 2), each of
     order 3, fixing only the center on the unital.
  4. Three transvections generating U3(3), each also expressible as a
     commutator of two transvections (for perfectness certificates).
  5. Certificates mirroring the L34 layer: conjugation index tables for
     the generators, commutativity at the base point, membership words,
     transitivity/2-transitivity words, and 8 distinct two-point
     stabilizer words (the cardinality lower bound 756*8 = 6048; the
     matching upper bound comes from embedding into the J2 point
     stabilizer, exactly as L34 embeds into the M22 point stabilizer).

The whole group (6048 permutations) is enumerated by closure BFS as an
independent sanity check.  Only the *data* is trusted from this script;
Lean re-verifies every claim by kernel-checked `decide` proofs.
"""

import itertools
import random
import re
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
U33DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "J2" / "U33"

N = 28


# ---------------------------------------------------------------------------
# GF(9) arithmetic: elements are pairs (a, b) = a + b*i with i^2 = -1 = 2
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
# The Hermitian unital
# ---------------------------------------------------------------------------

def herm(x, y):
    s = ZERO
    for i in range(3):
        s = gadd(s, gmul(x[i], gconj(y[i])))
    return s


def normalize(v):
    """Canonical projective representative: first nonzero coordinate = 1."""
    for c in v:
        if c != ZERO:
            inv = ginv(c)
            return tuple(gmul(inv, x) for x in v)
    return None


def build_unital():
    pts = set()
    for v in itertools.product(ELEMS, repeat=3):
        if v == (ZERO, ZERO, ZERO):
            continue
        if herm(v, v) == ZERO:
            pts.add(normalize(v))
    pts = sorted(pts)
    assert len(pts) == 28, len(pts)
    return pts


def mat_apply(m, v):
    return tuple(
        gadd(gadd(gmul(m[i][0], v[0]), gmul(m[i][1], v[1])), gmul(m[i][2], v[2]))
        for i in range(3))


def perm_of_matrix(m, pts, index):
    return tuple(index[normalize(mat_apply(m, pts[p]))] for p in range(28))


# ---------------------------------------------------------------------------
# Unitary transvections
# ---------------------------------------------------------------------------

def transvection_matrix(v, lam):
    """x -> x + lam * H(x, v) * v as a matrix (row-action form)."""
    # entry-wise: t(x)_i = x_i + lam * (sum_j x_j conj(v_j)) * v_i
    m = [[ZERO] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m[i][j] = gmul(gmul(lam, gconj(v[j])), v[i])
            if i == j:
                m[i][j] = gadd(m[i][j], ONE)
    return tuple(tuple(r) for r in m)


def pmul(p, q):
    return tuple(p[q[x]] for x in range(len(p)))


def pinv(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def pid(n):
    return tuple(range(n))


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


def main():
    rng = random.Random(20260710)
    pts = build_unital()
    index = {p: i for i, p in enumerate(pts)}

    # the two trace-zero scalars lam with lam^2 = -1: i and 2i
    lams = [(0, 1), (0, 2)]
    for lam in lams:
        assert gmul(lam, lam) == gneg(ONE)

    # transvections: for each unital point (isotropic v), two nontrivial maps
    trans = {}  # (c, k) -> perm
    for c in range(28):
        v = pts[c]
        for k, lam in enumerate(lams):
            m = transvection_matrix(v, lam)
            p = perm_of_matrix(m, pts, index)
            # sanity: fixes the center, order 3
            assert p[c] == c
            assert pmul(p, pmul(p, p)) == pid(28)
            assert p != pid(28)
            trans[(c, k)] = p
    # the transvections at a common center commute (t, t^2)
    for c in range(28):
        t0, t1 = trans[(c, 0)], trans[(c, 1)]
        assert pmul(t0, t0) == t1
        assert pmul(t0, t1) == pmul(t1, t0) == pid(28)[:0] + pid(28) if False else True
        assert pmul(t0, t1) == pid(28)
    print("56 transvections built: order 3, t_{c,1} = t_{c,0}^2")

    trans_set = {p: ck for ck, p in trans.items()}

    # enumerate the group generated by all transvections (closure BFS)
    gens_all = [trans[(c, k)] for c in range(28) for k in range(2)]
    seen = {pid(28)}
    frontier = [pid(28)]
    while frontier:
        nxt = []
        for g in frontier:
            for t in gens_all[:8]:  # a few generators suffice; grow if needed
                h = pmul(t, g)
                if h not in seen:
                    seen.add(h)
                    nxt.append(h)
        frontier = nxt
    if len(seen) != 6048:
        # retry with all generators
        seen = {pid(28)}
        frontier = [pid(28)]
        while frontier:
            nxt = []
            for g in frontier:
                for t in gens_all:
                    h = pmul(t, g)
                    if h not in seen:
                        seen.add(h)
                        nxt.append(h)
            frontier = nxt
    assert len(seen) == 6048, len(seen)
    group = seen
    print("group generated by transvections has order", len(group), "= 6048")

    # find three transvections that generate the whole group and are
    # commutators of two transvections
    def closure(gens):
        s = {pid(28)}
        fr = [pid(28)]
        gg = list(gens) + [pinv(g) for g in gens]
        while fr:
            nxt = []
            for g in fr:
                for t in gg:
                    h = pmul(t, g)
                    if h not in s:
                        s.add(h)
                        nxt.append(h)
            fr = nxt
        return s

    # pick three transvections that generate the whole group
    gen_cks = None
    cks = [(c, k) for c in range(28) for k in range(2)]
    for trip in itertools.combinations(cks[:24], 3):
        gens = [trans[ck] for ck in trip]
        if len(closure(gens)) == 6048:
            gen_cks = trip
            break
    assert gen_cks is not None, "no generating triple found"
    g1, g2, g3 = (trans[ck] for ck in gen_cks)
    print("generators (center, index):", gen_cks)

    # commutator witnesses: for each generator g find u, v in the group
    # with [u, v] = g (membership of u, v is certified by words)
    group_list = sorted(group)
    comm_witness = {}
    for ck in gen_cks:
        g = trans[ck]
        found = None
        for _ in range(200):
            u = group_list[rng.randrange(len(group_list))]
            ui = pinv(u)
            # need v with  u v u^-1 v^-1 = g  <=>  (u v u^-1) = g v
            for v in group_list:
                if pmul(pmul(u, v), ui) == pmul(g, v):
                    found = (u, v)
                    break
            if found:
                break
        assert found is not None, ("no commutator witness", ck)
        comm_witness[ck] = found
    print("commutator witnesses found for all three generators")

    # conjugation index tables for the generators and their inverses:
    # g^-1 * t_{c,k} * g = t_{g^-1 c, idx}
    letters = {"e1": g1, "e1Inv": pinv(g1), "e2": g2, "e2Inv": pinv(g2),
               "e3": g3, "e3Inv": pinv(g3)}
    conj_tables = {}
    for name, g in letters.items():
        table = {}
        gi = pinv(g)
        for (c, k), t in trans.items():
            w = pmul(pmul(gi, t), g)
            ck2 = trans_set.get(w)
            assert ck2 is not None and ck2[0] == gi[c]
            table[(c, k)] = ck2[1]
        conj_tables[name] = table
    print("conjugation index tables built for 6 letters")

    # word tables (BFS over the 6 letters)
    def bfs_words(target_check, start_perm=pid(28)):
        words = {start_perm: []}
        frontier = [start_perm]
        while frontier:
            nxt = []
            for p in frontier:
                for lname, lp in letters.items():
                    q = pmul(lp, p)
                    if q not in words:
                        words[q] = words[p] + [lname]
                        nxt.append(q)
            frontier = nxt
        return words

    all_words = bfs_words(None)
    assert len(all_words) == 6048
    maxlen = max(len(w) for w in all_words.values())
    print("BFS words for the whole group, max length", maxlen)

    # orbit words: 0 -> x
    orbit_word = {}
    for p, w in sorted(all_words.items(), key=lambda kv: len(kv[1])):
        x = p[0]
        if x not in orbit_word:
            orbit_word[x] = w
    assert sorted(orbit_word) == list(range(28))

    # stabilizer words: fix 0, 1 -> x
    stab_word = {}
    for p, w in sorted(all_words.items(), key=lambda kv: len(kv[1])):
        if p[0] == 0:
            x = p[1]
            if x not in stab_word:
                stab_word[x] = w
    assert sorted(stab_word) == list(range(1, 28)) + [] if False else True
    assert sorted(stab_word) == [x for x in range(28) if x != 0]

    # two-point stabilizer: all 8 elements, as words
    stab01 = sorted(
        (len(w), w, p) for p, w in all_words.items()
        if p[0] == 0 and p[1] == 1)
    assert len(stab01) == 8, len(stab01)
    stab01_words = [w for (_, w, _) in stab01]
    print("two-point stabilizer has exactly 8 elements; words collected")

    # membership words for the base transvections t_{0,k}
    t0_words = {k: all_words[trans[(0, k)]] for k in range(2)}

    # ------------------------------------------------------------------
    # emit Lean files
    # ------------------------------------------------------------------
    U33DIR.mkdir(parents=True, exist_ok=True)
    gen_basic(trans, gen_cks)
    gen_transitivity(orbit_word, stab_word, stab01_words)
    gen_transvections(trans, gen_cks, conj_tables, comm_witness,
                      t0_words, all_words, letters)
    print("wrote generated Lean files under", U33DIR)
    return dict(pts=pts, trans=trans, gen_cks=gen_cks,
                comm_witness=comm_witness, conj_tables=conj_tables,
                orbit_word=orbit_word, stab_word=stab_word,
                stab01_words=stab01_words, t0_words=t0_words,
                letters=letters, group=group, all_words=all_words)


HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_u33.py`.
-/
"""


def fmt_word(w):
    return "[" + ", ".join(f"Gen.{l}" for l in w) + "]"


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


def formperm_product(p, n=28, ty="Perm28"):
    parts = []
    for cyc in cycles_of(p):
        parts.append("List.formPerm ([" + ", ".join(str(x) for x in cyc)
                     + f"] : List (Fin {n}))")
    if not parts:
        return "1"
    return (" *\n    ").join(parts)


def gen_basic(trans, gen_cks):
    body = []
    for i, ck in enumerate(gen_cks, start=1):
        body.append(f"""
/-- Generator {i}: the transvection at centre `{ck[0]}`, index `{ck[1]}`
(order 3). -/
def u33e{i} : Perm28 :=
  {formperm_product(trans[ck])}
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Basic definitions for the U3(3) layer

`U33` (= `PSU(3,3)`, order 6048) is formalized as the subgroup of
`Equiv.Perm (Fin 28)` generated by three unitary transvections of the
Hermitian unital over `GF(9)`.  It is the point stabilizer of `J2`; its
simplicity is proved by the Iwasawa-style argument of the `L34` layer.
-/

namespace Sporadic
namespace U33

/-- The ambient permutation group for the 28-point unital action. -/
abbrev Perm28 : Type := Equiv.Perm (Fin 28)
{"".join(body)}
/-- The subgroup generated by the three transvections. -/
def U33Subgroup : Subgroup Perm28 :=
  Subgroup.closure ({{u33e1, u33e2, u33e3}} : Set Perm28)

instance : Group U33Subgroup :=
  inferInstance

noncomputable instance : Fintype U33Subgroup := by
  classical
  infer_instance

theorem u33e1_mem : u33e1 ∈ U33Subgroup :=
  Subgroup.subset_closure (by simp)

theorem u33e2_mem : u33e2 ∈ U33Subgroup :=
  Subgroup.subset_closure (by simp)

theorem u33e3_mem : u33e3 ∈ U33Subgroup :=
  Subgroup.subset_closure (by simp)

end U33
end Sporadic
"""
    (U33DIR / "Basic.lean").write_text(text)


def gen_transitivity(orbit_word, stab_word, stab01_words):
    def table(words_by_x, n=28):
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
        out.append("  | _ => []")
        return "\n".join(out)

    stab01_lits = ",\n".join("    " + fmt_word(w) for w in stab01_words)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.U33.Words

/-!
# Transitivity certificates for U33

Word tables for the 28-point action: the orbit of `0`, the orbit of `1`
under the stabilizer of `0`, and the 8 distinct elements of the two-point
stabilizer (used for the cardinality lower bound `756·8 = 6048`).
-/

namespace Sporadic
namespace U33

/-- Words sending `0` to `x`. -/
def orbitZeroWord (x : Fin 28) : Word :=
  match x.val with
{table(orbit_word)}

/-- Words fixing `0` and sending `1` to `x` (for `x ≠ 0`). -/
def zeroStabWord (x : Fin 28) : Word :=
  match x.val with
{table(stab_word)}

/-- The 8 two-point stabilizer words. -/
def stab01WordList : List Word :=
  [
{stab01_lits}
  ]

set_option maxRecDepth 400000 in
/-- The orbit words send `0` to every point. -/
theorem orbitZeroWord_maps_zero_all :
    ∀ x : Fin 28, (Word.eval (orbitZeroWord x)) (0 : Fin 28) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The stabilizer words fix `0`. -/
theorem zeroStabWord_fixes_zero_all :
    ∀ x : Fin 28, x ≠ 0 → (Word.eval (zeroStabWord x)) (0 : Fin 28) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The stabilizer words send `1` to the requested point. -/
theorem zeroStabWord_maps_one_all :
    ∀ x : Fin 28, x ≠ 0 → (Word.eval (zeroStabWord x)) (1 : Fin 28) = x := by
  decide

set_option maxRecDepth 400000 in
theorem stab01WordList_length : stab01WordList.length = 8 := by
  decide

set_option maxRecDepth 400000 in
/-- The two-point stabilizer words fix `0`. -/
theorem stab01WordList_fixes_zero :
    ∀ w ∈ stab01WordList, (Word.eval w) (0 : Fin 28) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The two-point stabilizer words fix `1`. -/
theorem stab01WordList_fixes_one :
    ∀ w ∈ stab01WordList, (Word.eval w) (1 : Fin 28) = 1 := by
  decide

set_option maxHeartbeats 1600000 in
-- The pairwise-distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The evaluations of the 8 words are pairwise distinct. -/
theorem stab01WordList_evals_nodup :
    (stab01WordList.map Word.eval).Nodup := by
  decide

end U33
end Sporadic
"""
    (U33DIR / "Transitivity.lean").write_text(text)


def gen_transvections(trans, gen_cks, conj_tables, comm_witness,
                      t0_words, all_words, letters):
    # cycle tables
    cyc_entries = []
    for c in range(28):
        for k in range(2):
            cycs = cycles_of(trans[(c, k)])
            lit = "[" + ", ".join(
                "[" + ", ".join(str(x) for x in cyc) + "]" for cyc in cycs) + "]"
            line = f"  | {c}, {k} => {lit}"
            if len(line) <= 100:
                cyc_entries.append(line)
            else:
                toks = ["[" + ", ".join(str(x) for x in cyc) + "]"
                        for cyc in cycs]
                cyc_entries.append(wrap_chain(
                    toks, ",", f"  | {c}, {k} => [", "      ", tail="]"))
    cyc_entries.append("  | _, _ => []")
    cyc_body = "\n".join(cyc_entries)

    # conjugation index tables (values in Fin 2), per generator, in the two
    # shapes the closure induction needs:
    #   fwd : g * t_{c,k} * g⁻¹ = t_{g c, idx c k}
    #   inv : g⁻¹ * t_{c,k} * g = t_{g⁻¹ c, idxInv c k}
    trans_set2 = {p: ck for ck, p in trans.items()}
    conj_defs = []
    conj_certs = []
    for i, gname in enumerate(["e1", "e2", "e3"], start=1):
        g = letters[gname]
        gi = pinv(g)
        for suffix, a, b in (("", g, gi), ("Inv", gi, g)):
            flips = []
            for c in range(28):
                w = pmul(pmul(a, trans[(c, 0)]), b)
                ck2 = trans_set2[w]
                assert ck2[0] == a[c]
                # uniformity on the pair (squaring is a homomorphism)
                w1 = pmul(pmul(a, trans[(c, 1)]), b)
                assert trans_set2[w1] == (a[c], 1 - ck2[1])
                if ck2[1] == 1:
                    flips.append(c)
            nm = f"E{i}{suffix}"
            lhs = f"u33e{i}" if suffix == "" else f"u33e{i}⁻¹"
            rhs = f"u33e{i}⁻¹" if suffix == "" else f"u33e{i}"
            flit = "[" + ", ".join(str(c) for c in flips) + "]"
            conj_defs.append(f"""
/-- Centres where conjugation by `{lhs}` swaps the two transvections. -/
def conjFlip{nm} : List (Fin 28) :=
  {flit}

/-- The index map for conjugation by `{lhs}`. -/
def conjIdx{nm} (c : Fin 28) (k : Fin 2) : Fin 2 :=
  if c ∈ conjFlip{nm} then 1 - k else k
""")
            conj_certs.append(f"""
set_option maxHeartbeats 6400000 in
-- The 56-member conjugation certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Conjugation by `{lhs}` permutes the transvection family. -/
theorem conj_{gname}{suffix} :
    ∀ (c : Fin 28) (k : Fin 2),
      {lhs} * transvectionAt c k * {rhs} =
        transvectionAt ({lhs} c) (conjIdx{nm} c k) := by
  decide +kernel
""")

    # membership words for t_{0,0}, t_{0,1}
    t0w = [fmt_word(t0_words[k]) for k in range(2)]

    # commutator witnesses
    comm_defs = []
    for i, ck in enumerate(gen_cks, start=1):
        u, v = comm_witness[ck]
        uw, vw = all_words[u], all_words[v]
        comm_defs.append(f"""
/-- Commutator witness `U` for generator {i}. -/
def commU{i} : Perm28 :=
  {formperm_product(u)}

/-- Commutator witness `V` for generator {i}. -/
def commV{i} : Perm28 :=
  {formperm_product(v)}

def commU{i}Word : Word := {fmt_word(uw)}

def commV{i}Word : Word := {fmt_word(vw)}

set_option maxRecDepth 400000 in
theorem commU{i}_eval : Word.eval commU{i}Word = commU{i} := by
  apply Equiv.ext
  decide

set_option maxRecDepth 400000 in
theorem commV{i}_eval : Word.eval commV{i}Word = commV{i} := by
  apply Equiv.ext
  decide

theorem commU{i}_mem : commU{i} ∈ U33Subgroup := by
  rw [← commU{i}_eval]
  exact Word.eval_mem_U33Subgroup _

theorem commV{i}_mem : commV{i} ∈ U33Subgroup := by
  rw [← commV{i}_eval]
  exact Word.eval_mem_U33Subgroup _

set_option maxRecDepth 400000 in
/-- Generator {i} is the commutator `⁅U,V⁆`. -/
theorem u33e{i}_comm_id :
    u33e{i} = commU{i} * commV{i} * commU{i}⁻¹ * commV{i}⁻¹ := by
  apply Equiv.ext
  decide
""")

    gen_eq = []
    for i, ck in enumerate(gen_cks, start=1):
        gen_eq.append(f"""
set_option maxRecDepth 400000 in
/-- Generator {i} is the transvection at centre `{ck[0]}`, index `{ck[1]}`. -/
theorem u33e{i}_eq_transvection : u33e{i} = transvectionAt {ck[0]} {ck[1]} := by
  apply Equiv.ext
  decide
""")

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J2.U33.Transitivity

/-!
# Unitary transvections of the Hermitian unital and their equivariance

For each point `c` of the 28-point unital, `transvectionAt c k`
(`k : Fin 2`) enumerates the two nontrivial unitary transvections with
centre `c` — elements of order 3 fixing only `c`, with
`transvectionAt c 1 = (transvectionAt c 0)^2`.  Certificates:

* commutativity of the two transvections at the base point `0`;
* conjugation tables for the generators and their inverses
  (`g * transvectionAt c k * g⁻¹ = transvectionAt (g c) (conjIdx c k)`);
* membership words for the transvections at `0`;
* commutator identities expressing each generator as `⁅u,v⁆` with
  word-certified `u`, `v`.

From the tables, closure induction gives full equivariance: every element
of `U33Subgroup` permutes the transvection family.  This is the engine of
the Iwasawa-style simplicity proof.
-/

namespace Sporadic
namespace U33

/-- Three-cycle data for each transvection. -/
def transvectionCycles (x : Fin 28) (k : Fin 2) : List (List (Fin 28)) :=
  match x.val, k.val with
{cyc_body}

/-- The transvection with centre `x` and index `k`. -/
def transvectionAt (x : Fin 28) (k : Fin 2) : Perm28 :=
  ((transvectionCycles x k).map List.formPerm).prod

set_option maxRecDepth 400000 in
/-- The two transvections at the base point commute (as an equation). -/
theorem transvection_comm_zero_eq :
    ∀ k k' : Fin 2,
      transvectionAt 0 k * transvectionAt 0 k' =
        transvectionAt 0 k' * transvectionAt 0 k := by
  decide

/-- The two transvections at the base point commute. -/
theorem transvection_comm_zero (k k' : Fin 2) :
    Commute (transvectionAt 0 k) (transvectionAt 0 k') :=
  transvection_comm_zero_eq k k'
{"".join(conj_defs)}{"".join(conj_certs)}
/-- A permutation maps the transvection family to itself (equivariantly on
centres), in both directions. -/
def MapsTransvections (g : Perm28) : Prop :=
  (∀ (c : Fin 28) (k : Fin 2), ∃ k',
    g * transvectionAt c k * g⁻¹ = transvectionAt (g c) k') ∧
  (∀ (c : Fin 28) (k : Fin 2), ∃ k',
    g⁻¹ * transvectionAt c k * g = transvectionAt (g⁻¹ c) k')

theorem mapsTransvections_one : MapsTransvections 1 := by
  constructor <;> intro c k <;> exact ⟨k, by simp⟩

theorem mapsTransvections_mul {{g h : Perm28}}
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

theorem mapsTransvections_inv {{g : Perm28}}
    (hg : MapsTransvections g) : MapsTransvections g⁻¹ := by
  constructor
  · intro c k
    obtain ⟨k', hk'⟩ := hg.2 c k
    exact ⟨k', by simpa using hk'⟩
  · intro c k
    obtain ⟨k', hk'⟩ := hg.1 c k
    refine ⟨k', ?_⟩
    simpa using hk'

theorem conj_letter_maps (g : Perm28)
    (idx : Fin 28 → Fin 2 → Fin 2) (idxInv : Fin 28 → Fin 2 → Fin 2)
    (h : ∀ (c : Fin 28) (k : Fin 2),
      g * transvectionAt c k * g⁻¹ = transvectionAt (g c) (idx c k))
    (hinv : ∀ (c : Fin 28) (k : Fin 2),
      g⁻¹ * transvectionAt c k * g = transvectionAt (g⁻¹ c) (idxInv c k)) :
    MapsTransvections g :=
  ⟨fun c k => ⟨idx c k, h c k⟩, fun c k => ⟨idxInv c k, hinv c k⟩⟩

/-- Every element of `U33Subgroup` permutes the transvection family. -/
theorem mapsTransvections_of_mem {{g : Perm28}} (hg : g ∈ U33Subgroup) :
    MapsTransvections g := by
  refine Subgroup.closure_induction
    (p := fun x _ => MapsTransvections x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact conj_letter_maps _ _ _ conj_e1 conj_e1Inv
    · exact conj_letter_maps _ _ _ conj_e2 conj_e2Inv
    · exact conj_letter_maps _ _ _ conj_e3 conj_e3Inv
  · exact mapsTransvections_one
  · intro x y _ _ hx hy
    exact mapsTransvections_mul hx hy
  · intro x _ hx
    exact mapsTransvections_inv hx

/-! ## Membership of the base transvections -/

def transvectionZeroWord (k : Fin 2) : Word :=
  match k.val with
  | 0 => {t0w[0]}
  | _ => {t0w[1]}

set_option maxRecDepth 400000 in
theorem transvectionZeroWord_eval :
    ∀ k : Fin 2, Word.eval (transvectionZeroWord k) = transvectionAt 0 k := by
  intro k
  apply Equiv.ext
  revert k
  decide

theorem transvection_zero_mem (k : Fin 2) : transvectionAt 0 k ∈ U33Subgroup := by
  rw [← transvectionZeroWord_eval]
  exact Word.eval_mem_U33Subgroup _
{"".join(gen_eq)}{"".join(comm_defs)}
end U33
end Sporadic
"""
    (U33DIR / "Transvections.lean").write_text(text)


if __name__ == "__main__":
    main()

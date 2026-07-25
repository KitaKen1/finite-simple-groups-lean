#!/usr/bin/env python3
"""Construct PSL(2,11) certificates from first principles.

L2(11) = PSL(2,11) (order 660) is the point stabilizer of J1 and needs an
Iwasawa-style bootstrap (its own point stabilizers are solvable), exactly
like PSL(3,4) in the M22 layer and PSU(3,3) in the J2 layer.

Construction:
  1. The projective line P^1(F11): points 0..10 (affine) and 11 (infinity).
  2. The 120 unipotent elements u_{c,k}: for each point c, the nonidentity
     elements of the order-11 unipotent subgroup fixing c (an 11-cycle on
     the remaining points); they form the family `unipotentAt c k`
     (c : Fin 12, k : Fin 10), enumerated in lexicographic order.
  3. Two unipotents generating L2(11): e1 = (x -> x+1) at infinity and
     e2 = s^-1 e1 s at 0 (s : x -> -1/x), each also expressible as a
     commutator of two word-certified elements (perfectness certificates).
  4. Certificates mirroring the U33 layer: conjugation index tables for
     the generators, commutativity at the base point 0, membership words,
     transitivity/2-transitivity words, and 5 distinct two-point
     stabilizer words (the cardinality lower bound 132*5 = 660; the
     matching upper bound comes from embedding into the J1 point
     stabilizer, exactly as U33 embeds into the J2 point stabilizer).

The whole group (660 permutations) is enumerated by closure BFS as an
independent sanity check.  Only the *data* is trusted from this script;
Lean re-verifies every claim by kernel-checked `decide` proofs.
"""

import random
from collections import deque
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
L211DIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "J1" / "L211"

N = 12
Q = 11
INF = 11


def pmul(p, q):
    return tuple(p[q[x]] for x in range(len(q)))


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


def order_of(p):
    k, q = 1, p
    e = pid(len(p))
    while q != e:
        q = pmul(q, p)
        k += 1
    return k


def finv(x):
    for y in range(Q):
        if (x * y) % Q == 1:
            return y
    raise ZeroDivisionError


def build_group():
    """L2(11) on P^1(F11) with the two unipotent generators."""
    t = tuple([(x + 1) % Q for x in range(Q)] + [INF])
    s = [0] * 12
    for x in range(Q):
        s[x] = INF if x == 0 else (-finv(x)) % Q
    s[INF] = 0
    s = tuple(s)
    e1 = t                              # unipotent at infinity
    e2 = pmul(pinv(s), pmul(t, s))      # unipotent at 0
    assert e1[INF] == INF and e2[0] == 0
    assert order_of(e1) == 11 and order_of(e2) == 11
    group = {pid(N)}
    dq = deque(group)
    gens = [e1, e2, pinv(e1), pinv(e2)]
    while dq:
        x = dq.popleft()
        for g in gens:
            y = pmul(g, x)
            if y not in group:
                group.add(y)
                dq.append(y)
    assert len(group) == 660, len(group)
    return e1, e2, sorted(group)


def main():
    rng = random.Random(20260712)
    e1, e2, group = build_group()
    print("|L2(11)| =", len(group), " generators: unipotents at inf and 0")

    # the unipotent family: for each point c, the order-11 elements fixing
    # exactly c form the nonidentity part of a single subgroup U_c
    unip = {}       # (c, k) -> perm, k in lexicographic order
    for c in range(N):
        elems = sorted(g for g in group
                       if g != pid(N) and g[c] == c and order_of(g) == 11
                       and all(g[x] != x for x in range(N) if x != c))
        assert len(elems) == 10, (c, len(elems))
        # sanity: they form one subgroup U_c (closed under products)
        uc = set(elems) | {pid(N)}
        for x in elems:
            for y in elems:
                assert pmul(x, y) in uc
        for k, g in enumerate(elems):
            unip[(c, k)] = g
    unip_set = {p: ck for ck, p in unip.items()}
    print("120 unipotents built: 10 per point, lexicographically indexed")

    # the generators are members of the family
    gen_cks = [unip_set[e1], unip_set[e2]]
    print("generator family indices:", gen_cks)

    # commutator witnesses: for each generator g find u, v in the group
    # with [u, v] = g
    group_list = group
    comm_witness = {}
    for ck in gen_cks:
        g = unip[ck]
        found = None
        for _ in range(200):
            u = group_list[rng.randrange(len(group_list))]
            ui = pinv(u)
            for v in group_list:
                if pmul(pmul(u, v), ui) == pmul(g, v):
                    found = (u, v)
                    break
            if found:
                break
        assert found is not None, ("no commutator witness", ck)
        comm_witness[ck] = found
    print("commutator witnesses found for both generators")

    # conjugation index tables for the letters
    letters = {"e1": e1, "e1Inv": pinv(e1), "e2": e2, "e2Inv": pinv(e2)}
    conj_tables = {}
    for name, g in letters.items():
        gi = pinv(g)
        table = {}
        for (c, k), t in unip.items():
            w = pmul(pmul(gi, t), g)
            ck2 = unip_set.get(w)
            assert ck2 is not None and ck2[0] == gi[c], (name, c, k)
            table[(c, k)] = ck2[1]
        conj_tables[name] = table
    print("conjugation index tables built for 4 letters")

    # BFS word table over the 4 letters
    all_words = {pid(N): []}
    dq = deque([pid(N)])
    while dq:
        p = dq.popleft()
        for lname, lp in letters.items():
            q = pmul(lp, p)
            if q not in all_words:
                all_words[q] = all_words[p] + [lname]
                dq.append(q)
    assert len(all_words) == 660
    print("BFS words for the whole group, max length",
          max(len(w) for w in all_words.values()))

    by_len = sorted(all_words.items(), key=lambda kv: len(kv[1]))

    # orbit words: 0 -> x
    orbit_word = {}
    for p, w in by_len:
        x = p[0]
        if x not in orbit_word:
            orbit_word[x] = w
    assert sorted(orbit_word) == list(range(N))

    # stabilizer words: fix 0, 1 -> x
    stab_word = {}
    for p, w in by_len:
        if p[0] == 0:
            x = p[1]
            if x not in stab_word:
                stab_word[x] = w
    assert sorted(stab_word) == [x for x in range(N) if x != 0]

    # two-point stabilizer: all 5 elements, as words
    stab01 = [(w, p) for p, w in by_len if p[0] == 0 and p[1] == 1]
    assert len(stab01) == 5, len(stab01)
    stab01_words = [w for (w, _) in stab01]
    print("two-point stabilizer has exactly 5 elements; words collected")

    # membership words for the base unipotents u_{0,k}
    u0_words = {k: all_words[unip[(0, k)]] for k in range(10)}

    # ------------------------------------------------------------------
    # emit Lean files
    # ------------------------------------------------------------------
    L211DIR.mkdir(parents=True, exist_ok=True)
    gen_basic(unip, gen_cks)
    gen_transitivity(orbit_word, stab_word, stab01_words)
    gen_unipotents(unip, gen_cks, conj_tables, comm_witness,
                   u0_words, all_words, letters)
    print("wrote generated Lean files under", L211DIR)
    return dict(e1=e1, e2=e2, group=group, unip=unip, gen_cks=gen_cks,
                comm_witness=comm_witness, conj_tables=conj_tables,
                orbit_word=orbit_word, stab_word=stab_word,
                stab01_words=stab01_words, u0_words=u0_words,
                letters=letters, all_words=all_words)


HEADER = """/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).  Certificate data generated by `scripts/build_l211.py`.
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


def formperm_product(p, n=12):
    parts = []
    for cyc in cycles_of(p):
        parts.append("List.formPerm ([" + ", ".join(str(x) for x in cyc)
                     + f"] : List (Fin {n}))")
    if not parts:
        return "1"
    return (" *\n    ").join(parts)


def gen_basic(unip, gen_cks):
    body = []
    for i, ck in enumerate(gen_cks, start=1):
        body.append(f"""
/-- Generator {i}: the unipotent at `{ck[0]}`, index `{ck[1]}` (order 11). -/
def l211e{i} : Perm12 :=
  {formperm_product(unip[ck])}
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Basic definitions for the L2(11) layer

`L211` (= `PSL(2,11)`, order 660) is formalized as the subgroup of
`Equiv.Perm (Fin 12)` generated by two unipotent elements acting on the
projective line over `GF(11)`.  It is the point stabilizer of `J1`; its
simplicity is proved by the Iwasawa-style argument of the `L34`/`U33`
layers.
-/

namespace Sporadic
namespace L211

/-- The ambient permutation group for the 12-point projective-line action. -/
abbrev Perm12 : Type := Equiv.Perm (Fin 12)
{"".join(body)}
/-- The subgroup generated by the two unipotents. -/
def L211Subgroup : Subgroup Perm12 :=
  Subgroup.closure ({{l211e1, l211e2}} : Set Perm12)

instance : Group L211Subgroup :=
  inferInstance

noncomputable instance : Fintype L211Subgroup := by
  classical
  infer_instance

theorem l211e1_mem : l211e1 ∈ L211Subgroup :=
  Subgroup.subset_closure (by simp)

theorem l211e2_mem : l211e2 ∈ L211Subgroup :=
  Subgroup.subset_closure (by simp)

end L211
end Sporadic
"""
    (L211DIR / "Basic.lean").write_text(text)


def gen_transitivity(orbit_word, stab_word, stab01_words):
    def table(words_by_x, n=12):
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

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.L211.Words

/-!
# Transitivity certificates for L211

Word tables for the 12-point action: the orbit of `0`, the orbit of `1`
under the stabilizer of `0`, and the 5 distinct elements of the two-point
stabilizer (used for the cardinality lower bound `132·5 = 660`).
-/

namespace Sporadic
namespace L211

/-- Words sending `0` to `x`. -/
def orbitZeroWord (x : Fin 12) : Word :=
  match x.val with
{table(orbit_word)}

/-- Words fixing `0` and sending `1` to `x` (for `x ≠ 0`). -/
def zeroStabWord (x : Fin 12) : Word :=
  match x.val with
{table(stab_word)}

/-- The 5 two-point stabilizer words. -/
def stab01WordList : List Word :=
  [
{stab01_lits}
  ]

set_option maxRecDepth 400000 in
/-- The orbit words send `0` to every point. -/
theorem orbitZeroWord_maps_zero_all :
    ∀ x : Fin 12, (Word.eval (orbitZeroWord x)) (0 : Fin 12) = x := by
  decide

set_option maxRecDepth 400000 in
/-- The stabilizer words fix `0`. -/
theorem zeroStabWord_fixes_zero_all :
    ∀ x : Fin 12, x ≠ 0 → (Word.eval (zeroStabWord x)) (0 : Fin 12) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The stabilizer words send `1` to the requested point. -/
theorem zeroStabWord_maps_one_all :
    ∀ x : Fin 12, x ≠ 0 → (Word.eval (zeroStabWord x)) (1 : Fin 12) = x := by
  decide

set_option maxRecDepth 400000 in
theorem stab01WordList_length : stab01WordList.length = 5 := by
  decide

set_option maxRecDepth 400000 in
/-- The two-point stabilizer words fix `0`. -/
theorem stab01WordList_fixes_zero :
    ∀ w ∈ stab01WordList, (Word.eval w) (0 : Fin 12) = 0 := by
  decide

set_option maxRecDepth 400000 in
/-- The two-point stabilizer words fix `1`. -/
theorem stab01WordList_fixes_one :
    ∀ w ∈ stab01WordList, (Word.eval w) (1 : Fin 12) = 1 := by
  decide

set_option maxHeartbeats 1600000 in
-- The pairwise-distinctness certificate is intentionally checked by computation.
set_option maxRecDepth 400000 in
/-- The evaluations of the 5 words are pairwise distinct. -/
theorem stab01WordList_evals_nodup :
    (stab01WordList.map Word.eval).Nodup := by
  decide

end L211
end Sporadic
"""
    (L211DIR / "Transitivity.lean").write_text(text)


def gen_unipotents(unip, gen_cks, conj_tables, comm_witness,
                   u0_words, all_words, letters):
    # cycle tables (each unipotent is a single 11-cycle)
    cyc_entries = []
    for c in range(N):
        for k in range(10):
            cycs = cycles_of(unip[(c, k)])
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

    # conjugation index tables: values in Fin 10, full 120-entry tables, in
    # the two shapes the closure induction needs:
    #   fwd : g * u_{c,k} * g⁻¹ = u_{g c, idx c k}
    #   inv : g⁻¹ * u_{c,k} * g = u_{g⁻¹ c, idxInv c k}
    unip_set = {p: ck for ck, p in unip.items()}
    conj_defs = []
    conj_certs = []
    for i, gname in enumerate(["e1", "e2"], start=1):
        g = letters[gname]
        gi = pinv(g)
        for suffix, aa, bb in (("", g, gi), ("Inv", gi, g)):
            lname = gname + suffix
            table = {}
            for c in range(N):
                for k in range(10):
                    w = pmul(pmul(aa, unip[(c, k)]), bb)
                    ck2 = unip_set[w]
                    assert ck2[0] == aa[c], (lname, c, k)
                    table[(c, k)] = ck2[1]
            nm = f"E{i}{suffix}"
            lhs = f"l211e{i}" if suffix == "" else f"l211e{i}⁻¹"
            rhs = f"l211e{i}⁻¹" if suffix == "" else f"l211e{i}"
            entries = []
            for c in range(N):
                row = [str(table[(c, k)]) for k in range(10)]
                entries.append("    [" + ", ".join(row) + "]")
            tbl = ",\n".join(entries)
            conj_defs.append(f"""
/-- The index table for conjugation by `{lhs}` (rows: centres, columns: k). -/
def conjIdx{nm}Table : List (List (Fin 10)) :=
  [
{tbl}
  ]

/-- The index map for conjugation by `{lhs}`. -/
def conjIdx{nm} (c : Fin 12) (k : Fin 10) : Fin 10 :=
  (conjIdx{nm}Table.getD c.1 []).getD k.1 0
""")
            conj_certs.append(f"""
set_option maxHeartbeats 6400000 in
-- The 120-member conjugation certificate is intentionally checked by computation.
set_option maxRecDepth 1000000 in
/-- Conjugation by `{lhs}` permutes the unipotent family. -/
theorem conj_{lname} :
    ∀ (c : Fin 12) (k : Fin 10),
      {lhs} * unipotentAt c k * {rhs} =
        unipotentAt ({lhs} c) (conjIdx{nm} c k) := by
  decide +kernel
""")

    # membership words for u_{0,k}
    u0_cases = []
    for k in range(10):
        w = fmt_word(u0_words[k])
        line = f"  | {k} => {w}"
        if len(line) <= 100:
            u0_cases.append(line)
        else:
            toks = [f"Gen.{l}" for l in u0_words[k]]
            u0_cases.append(wrap_chain(toks, ",", f"  | {k} => [", "      ",
                                       tail="]"))
    u0_cases.append("  | _ => []")
    u0_body = "\n".join(u0_cases)

    # commutator witnesses
    comm_defs = []
    for i, ck in enumerate(gen_cks, start=1):
        u, v = comm_witness[ck]
        uw, vw = all_words[u], all_words[v]
        comm_defs.append(f"""
/-- Commutator witness `U` for generator {i}. -/
def commU{i} : Perm12 :=
  {formperm_product(u)}

/-- Commutator witness `V` for generator {i}. -/
def commV{i} : Perm12 :=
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

theorem commU{i}_mem : commU{i} ∈ L211Subgroup := by
  rw [← commU{i}_eval]
  exact Word.eval_mem_L211Subgroup _

theorem commV{i}_mem : commV{i} ∈ L211Subgroup := by
  rw [← commV{i}_eval]
  exact Word.eval_mem_L211Subgroup _

set_option maxRecDepth 400000 in
/-- Generator {i} is the commutator `⁅U,V⁆`. -/
theorem l211e{i}_comm_id :
    l211e{i} = commU{i} * commV{i} * commU{i}⁻¹ * commV{i}⁻¹ := by
  apply Equiv.ext
  decide
""")

    gen_eq = []
    for i, ck in enumerate(gen_cks, start=1):
        gen_eq.append(f"""
set_option maxRecDepth 400000 in
/-- Generator {i} is the unipotent at `{ck[0]}`, index `{ck[1]}`. -/
theorem l211e{i}_eq_unipotent : l211e{i} = unipotentAt {ck[0]} {ck[1]} := by
  apply Equiv.ext
  decide
""")

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.J1.L211.Transitivity

/-!
# Unipotent elements of the projective line and their equivariance

For each point `c` of `P¹(F11)`, `unipotentAt c k` (`k : Fin 10`)
enumerates the ten nontrivial unipotent elements with centre `c` — the
order-11 elements fixing only `c` (a single 11-cycle each), indexed
lexicographically.  Certificates:

* commutativity of the unipotents at the base point `0` (they form one
  cyclic subgroup of order 11);
* conjugation tables for the generators and their inverses
  (`g * unipotentAt c k * g⁻¹ = unipotentAt (g c) (conjIdx c k)`);
* membership words for the unipotents at `0`;
* commutator identities expressing each generator as `⁅u,v⁆` with
  word-certified `u`, `v`.

From the tables, closure induction gives full equivariance: every element
of `L211Subgroup` permutes the unipotent family.  This is the engine of
the Iwasawa-style simplicity proof.
-/

namespace Sporadic
namespace L211

/-- Cycle data for each unipotent (a single 11-cycle). -/
def unipotentCycles (x : Fin 12) (k : Fin 10) : List (List (Fin 12)) :=
  match x.val, k.val with
{cyc_body}

/-- The unipotent with centre `x` and index `k`. -/
def unipotentAt (x : Fin 12) (k : Fin 10) : Perm12 :=
  ((unipotentCycles x k).map List.formPerm).prod

set_option maxRecDepth 400000 in
/-- The unipotents at the base point commute (as an equation). -/
theorem unipotent_comm_zero_eq :
    ∀ k k' : Fin 10,
      unipotentAt 0 k * unipotentAt 0 k' =
        unipotentAt 0 k' * unipotentAt 0 k := by
  decide

/-- The unipotents at the base point commute. -/
theorem unipotent_comm_zero (k k' : Fin 10) :
    Commute (unipotentAt 0 k) (unipotentAt 0 k') :=
  unipotent_comm_zero_eq k k'
{"".join(conj_defs)}{"".join(conj_certs)}
/-- A permutation maps the unipotent family to itself (equivariantly on
centres), in both directions. -/
def MapsUnipotents (g : Perm12) : Prop :=
  (∀ (c : Fin 12) (k : Fin 10), ∃ k',
    g * unipotentAt c k * g⁻¹ = unipotentAt (g c) k') ∧
  (∀ (c : Fin 12) (k : Fin 10), ∃ k',
    g⁻¹ * unipotentAt c k * g = unipotentAt (g⁻¹ c) k')

theorem mapsUnipotents_one : MapsUnipotents 1 := by
  constructor <;> intro c k <;> exact ⟨k, by simp⟩

theorem mapsUnipotents_mul {{g h : Perm12}}
    (hg : MapsUnipotents g) (hh : MapsUnipotents h) :
    MapsUnipotents (g * h) := by
  constructor
  · intro c k
    obtain ⟨k1, hk1⟩ := hh.1 c k
    obtain ⟨k2, hk2⟩ := hg.1 (h c) k1
    refine ⟨k2, ?_⟩
    have : g * h * unipotentAt c k * (g * h)⁻¹ =
        g * (h * unipotentAt c k * h⁻¹) * g⁻¹ := by
      group
    rw [this, hk1, hk2]
    rfl
  · intro c k
    obtain ⟨k1, hk1⟩ := hg.2 c k
    obtain ⟨k2, hk2⟩ := hh.2 (g⁻¹ c) k1
    refine ⟨k2, ?_⟩
    have : (g * h)⁻¹ * unipotentAt c k * (g * h) =
        h⁻¹ * (g⁻¹ * unipotentAt c k * g) * h := by
      group
    rw [this, hk1, hk2]
    have : (g * h)⁻¹ c = h⁻¹ (g⁻¹ c) := rfl
    rw [this]

theorem mapsUnipotents_inv {{g : Perm12}}
    (hg : MapsUnipotents g) : MapsUnipotents g⁻¹ := by
  constructor
  · intro c k
    obtain ⟨k', hk'⟩ := hg.2 c k
    exact ⟨k', by simpa using hk'⟩
  · intro c k
    obtain ⟨k', hk'⟩ := hg.1 c k
    refine ⟨k', ?_⟩
    simpa using hk'

theorem conj_letter_maps (g : Perm12)
    (idx : Fin 12 → Fin 10 → Fin 10) (idxInv : Fin 12 → Fin 10 → Fin 10)
    (h : ∀ (c : Fin 12) (k : Fin 10),
      g * unipotentAt c k * g⁻¹ = unipotentAt (g c) (idx c k))
    (hinv : ∀ (c : Fin 12) (k : Fin 10),
      g⁻¹ * unipotentAt c k * g = unipotentAt (g⁻¹ c) (idxInv c k)) :
    MapsUnipotents g :=
  ⟨fun c k => ⟨idx c k, h c k⟩, fun c k => ⟨idxInv c k, hinv c k⟩⟩

/-- Every element of `L211Subgroup` permutes the unipotent family. -/
theorem mapsUnipotents_of_mem {{g : Perm12}} (hg : g ∈ L211Subgroup) :
    MapsUnipotents g := by
  refine Subgroup.closure_induction
    (p := fun x _ => MapsUnipotents x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact conj_letter_maps _ _ _ conj_e1 conj_e1Inv
    · exact conj_letter_maps _ _ _ conj_e2 conj_e2Inv
  · exact mapsUnipotents_one
  · intro x y _ _ hx hy
    exact mapsUnipotents_mul hx hy
  · intro x _ hx
    exact mapsUnipotents_inv hx

/-! ## Membership of the base unipotents -/

def unipotentZeroWord (k : Fin 10) : Word :=
  match k.val with
{u0_body}

set_option maxRecDepth 400000 in
theorem unipotentZeroWord_eval :
    ∀ k : Fin 10, Word.eval (unipotentZeroWord k) = unipotentAt 0 k := by
  intro k
  apply Equiv.ext
  revert k
  decide

theorem unipotent_zero_mem (k : Fin 10) : unipotentAt 0 k ∈ L211Subgroup := by
  rw [← unipotentZeroWord_eval]
  exact Word.eval_mem_L211Subgroup _
{"".join(gen_eq)}{"".join(comm_defs)}
end L211
end Sporadic
"""
    (L211DIR / "Unipotents.lean").write_text(text)


if __name__ == "__main__":
    main()

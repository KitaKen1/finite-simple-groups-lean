#!/usr/bin/env python3
"""Construct McL (McLaughlin) certificates on top of U4(3).

The McLaughlin graph on 275 vertices is built from the 112-line
Hermitian geometry of the U43 layer:

  vertices 0..111   : the 112 totally isotropic lines of H(3,9)
                      (the natural U4(3) domain),
  vertices 112..273 : a 162-member U4(3)-orbit of hemisystems
                      (56-line subsets meeting every pencil in 2 lines),
  vertex   274      : the extra vertex *.

  * ~ every line-vertex;  line p ~ line q iff they meet (the GQ(3,9)
  collinearity graph srg(112,30,2,10));  line p ~ hemisystem H iff
  p ∈ H;  hemisystems H ~ H' iff |H ∩ H'| = 20.

This is the strongly regular graph srg(275, 112, 30, 56); its
automorphism group is McL:2 with McL of order 898128000 = 275*|U4(3)|.

The outer elements of McL:2 are EVEN on the vertices (so the J2-style
sign certificate cannot cut McL:2 down to McL), but ODD on the 15400
edges.  The parity certificate therefore lives on the edge set: the
five generators have order 3 (an odd-order permutation induces an even
permutation on every finite set it acts on), while the base-fixing
outer completions have order 4 with an odd induced edge permutation,
detected by kernel-checked counts of moved edges via the cycle-type
formula for permutations with sigma^4 = 1.

Only the *data* is trusted from this script; Lean re-verifies every
claim by kernel-checked `decide` proofs.
"""

import itertools
import random
import sys
from pathlib import Path

sys.setrecursionlimit(100000)

import build_u43
from build_u43 import (pmul, pinv, pid, cycles_of, inv_name, wrap_chain,
                       fmt_word, fmt_word_wrapped, word_table,
                       HEADER as U43_HEADER)

REPO = Path(__file__).resolve().parent.parent
MCLDIR = REPO / "FiniteSimpleGroups" / "Sporadic" / "McL"

NV = 275
STAR = 274

HEADER = U43_HEADER.replace("build_u43.py", "build_mcl.py")


def pmul_t(a, b):
    """(a o b) on tuples of arbitrary size."""
    return tuple(a[b[i]] for i in range(len(a)))


def pinv_t(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def pid_t(n):
    return tuple(range(n))


def cycles_of_t(p):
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


def order_of(p, cap=1000):
    q = p
    k = 1
    idp = pid_t(len(p))
    while tuple(q) != idp:
        q = pmul_t(p, q)
        k += 1
        assert k <= cap
    return k


# ---------------------------------------------------------------------------
# Step 1: hemisystems
# ---------------------------------------------------------------------------


def find_hemisystem(lines, rng):
    """A 56-line set meeting each of the 280 pencils in exactly 2."""
    order = list(range(112))
    rng.shuffle(order)
    cnt_in = [0] * 280
    cnt_out = [0] * 280
    chosen = []

    def dfs(idx):
        if len(chosen) == 56:
            return all(cnt_in[p] == 2 for p in range(280))
        if idx == 112:
            return False
        li = order[idx]
        moves = [True, False]
        rng.shuffle(moves)
        for mv in moves:
            if mv and all(cnt_in[p] < 2 for p in lines[li]):
                for p in lines[li]:
                    cnt_in[p] += 1
                chosen.append(li)
                if dfs(idx + 1):
                    return True
                chosen.pop()
                for p in lines[li]:
                    cnt_in[p] -= 1
            if not mv and all(cnt_out[p] < 2 for p in lines[li]):
                for p in lines[li]:
                    cnt_out[p] += 1
                if dfs(idx + 1):
                    return True
                for p in lines[li]:
                    cnt_out[p] -= 1
        return False

    assert dfs(0)
    return frozenset(chosen)


def hemi_orbit(hemi, letters):
    orbit = {hemi}
    frontier = [hemi]
    while frontier:
        nxt = []
        for h in frontier:
            for p in letters.values():
                h2 = frozenset(p[x] for x in h)
                if h2 not in orbit:
                    orbit.add(h2)
                    nxt.append(h2)
        frontier = nxt
    return sorted(orbit, key=sorted)


# ---------------------------------------------------------------------------
# Step 2: the graph
# ---------------------------------------------------------------------------


def build_graph(nbr112, hemis):
    nbrs = [set() for _ in range(NV)]
    for v in range(112):
        nbrs[STAR].add(v)
        nbrs[v].add(STAR)
        for w in nbr112[v]:
            nbrs[v].add(w)
    for hi, h in enumerate(hemis):
        for p in h:
            nbrs[112 + hi].add(p)
            nbrs[p].add(112 + hi)
    for hi, h in enumerate(hemis):
        for hj in range(hi + 1, 162):
            if len(h & hemis[hj]) == 20:
                nbrs[112 + hi].add(112 + hj)
                nbrs[112 + hj].add(112 + hi)
    assert all(len(nb) == 112 for nb in nbrs)
    for u in range(NV):
        for v in range(u + 1, NV):
            c = len(nbrs[u] & nbrs[v])
            assert c == (30 if v in nbrs[u] else 56), (u, v, c)
    return [frozenset(nb) for nb in nbrs]


# ---------------------------------------------------------------------------
# Step 3: automorphism search (bitmask DFS)
# ---------------------------------------------------------------------------


def find_aut(nbrs, masks, full, rng, prescribed, max_nodes=3000000):
    img = {}
    used = 0
    for k, v in prescribed.items():
        img[k] = v
        used |= 1 << v
    nodes = [0]

    def dfs():
        nodes[0] += 1
        if nodes[0] > max_nodes:
            return None
        nonlocal used
        if len(img) == NV:
            return dict(img)
        best_v, best_c, best_n = None, None, None
        for v in range(NV):
            if v in img:
                continue
            c = full & ~used
            for u, iu in img.items():
                if v in nbrs[u]:
                    c &= masks[iu]
                else:
                    c &= ~(masks[iu] | (1 << iu))
            n = bin(c).count("1")
            if n == 0:
                return None
            if best_n is None or n < best_n:
                best_v, best_c, best_n = v, c, n
                if n == 1:
                    break
        vals = []
        c = best_c
        while c:
            b = c & (-c)
            vals.append(b.bit_length() - 1)
            c ^= b
        rng.shuffle(vals)
        for w in vals:
            img[best_v] = w
            used |= 1 << w
            r = dfs()
            if r is not None:
                return r
            del img[best_v]
            used &= ~(1 << w)
        return None

    return dfs()


def propagate_completions(nbrs, masks, full, fixed_pts):
    """All graph completions fixing the given points (exhaustive)."""
    sols = []

    def rec(img, used):
        if len(img) == NV:
            sols.append(tuple(img[v] for v in range(NV)))
            return
        best_v, best_c, best_n = None, None, None
        for v in range(NV):
            if v in img:
                continue
            c = full & ~used
            for u, iu in img.items():
                if v in nbrs[u]:
                    c &= masks[iu]
                else:
                    c &= ~(masks[iu] | (1 << iu))
            n = bin(c).count("1")
            if n == 0:
                return
            if n == 1:
                w = c.bit_length() - 1
                img[v] = w
                rec(img, used | (1 << w))
                del img[v]
                return
            if best_n is None or n < best_n:
                best_v, best_c, best_n = v, c, n
        c = best_c
        while c:
            b = c & (-c)
            w = b.bit_length() - 1
            img2 = dict(img)
            img2[best_v] = w
            rec(img2, used | (1 << w))
            c ^= b
    img0 = {v: v for v in fixed_pts}
    used0 = 0
    for v in fixed_pts:
        used0 |= 1 << v
    rec(dict(img0), used0)
    return sols


# ---------------------------------------------------------------------------
# Step 4: forced propagation with certificates (build_j2 machinery at 275)
# ---------------------------------------------------------------------------


def verify_cert(nbrs, img, mems, notmems, excl, targets):
    for w in range(NV):
        if all(w in nbrs[img[u]] for u in mems) \
                and all(w not in nbrs[img[u]] for u in notmems) \
                and all(w != img[u] for u in excl) \
                and w not in targets:
            return False
    return True


def lean_pin(nbrs, v, img, known, target_set, budget):
    mems, notmems = [], []
    used = set()
    while True:
        lean_cur = set(range(NV))
        for u in mems:
            lean_cur &= nbrs[img[u]]
        for u in notmems:
            lean_cur -= nbrs[img[u]]
        excl = [u for u in known
                if img[u] in lean_cur and img[u] not in target_set]
        leftover = lean_cur - {img[u] for u in excl} - target_set
        if not leftover and len(mems) + len(notmems) + len(excl) <= budget:
            return mems, notmems, excl
        best = None
        for u in known:
            if u in used:
                continue
            if v in nbrs[u]:
                red = lean_cur & nbrs[img[u]]
                kind = "mem"
            else:
                red = lean_cur - nbrs[img[u]]
                kind = "not"
            if len(red) < len(lean_cur) and (best is None
                                             or len(red) < len(best[0])):
                best = (red, u, kind)
        if best is None or len(mems) + len(notmems) >= budget - 1:
            return None
        _, u, kind = best
        used.add(u)
        (mems if kind == "mem" else notmems).append(u)


def forced_steps_partial(nbrs, images):
    img = dict(images)
    steps = []
    progress = True
    while progress and len(img) < NV:
        progress = False
        for v in range(NV):
            if v in img:
                continue
            known = list(img)
            cands = set(range(NV)) - set(img.values())
            for u in known:
                if v in nbrs[u]:
                    cands &= nbrs[img[u]]
                else:
                    cands -= nbrs[img[u]] | {img[u]}
            if len(cands) != 1:
                continue
            target = next(iter(cands))
            res = lean_pin(nbrs, v, img, known, {target}, 6)
            if res is None:
                continue
            mems, notmems, excl = res
            assert verify_cert(nbrs, img, mems, notmems, excl, {target}), \
                ("invalid step certificate", v, target)
            steps.append((v, target, mems, notmems, excl))
            img[v] = target
            progress = True
            break
    return steps, img


def pin_constraints_general(nbrs, v, img, target_set):
    res = lean_pin(nbrs, v, img, list(img), target_set, 5)
    assert res is not None, "split pin failed"
    mems, notmems, excl = res
    assert verify_cert(nbrs, img, mems, notmems, excl, target_set), \
        ("invalid split certificate", v)
    return mems, notmems, excl


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def main():
    rng = random.Random(20260725)
    data = build_u43.main()
    lines = data["lines"]
    nbr112 = data["nbr"]
    letters8 = data["letters"]
    chain = data["chain"]
    b30, b54, b9 = chain["b30"], chain["b54"], chain["b9"]

    # ------------------------------------------------------------------
    # hemisystems and the graph
    # ------------------------------------------------------------------
    hemi0 = find_hemisystem(lines, rng)
    hemis = hemi_orbit(hemi0, letters8)
    assert len(hemis) == 162, len(hemis)
    print("hemisystem orbit of size 162 found")

    hidx = {h: i for i, h in enumerate(hemis)}
    nbrs = build_graph(nbr112, hemis)
    print("srg(275,112,30,56) verified")

    masks = [0] * NV
    for v in range(NV):
        m = 0
        for w in nbrs[v]:
            m |= 1 << w
        masks[v] = m
    full = (1 << NV) - 1

    # ------------------------------------------------------------------
    # lifted generators and the order-3 mover
    # ------------------------------------------------------------------
    def hemi_perm(p112):
        return tuple(hidx[frozenset(p112[x] for x in h)] for h in hemis)

    def lift275(p112):
        hp = hemi_perm(p112)
        out = list(range(NV))
        for v in range(112):
            out[v] = p112[v]
        for i in range(162):
            out[112 + i] = 112 + hp[i]
        return tuple(out)

    lifts = {}
    for i, nme in enumerate(("e1", "e2", "e3", "e4"), start=1):
        lifts[nme] = lift275(letters8[nme])
        lifts[nme + "Inv"] = pinv_t(lifts[nme])
    for nme in ("e1", "e2", "e3", "e4"):
        p = lifts[nme]
        assert order_of(p) == 3
        for u in range(NV):
            assert frozenset(p[w] for w in nbrs[u]) == nbrs[p[u]]
    print("lifted generators preserve the graph, orders 3")

    rng2 = random.Random(777)
    j4 = None
    for attempt in range(50):
        target = rng2.randrange(112)
        r = find_aut(nbrs, masks, full, rng2, {STAR: target})
        if r is not None:
            j4 = tuple(r[v] for v in range(NV))
            break
    assert j4 is not None
    for u in range(NV):
        assert frozenset(j4[w] for w in nbrs[u]) == nbrs[j4[u]]

    # make the mover order 3 (odd order => even on every induced action)
    mover = None
    if order_of(j4) == 3:
        mover = j4
    else:
        rng3 = random.Random(999)
        names = sorted(lifts)
        for tries in range(20000):
            w = [names[rng3.randrange(len(names))]
                 for _ in range(rng3.randrange(1, 6))]
            p = j4
            for nme in w:
                p = pmul_t(lifts[nme], p)
            if p[STAR] == STAR:
                continue
            if order_of(p) == 3:
                mover = p
                break
    assert mover is not None
    assert order_of(mover) == 3 and mover[STAR] != STAR
    print("order-3 mover found: * ->", mover[STAR])

    letters10 = {"a": lifts["e1"], "aInv": lifts["e1Inv"],
                 "b": lifts["e2"], "bInv": lifts["e2Inv"],
                 "c": lifts["e3"], "cInv": lifts["e3Inv"],
                 "d": lifts["e4"], "dInv": lifts["e4Inv"],
                 "e": mover, "eInv": pinv_t(mover)}

    # ------------------------------------------------------------------
    # chain verification on the 275-graph (base *, 0, b30, b54, b9)
    # ------------------------------------------------------------------
    base = [STAR, 0, b30, b54, b9]
    stab275 = None  # implicit; orbits come from the U43 chain data

    def mcl_candidates(v, fixed):
        cands = set(range(NV)) - set(fixed)
        for u in fixed:
            if v in nbrs[u]:
                cands &= nbrs[u]
            else:
                cands -= nbrs[u] | {u}
        return cands

    orb112_275 = set(range(112))
    orb30_275 = set(chain["orb30"])
    orb54_275 = set(chain["orb54"])
    orb9_275 = set(chain["orb9"])
    assert mcl_candidates(0, [STAR]) == orb112_275
    assert mcl_candidates(b30, [STAR, 0]) == orb30_275
    assert mcl_candidates(b54, [STAR, 0, b30]) == orb54_275
    assert mcl_candidates(b9, [STAR, 0, b30, b54]) == orb9_275
    print("chain pins verified on the 275-graph: 275/112/30/54/9")

    # pin constraint selection (<= 6 hypotheses per level)
    img_id = {v: v for v in base}
    pin_l3 = pin_constraints_general(nbrs, b30, {STAR: STAR, 0: 0},
                                     orb30_275)
    pin_l4 = pin_constraints_general(
        nbrs, b54, {STAR: STAR, 0: 0, b30: b30}, orb54_275)
    pin_l5 = pin_constraints_general(
        nbrs, b9, {STAR: STAR, 0: 0, b30: b30, b54: b54}, orb9_275)
    print("level pins:", pin_l3, pin_l4, pin_l5)

    # ------------------------------------------------------------------
    # completions of the base: {id, t, tau, tau^-1}
    # ------------------------------------------------------------------
    comps = propagate_completions(nbrs, masks, full, base)
    assert len(comps) == 4, len(comps)
    ident = pid_t(NV)
    t_lift = lift275(data["tail_perms"][1])
    assert ident in comps and t_lift in comps
    outers = [c for c in comps if c not in (ident, t_lift)]
    assert len(outers) == 2
    tau = outers[0]
    assert order_of(tau) == 4 and pmul_t(tau, tau) == t_lift
    assert outers[1] == pinv_t(tau)
    print("base completions: id, t (order 2), tau, tau^-1 (order 4)")

    # edge-parity data
    edges = [(u, v) for u in range(NV) for v in sorted(nbrs[u]) if u < v]
    assert len(edges) == 15400
    eidx = {e: i for i, e in enumerate(edges)}

    def edge_fixed(p, e):
        u, v = e
        return (p[u] == u and p[v] == v) or (p[u] == v and p[v] == u)

    def edge_perm_sign(p):
        ep = [0] * len(edges)
        for i, (u, v) in enumerate(edges):
            a, b = p[u], p[v]
            ep[i] = eidx[(a, b) if a < b else (b, a)]
        seen = [False] * len(ep)
        s = 1
        for i in range(len(ep)):
            if not seen[i]:
                j = i
                ln = 0
                while not seen[j]:
                    seen[j] = True
                    j = ep[j]
                    ln += 1
                if ln % 2 == 0:
                    s = -s
        return s

    s_tau = sum(1 for e in edges if not edge_fixed(tau, e))
    s_t = sum(1 for e in edges if not edge_fixed(t_lift, e))
    a2 = (s_tau - s_t) // 2
    b4 = s_t // 4
    assert (s_tau - s_t) % 2 == 0 and s_t % 4 == 0
    assert (-1) ** (a2 + b4) == -1, "outer element is edge-even?!"
    assert edge_perm_sign(tau) == -1
    for nme in ("e1", "e2", "e3", "e4"):
        assert edge_perm_sign(lifts[nme]) == 1
    assert edge_perm_sign(mover) == 1
    print(f"edge parity: s(tau)={s_tau}, s(tau^2)={s_t}, "
          f"2-cycles {a2}, 4-cycles {b4}, sign -1 confirmed")

    # per-row moved-edge counts for the sharded Lean certificates
    def row_moved(p, lo, hi):
        cnt = 0
        for u in range(lo, hi):
            for v in nbrs[u]:
                if u < v and not edge_fixed(p, (u, v)):
                    cnt += 1
        return cnt

    def row_edges(lo, hi):
        cnt = 0
        for u in range(lo, hi):
            for v in nbrs[u]:
                if u < v:
                    cnt += 1
        return cnt

    EDGE_RANGES = [(lo, min(lo + 24, NV)) for lo in range(0, NV, 24)]
    edge_counts = [row_edges(lo, hi) for (lo, hi) in EDGE_RANGES]
    tau_counts = [row_moved(tau, lo, hi) for (lo, hi) in EDGE_RANGES]
    t_counts = [row_moved(t_lift, lo, hi) for (lo, hi) in EDGE_RANGES]
    assert sum(edge_counts) == 15400
    assert sum(tau_counts) == s_tau
    assert sum(t_counts) == s_t

    # ------------------------------------------------------------------
    # word tables
    # ------------------------------------------------------------------
    # level 1: BFS over the ten letters, * -> x
    l1_words = {STAR: []}
    frontier = [STAR]
    while frontier:
        nxt = []
        for x in frontier:
            for lname, lp in letters10.items():
                y = lp[x]
                if y not in l1_words:
                    l1_words[y] = l1_words[x] + [lname]
                    nxt.append(y)
        frontier = nxt
    assert sorted(l1_words) == list(range(NV))

    # levels 2..5 and tail: rename the U43 words (e1..e4 -> a..d)
    ren = {"e1": "a", "e1Inv": "aInv", "e2": "b", "e2Inv": "bInv",
           "e3": "c", "e3Inv": "cInv", "e4": "d", "e4Inv": "dInv"}

    def rename(w):
        return [ren[l] for l in w]

    l2_words = {x: rename(w) for x, w in data["l1_words"].items() if w}
    l3_words = {x: rename(w) for x, w in data["l2_words"].items()}
    l4_words = {x: rename(w) for x, w in data["l3_words"].items()}
    l5_words = {x: rename(w) for x, w in data["l4_words"].items()}
    tail_words = [rename(w) for w in data["tail_words"]]

    # sanity: renamed words act correctly on 275
    def eval275(w):
        p = pid_t(NV)
        for lname in w:
            p = pmul_t(letters10[lname], p)
        return p

    for x, w in itertools.islice(sorted(l2_words.items()), 0, 112, 13):
        p = eval275(w)
        assert p[STAR] == STAR and p[0] == x
    for x, w in sorted(l3_words.items()):
        p = eval275(w)
        assert p[STAR] == STAR and p[0] == 0 and p[b30] == x
    t2p = eval275(tail_words[1])
    assert all(t2p[v] == t_lift[v] for v in range(NV))
    print("word tables transferred and verified")

    # hemi words: fix *, move 112 -> any hemi vertex (letters a..d)
    letters8_275 = {k: letters10[k] for k in
                    ("a", "aInv", "b", "bInv", "c", "cInv", "d", "dInv")}
    hemi_words = {112: []}
    frontier = [112]
    while frontier:
        nxt = []
        for x in frontier:
            for lname, lp in letters8_275.items():
                y = lp[x]
                if y not in hemi_words:
                    hemi_words[y] = hemi_words[x] + [lname]
                    nxt.append(y)
        frontier = nxt
    assert sorted(hemi_words) == list(range(112, 274))
    print("hemi orbit words built (162)")

    # ------------------------------------------------------------------
    # final-stabilizer propagation tree
    # ------------------------------------------------------------------
    tree = build_final_tree(nbrs, base, comps, ident, t_lift, tau)

    # ------------------------------------------------------------------
    # emit
    # ------------------------------------------------------------------
    (MCLDIR / "Certificates").mkdir(parents=True, exist_ok=True)
    (MCLDIR / "Certificates" / "GraphShards").mkdir(parents=True,
                                                    exist_ok=True)
    (MCLDIR / "Certificates" / "EdgeShards").mkdir(parents=True,
                                                   exist_ok=True)
    (MCLDIR / "FamilyHomShards").mkdir(parents=True, exist_ok=True)
    gen_permutations(letters10, mover)
    gen_generated_subgroup()
    gen_families(hemis)
    gen_graphdata(nbrs)
    gen_graphshards(nbrs)
    gen_graph(nbrs, chain, b30, b54, b9, pin_l3, pin_l4, pin_l5)
    gen_chain_words(l1_words, l2_words, l3_words, l4_words, l5_words,
                    hemi_words, tail_words, b30, b54, b9)
    gen_edge_parity(tau, t_lift, EDGE_RANGES, edge_counts, tau_counts,
                    t_counts, s_tau, s_t)
    gen_final_stabilizer(tree, ident, t_lift, tau, nbrs, base)
    gen_familyhom(letters8, hemis, hidx)
    print("wrote generated Lean files under", MCLDIR)
    return dict(nbrs=nbrs, hemis=hemis, letters10=letters10,
                comps=comps, tau=tau, t_lift=t_lift, base=base,
                l1_words=l1_words, hemi_words=hemi_words,
                edge_counts=(s_tau, s_t))


def build_final_tree(nbrs, base, comps, ident, t_lift, tau):
    """The build_j2-style certificate tree for the four completions."""
    lemmas = []
    kcount = [0]
    leaves = []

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
            stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 275,", "      ",
                              tail=f" → w = {target} := by")
            lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n"
                          "  decide +kernel\n")
            body = wrap_chain(args, "", f"{indent}  stepQ_{k} _",
                              indent + "    ")
            proof.append(f"{indent}have hv{v} : π {v} = {target} :=\n{body}")
            hname[v] = (f"hv{v}", str(target))

    def explore(images, hname, proof, indent, depth):
        img = dict(images)
        steps, img = forced_steps_partial(nbrs, img)
        emit_steps(steps, hname, proof, indent)
        if len(img) == NV:
            leaves.append((tuple(img[v] for v in range(NV)), proof, indent,
                           dict(hname)))
            return
        best_v, best_c = None, None
        for v in range(NV):
            if v in img:
                continue
            cands = set(range(NV)) - set(img.values())
            for u, iu in img.items():
                if v in nbrs[u]:
                    cands &= nbrs[iu]
                else:
                    cands -= nbrs[iu] | {iu}
            if best_c is None or len(cands) < len(best_c):
                best_v, best_c = v, cands
        cands = sorted(best_c)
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
        stmt = wrap_chain(hyps, " →", "    ∀ w : Fin 275,", "      ",
                          tail=f" → {concl} := by")
        lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n"
                      "  decide +kernel\n")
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
            img2 = dict(img)
            img2[best_v] = c
            explore(img2, hn, bproof, indent + "  ", depth + 1)
            branches.append(bproof)
        proof.append((indent, branches))

    hname0 = {STAR: ("h274", "274"), 0: ("h0", "0")}
    for v in base[2:]:
        hname0[v] = (f"h{v}", str(v))
    proof0 = []
    explore({v: v for v in base}, hname0, proof0, "  ", 0)
    assert len(leaves) == 4, len(leaves)
    return lemmas, proof0, leaves


# ---------------------------------------------------------------------------
# emission helpers
# ---------------------------------------------------------------------------


def formperm_product(p, n=275):
    parts = []
    for cyc in cycles_of_t(p) if isinstance(p, tuple) else cycles_of(p):
        toks = [str(x) for x in cyc]
        line = "List.formPerm ([" + ", ".join(toks) + f"] : List (Fin {n}))"
        if len(line) > 92:
            line = wrap_chain(toks, ",", "List.formPerm ([", "      ",
                              tail=f"] : List (Fin {n}))", width=92)
        parts.append(line)
    if not parts:
        return "1"
    return (" *\n    ").join(parts)


def fin_lit(pts, n=275):
    toks = [str(x) for x in sorted(pts)]
    s = "({" + ", ".join(toks) + "}" + f" : Finset (Fin {n}))"
    if len(s) <= 92:
        return s
    return wrap_chain(toks, ",", "({", "      ",
                      tail="}" + f" : Finset (Fin {n}))", width=92)


def finset_mk_lit(pts, n=275):
    """A Finset literal in normal form: coe of a strictly sorted list
    with a linear-cost nodup proof (sortedness chain), so membership
    tests never re-normalize an insert chain and elaboration stays
    linear in the row length."""
    toks = [str(x) for x in sorted(pts)]
    inner = wrap_chain(
        toks, ",", "(⟨↑([", "      ",
        tail=(f"] : List (Fin {n})), Multiset.coe_nodup.mpr "
              "((List.chain'_iff_pairwise.mp (by decide)).imp "
              f"(fun h => ne_of_lt h))⟩ : Finset (Fin {n}))"),
        width=92)
    return inner


def gen_permutations(letters10, mover):
    names = [("mcla", "a"), ("mclb", "b"), ("mclc", "c"), ("mcld", "d"),
             ("mcle", "e")]
    body = []
    for nm, l in names:
        doc = ("the order-3 mover (an automorphism moving `*`)"
               if l == "e" else
               f"the `U43` generator `u43e{'abcd'.index(l) + 1}` acting on "
               "the 275 vertices (fixing `*`)")
        p = letters10[l]
        q = pinv_t(p)
        fwd = wrap_chain([str(x) for x in p], ",", "  [", "   ", tail="]")
        inv = wrap_chain([str(x) for x in q], ",", "  [", "   ", tail="]")
        body.append(f"""
set_option maxHeartbeats 6400000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- Value table of `{nm}`. -/
def {nm}Fwd : List (Fin 275) :=
{fwd}

set_option maxHeartbeats 6400000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- Inverse value table of `{nm}`. -/
def {nm}Inv : List (Fin 275) :=
{inv}

set_option maxHeartbeats 6400000 in
-- The 275-point bijectivity certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
private theorem {nm}_leftInv :
    ∀ x : Fin 275, ({nm}Inv.getD ({nm}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- The 275-point bijectivity certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
private theorem {nm}_rightInv :
    ∀ x : Fin 275, ({nm}Fwd.getD ({nm}Inv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- Generator `{nm}`: {doc}. -/
def {nm} : Perm275 :=
  ⟨fun x => {nm}Fwd.getD x.1 0, fun x => {nm}Inv.getD x.1 0,
    {nm}_leftInv, {nm}_rightInv⟩
""")
    text = f"""{HEADER}import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Explicit degree-275 permutations for McL

The first four generators are the `U43` generators acting on the 275
vertices of the McLaughlin graph (natural action on the 112 lines,
subset action on the 162 hemisystems, fixing `* = 274`).  The fifth is
an order-3 automorphism of the graph moving `*`, found by
`scripts/build_mcl.py`.  All five have order 3, which the edge-parity
certificate uses: an odd-order permutation induces an even permutation
on every finite set it acts on.

The permutations are committed as forward/inverse value tables with
kernel-checked bijectivity, keeping every later kernel reduction cheap.
-/

namespace Sporadic

set_option Elab.async false

/-- The ambient permutation group for the 275-vertex action. -/
abbrev Perm275 : Type := Equiv.Perm (Fin 275)
{"".join(body)}
end Sporadic
"""
    (MCLDIR / "Permutations.lean").write_text(text)


def gen_generated_subgroup():
    text = f"""{HEADER}import Mathlib.Algebra.Group.Subgroup.Finite
import FiniteSimpleGroups.Sporadic.McL.Permutations

/-!
# The generated subgroup

`McL` is the subgroup of `Equiv.Perm (Fin 275)` generated by the five
explicit permutations.  All five generators have order 3; the cube
certificates below feed the edge-parity argument (the sign of the
induced edge permutation is a homomorphism into `ℤˣ`, and an element
of odd order maps to `1`).
-/

namespace Sporadic

/-- The subgroup generated by the five degree-275 generators. -/
def McLSubgroup : Subgroup Perm275 :=
  Subgroup.closure ({{mcla, mclb, mclc, mcld, mcle}} : Set Perm275)

/-- The experimental McLaughlin group `McL`, as a type. -/
abbrev McL : Type :=
  McLSubgroup

instance instGroupMcL : Group McL :=
  inferInstance

noncomputable instance instFintypeMcL : Fintype McL := by
  classical
  infer_instance

theorem mcla_mem : mcla ∈ McLSubgroup :=
  Subgroup.subset_closure (by simp)

theorem mclb_mem : mclb ∈ McLSubgroup :=
  Subgroup.subset_closure (by simp)

theorem mclc_mem : mclc ∈ McLSubgroup :=
  Subgroup.subset_closure (by simp)

theorem mcld_mem : mcld ∈ McLSubgroup :=
  Subgroup.subset_closure (by simp)

theorem mcle_mem : mcle ∈ McLSubgroup :=
  Subgroup.subset_closure (by simp)
"""
    for nm in ("mcla", "mclb", "mclc", "mcld", "mcle"):
        text += f"""
set_option maxHeartbeats 25600000 in
-- The 275-point generator-cube certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
/-- `{nm}` has order dividing 3 (odd, hence edge-even). -/
theorem {nm}_cube : {nm} ^ 3 = 1 := by
  apply Equiv.ext
  decide +kernel
"""
    text += """
end Sporadic
"""
    (MCLDIR / "GeneratedSubgroup.lean").write_text(text)


def gen_families(hemis):
    hemi_lits = ",\n".join("    " + fin_lit(h, n=112) for h in hemis)
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.U43.Basic

/-!
# The 162 hemisystems behind the McLaughlin graph

Each hemisystem is a 56-line subset of the 112 totally isotropic lines
meeting every pencil in exactly two lines; the 162 listed here form one
`U43`-orbit.  `U43` acts by taking images; the index certificates below
make this action available to the Lean-side construction of the
275-vertex representation `χ : U43 →* Perm275`.
-/

namespace Sporadic
namespace McLCertificates
namespace Families

open U43

set_option Elab.async false

set_option maxRecDepth 80000 in
/-- The 162 hemisystems. -/
def hemiList : List (Finset (Fin 112)) :=
  [
{hemi_lits}
  ]

set_option maxRecDepth 400000 in
theorem hemiList_length : hemiList.length = 162 := by
  decide

/-- The hemisystem with index `i` (proof-free indexing). -/
def hemiAt (i : Fin 162) : Finset (Fin 112) :=
  hemiList.getD i.1 ∅

theorem hemiAt_eq_getElem (i : Fin 162) :
    hemiAt i = hemiList[i.1]'(by rw [hemiList_length]; exact i.2) := by
  rw [hemiAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hemiList_length]; exact i.2)]
  rfl

/-- The hemisystems as a finset. -/
def hemis : Finset (Finset (Fin 112)) :=
  hemiList.toFinset

theorem hemiAt_mem (i : Fin 162) : hemiAt i ∈ hemis := by
  rw [hemis, hemiAt_eq_getElem]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

theorem mem_hemiList_exists_at {{H : Finset (Fin 112)}}
    (hH : H ∈ hemiList) : ∃ i : Fin 162, H = hemiAt i := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hH
  have hn' : n < 162 := by rwa [hemiList_length] at hn
  exact ⟨⟨n, hn'⟩, (hemiAt_eq_getElem ⟨n, hn'⟩).symm⟩

/-- The image of a hemisystem under a degree-112 permutation. -/
def hemiMap (g : Perm112) (H : Finset (Fin 112)) : Finset (Fin 112) :=
  H.image g

@[simp]
theorem hemiMap_one (H : Finset (Fin 112)) : hemiMap (1 : Perm112) H = H := by
  ext x
  simp [hemiMap]

@[simp]
theorem hemiMap_mul (g h : Perm112) (H : Finset (Fin 112)) :
    hemiMap (g * h) H = hemiMap g (hemiMap h H) := by
  ext x
  simp [hemiMap]

/-- A permutation preserves the hemisystem family. -/
def PreservesHemis (g : Perm112) : Prop :=
  (∀ H ∈ hemiList, hemiMap g H ∈ hemis) ∧
  (∀ H ∈ hemiList, hemiMap g⁻¹ H ∈ hemis)
"""
    # per-letter index tables are emitted by gen_familyhom's data section;
    # here we only need image certificates for the eight letters
    (MCLDIR / "Certificates" / "Families.lean").write_text(
        text + FAMILIES_TAIL)


FAMILIES_TAIL = """
theorem preservesHemis_one : PreservesHemis 1 := by
  refine ⟨?_, ?_⟩ <;> intro H hH <;>
    simp only [inv_one, hemiMap_one] <;>
    exact List.mem_toFinset.mpr hH

theorem mem_hemiList_of_mem {H : Finset (Fin 112)} (h : H ∈ hemis) :
    H ∈ hemiList :=
  List.mem_toFinset.mp h

theorem preservesHemis_mul {g h : Perm112}
    (hg : PreservesHemis g) (hh : PreservesHemis h) :
    PreservesHemis (g * h) := by
  refine ⟨?_, ?_⟩
  · intro H hH
    rw [hemiMap_mul]
    exact hg.1 _ (mem_hemiList_of_mem (hh.1 H hH))
  · intro H hH
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by simp, hemiMap_mul]
    exact hh.2 _ (mem_hemiList_of_mem (hg.2 H hH))

theorem preservesHemis_inv {g : Perm112}
    (hg : PreservesHemis g) : PreservesHemis g⁻¹ := by
  refine ⟨hg.2, ?_⟩
  simpa using hg.1

end Families
end McLCertificates
end Sporadic
"""


def gen_graphdata(nbrs):
    CH = 55
    chunk_defs = []
    for ci in range(0, NV, CH):
        rows = ",\n".join(
            wrap_chain([str(x) for x in sorted(nbrs[v])], ",", "    [",
                       "     ", tail="]")
            for v in range(ci, min(ci + CH, NV)))
        chunk_defs.append(
            "set_option maxHeartbeats 25600000 in\n"
            "-- Large generated data literal; elaboration only, no proof"
            " content.\n"
            "set_option maxRecDepth 400000 in\n"
            f"/-- Neighbour rows `{ci}`..`{min(ci + CH, NV) - 1}`"
            " (plain sorted lists). -/\n"
            f"def nbrsRowChunk{ci // CH} : List (List (Fin 275)) :=\n"
            "  [\n"
            f"{rows}\n"
            "  ]\n")
    chunk_body = "\n".join(chunk_defs)
    nchunks = (NV + CH - 1) // CH
    disp = ["/-- The sorted neighbour row of a vertex (chunked"
            " dispatch). -/",
            "def nbrsRow (v : Fin 275) : List (Fin 275) :="]
    for ci in range(nchunks - 1):
        off = "" if ci == 0 else f" - {ci * CH}"
        disp.append(
            f"  {'if' if ci == 0 else 'else if'} v.1 < {ci * CH + CH}"
            f" then nbrsRowChunk{ci}.getD (v.1{off}) []")
    disp.append(f"  else nbrsRowChunk{nchunks - 1}.getD (v.1 - "
                f"{(nchunks - 1) * CH}) []")
    disp_body = "\n".join(disp)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.GeneratedSubgroup

/-!
# McLaughlin graph neighbour rows

The neighbour table of `srg(275, 112, 30, 56)` as plain sorted lists
(chunked, `getD` dispatch).  Distinctness and the finset packaging live
in the follow-up modules.
-/

namespace Sporadic
namespace McLCertificates
namespace Graph

set_option Elab.async false

{chunk_body}
{disp_body}

end Graph
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "GraphRows.lean").write_text(text)

    nd_ranges = [(lo, min(lo + 6, NV)) for lo in range(0, NV, 6)]
    halves = [nd_ranges[:len(nd_ranges) // 2], nd_ranges[len(nd_ranges) // 2:]]
    previous = "FiniteSimpleGroups.Sporadic.McL.Certificates.GraphRows"
    for si, half in enumerate(halves):
        thms = "\n".join(
            f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a narrow row range.
set_option maxRecDepth 400000 in
theorem rowNodup_{lo:03d}_{hi:03d} :
    ∀ v : Fin 275, {lo} ≤ v.val → v.val < {hi} →
      (nbrsRow v).Nodup := by
  decide +kernel
""" for (lo, hi) in half)
        module = ("FiniteSimpleGroups.Sporadic.McL.Certificates."
                  f"GraphNodup{'AB'[si]}")
        text = f"""{HEADER}import {previous}

/-!
# Neighbour-row distinctness ({si + 1}/2)
-/

namespace Sporadic
namespace McLCertificates
namespace Graph

set_option Elab.async false

{thms}
end Graph
end McLCertificates
end Sporadic
"""
        (MCLDIR / "Certificates" / f"GraphNodup{'AB'[si]}.lean").write_text(
            text)
        previous = module

    nd_disj = "\n".join(
        ("      " + ("∨ " if lo > 0 else "") +
         f"({lo} ≤ v.val ∧ v.val < {hi})")
        for (lo, hi) in nd_ranges)
    nd_pats = " | ".join("⟨hlo, hhi⟩" for _ in nd_ranges)
    nd_cases = "\n".join(
        f"  · exact rowNodup_{lo:03d}_{hi:03d} v hlo hhi"
        for (lo, hi) in nd_ranges)
    text = f"""{HEADER}import {previous}

/-!
# McLaughlin graph certificate data

`nbrs` packages the committed sorted neighbour rows as finsets in
normal form — a membership test is a plain list walk, never an
insert-chain normalization.
-/

namespace Sporadic
namespace McLCertificates
namespace Graph

/-- Every committed neighbour row is duplicate-free. -/
theorem nbrsRow_nodup : ∀ v : Fin 275, (nbrsRow v).Nodup := by
  intro v
  have hlt := v.isLt
  rcases (by omega :
{nd_disj}) with
    {nd_pats}
{nd_cases}

/-- The neighbours of a vertex, as a normal-form finset. -/
def nbrs (v : Fin 275) : Finset (Fin 275) :=
  ⟨↑(nbrsRow v), Multiset.coe_nodup.mpr (nbrsRow_nodup v)⟩

/-- A permutation maps neighbour sets to neighbour sets. -/
def PreservesNbrs (g : Perm275) : Prop :=
  ∀ v : Fin 275, (nbrs v).image g = nbrs (g v)

/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 275`. -/
def HoldsOn (lo hi : Nat) (P : Fin 275 → Prop) : Prop :=
  ∀ v : Fin 275, lo ≤ v.val → v.val < hi → P v

end Graph
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "GraphData.lean").write_text(text)


GRAPH_SHARD_WIDTH = 4


def gen_graphshards(nbrs):
    ranges = [(lo, min(lo + GRAPH_SHARD_WIDTH, NV))
              for lo in range(0, NV, GRAPH_SHARD_WIDTH)]

    def cn_wit(u, v):
        if v in nbrs[u] or u == v:
            return 0
        return min(nbrs[u] & nbrs[v])

    def cnn_wit(u, v):
        if v not in nbrs[u]:
            return 0
        for w in range(NV):
            if w != u and w != v and w not in nbrs[u] and w not in nbrs[v]:
                return w
        raise AssertionError

    previous = "FiniteSimpleGroups.Sporadic.McL.Certificates.GraphData"
    shard_dir = MCLDIR / "Certificates" / "GraphShards"
    expected = {f"Shard{si:02d}.lean" for si in range(len(ranges))}
    for old in shard_dir.glob("Shard*.lean"):
        if old.name not in expected:
            old.unlink()
    for si, (lo, hi) in enumerate(ranges):
        tag = f"{lo:03d}_{hi:03d}"
        module = ("FiniteSimpleGroups.Sporadic.McL.Certificates."
                  f"GraphShards.Shard{si:02d}")
        cn_rows = ",\n".join(
            wrap_chain([str(cn_wit(u, v)) for v in range(NV)], ",",
                       "    [", "     ", tail="]")
            for u in range(lo, hi))
        cnn_rows = ",\n".join(
            wrap_chain([str(cnn_wit(u, v)) for v in range(NV)], ",",
                       "    [", "     ", tail="]")
            for u in range(lo, hi))
        text = f"""{HEADER}import {previous}

/-!
# McLaughlin graph kernel-check shard {si + 1}/{len(ranges)}

This module checks every vertex in the half-open range `[{lo}, {hi})`.
The diameter certificates carry committed witness tables, so the kernel
verifies two memberships per pair instead of searching.
-/

namespace Sporadic
namespace McLCertificates
namespace Graph
namespace Shards

set_option Elab.async false
"""
        text += f"""
set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the row cardinalities are spine walks.
set_option maxRecDepth 1000000 in
/-- Kernel check of the row cardinality on the range `[{lo}, {hi})`. -/
theorem nbrs_card_{tag} :
    HoldsOn {lo} {hi} (fun v : Fin 275 => (nbrs v).card = 112) := by
  unfold HoldsOn
  decide +kernel
"""
        for nm in ("mcla", "mclb", "mclc", "mcld", "mcle"):
            text += f"""
set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the quantifier runs over the 112-entry
-- row, not over all 275 vertices.
set_option maxRecDepth 1000000 in
/-- Kernel membership check for `{nm}` on the vertex range
`[{lo}, {hi})`. -/
theorem {nm}_maps_nbrs_{tag} :
    HoldsOn {lo} {hi} (fun v : Fin 275 =>
      ∀ w ∈ nbrsRow v, {nm} w ∈ nbrsRow ({nm} v)) := by
  unfold HoldsOn
  decide +kernel
"""
        text += f"""
set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the quantifier runs over the 112-entry
-- row, not over all 275 vertices.
set_option maxRecDepth 1000000 in
/-- Kernel check of adjacency symmetry for outer vertices in
the range `[{lo}, {hi})`. -/
theorem mem_nbrs_symm_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 275 =>
      ∀ v ∈ nbrsRow u, u ∈ nbrsRow v) := by
  unfold HoldsOn
  decide +kernel

set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
private def cnWit_{tag} : List (List (Fin 275)) :=
  [
{cn_rows}
  ]

/-- Common-neighbour witness lookup for this range. -/
private def cnw_{tag} (u v : Fin 275) : Fin 275 :=
  (cnWit_{tag}.getD (u.1 - {lo}) []).getD v.1 0

set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the witnesses are committed data.
set_option maxRecDepth 1000000 in
private theorem cn_wit_ok_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 275 =>
      ∀ v : Fin 275, u ≠ v → v ∉ nbrs u →
        cnw_{tag} u v ∈ nbrs u ∧ cnw_{tag} u v ∈ nbrs v) := by
  unfold HoldsOn
  decide +kernel

/-- Any two distinct non-adjacent vertices with outer vertex in the
range have a common neighbour. -/
theorem common_nbr_exists_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 275 =>
      ∀ v : Fin 275, u ≠ v → v ∉ nbrs u →
        ∃ w : Fin 275, w ∈ nbrs u ∧ w ∈ nbrs v) :=
  fun u hlo hhi v hne hnadj =>
    ⟨cnw_{tag} u v, (cn_wit_ok_{tag} u hlo hhi v hne hnadj).1,
      (cn_wit_ok_{tag} u hlo hhi v hne hnadj).2⟩

set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
private def cnnWit_{tag} : List (List (Fin 275)) :=
  [
{cnn_rows}
  ]

/-- Common-non-neighbour witness lookup for this range. -/
private def cnnw_{tag} (u v : Fin 275) : Fin 275 :=
  (cnnWit_{tag}.getD (u.1 - {lo}) []).getD v.1 0

set_option maxHeartbeats 25600000 in
-- Generated finite reduction; the witnesses are committed data.
set_option maxRecDepth 1000000 in
private theorem cnn_wit_ok_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 275 =>
      ∀ v : Fin 275, v ∈ nbrs u →
        cnnw_{tag} u v ∉ nbrs u ∧ cnnw_{tag} u v ∉ nbrs v ∧
          cnnw_{tag} u v ≠ u ∧ cnnw_{tag} u v ≠ v) := by
  unfold HoldsOn
  decide +kernel

/-- Any two adjacent vertices with outer vertex in the range have a
common non-neighbour distinct from both. -/
theorem common_non_nbr_exists_{tag} :
    HoldsOn {lo} {hi} (fun u : Fin 275 =>
      ∀ v : Fin 275, v ∈ nbrs u →
        ∃ w : Fin 275, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v) :=
  fun u hlo hhi v hadj =>
    ⟨cnnw_{tag} u v, (cnn_wit_ok_{tag} u hlo hhi v hadj).1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.2.1,
      (cnn_wit_ok_{tag} u hlo hhi v hadj).2.2.2⟩

end Shards
end Graph
end McLCertificates
end Sporadic
"""
        (shard_dir / f"Shard{si:02d}.lean").write_text(text)
        previous = module
    return ranges


def pin_stmt(mems, notmems, excl, img, target_lit):
    hyps = []
    for u in mems:
        hyps.append(f"w ∈ nbrs {img[u]}")
    for u in notmems:
        hyps.append(f"w ∉ nbrs {img[u]}")
    for u in excl:
        hyps.append(f"w ≠ {img[u]}")
    return wrap_chain(hyps, " →", "    ∀ w : Fin 275,", "      ",
                      tail=f" → w ∈ {target_lit} := by")


def gen_graph(nbrs, chain, b30, b54, b9, pin_l3, pin_l4, pin_l5):
    ranges = [(lo, min(lo + GRAPH_SHARD_WIDTH, NV))
              for lo in range(0, NV, GRAPH_SHARD_WIDTH)]
    last = ("FiniteSimpleGroups.Sporadic.McL.Certificates.GraphShards."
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

    img_id = {STAR: STAR, 0: 0, b30: b30, b54: b54, b9: b9}

    text = f"""{HEADER}import {last}

/-!
# The McLaughlin graph certificate workspace

Shard assembly plus the structural pins used by the stabilizer chain
(base `*(274), 0, {b30}, {b54}, {b9}`, orbit sizes
`275, 112, 30, 54, 9`, and a two-element final stabilizer handled by
`FinalStabilizer.lean` together with the edge-parity certificate).
-/

namespace Sporadic
namespace McLCertificates
namespace Graph

private theorem holdsOn_union {{lo mid hi : Nat}} {{P : Fin 275 → Prop}}
    (h₁ : HoldsOn lo mid P) (h₂ : HoldsOn mid hi P) :
    HoldsOn lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

private theorem holdsOn_all {{P : Fin 275 → Prop}}
    (h : HoldsOn 0 275 P) : ∀ v : Fin 275, P v := by
  intro v
  exact h v (Nat.zero_le _) v.isLt

private theorem holdsOn_blocks {{P : Fin 275 → Prop}}
{block_args} :
    ∀ v : Fin 275, P v := by
{chr(10).join(block_steps)}
  exact holdsOn_all {accumulated}
"""
    card_args = "\n".join(
        f"    Shards.nbrs_card_{lo:03d}_{hi:03d}" for lo, hi in ranges)
    text += f"""
/-- Membership in a neighbour finset is membership in its row. -/
theorem mem_nbrs_iff {{w v : Fin 275}} :
    w ∈ nbrs v ↔ w ∈ nbrsRow v := by
  rw [nbrs]
  exact Multiset.mem_coe

/-- Every neighbour set has exactly 112 elements. -/
theorem nbrs_card_all : ∀ v : Fin 275, (nbrs v).card = 112 := by
  exact holdsOn_blocks
{card_args}
"""
    for nm in ("mcla", "mclb", "mclc", "mcld", "mcle"):
        shard_args = "\n".join(
            f"    Shards.{nm}_maps_nbrs_{lo:03d}_{hi:03d}"
            for lo, hi in ranges)
        text += f"""
private theorem {nm}_maps_nbrs :
    ∀ v : Fin 275, ∀ w ∈ nbrsRow v, {nm} w ∈ nbrsRow ({nm} v) := by
  exact holdsOn_blocks
{shard_args}

/-- The sharded membership certificates and the cardinality counts give
the neighbour-map certificate for `{nm}`. -/
theorem {nm}_preserves_nbrs : PreservesNbrs {nm} := by
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact mem_nbrs_iff.mpr ({nm}_maps_nbrs v u (mem_nbrs_iff.mp hu))
  · rw [Finset.card_image_of_injective _ {nm}.injective,
      nbrs_card_all v, nbrs_card_all ({nm} v)]
"""
    shard_args = "\n".join(
        f"    Shards.mem_nbrs_symm_{lo:03d}_{hi:03d}" for lo, hi in ranges)
    text += f"""
/-- Adjacency is symmetric. -/
theorem mem_nbrs_symm : ∀ u v : Fin 275, u ∈ nbrs v → v ∈ nbrs u := by
  have h := holdsOn_blocks (P := fun u : Fin 275 =>
    ∀ v ∈ nbrsRow u, u ∈ nbrsRow v)
{shard_args}
  intro u v huv
  exact mem_nbrs_iff.mpr (h v u (mem_nbrs_iff.mp huv))
"""
    shard_args = "\n".join(
        f"    Shards.common_nbr_exists_{lo:03d}_{hi:03d}"
        for lo, hi in ranges)
    text += f"""
/-- The graph has diameter two. -/
theorem common_nbr_exists :
    ∀ u v : Fin 275, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 275, w ∈ nbrs u ∧ w ∈ nbrs v := by
  have h := holdsOn_blocks (P := fun u : Fin 275 =>
    ∀ v : Fin 275, u ≠ v → v ∉ nbrs u →
      ∃ w : Fin 275, w ∈ nbrs u ∧ w ∈ nbrs v)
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
    ∀ u v : Fin 275, v ∈ nbrs u →
      ∃ w : Fin 275, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v := by
  have h := holdsOn_blocks (P := fun u : Fin 275 =>
    ∀ v : Fin 275, v ∈ nbrs u →
      ∃ w : Fin 275, w ∉ nbrs u ∧ w ∉ nbrs v ∧ w ≠ u ∧ w ≠ v)
{shard_args}
  intro u v hadj
  exact h u v hadj

/-! ## Closure certificates -/

theorem PreservesNbrs.one : PreservesNbrs (1 : Perm275) := by
  intro v
  simp

theorem PreservesNbrs.mul {{g h : Perm275}}
    (hg : PreservesNbrs g) (hh : PreservesNbrs h) :
    PreservesNbrs (g * h) := by
  intro v
  have : (nbrs v).image ⇑(g * h) = ((nbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [this, hh v, hg (h v)]
  rfl

theorem PreservesNbrs.inv {{g : Perm275}}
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

/-- Every element of the generated subgroup preserves the neighbour
map. -/
theorem McL_preserves_nbrs (g : McL) : PreservesNbrs g.1 := by
  exact Subgroup.closure_induction
    (p := fun x hx => PreservesNbrs x)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact mcla_preserves_nbrs
      · exact mclb_preserves_nbrs
      · exact mclc_preserves_nbrs
      · exact mcld_preserves_nbrs
      · exact mcle_preserves_nbrs)
    PreservesNbrs.one
    (fun x y _ _ hx hy => PreservesNbrs.mul hx hy)
    (fun x _ hx => PreservesNbrs.inv hx)
    g.2

/-! ## Transport lemmas for propagation -/

/-- The image of a neighbour is a neighbour of the image. -/
theorem mem_nbrs_map (π : Perm275) (hpres : PreservesNbrs π)
    {{u u' v : Fin 275}} (hu : π u = u') (hv : v ∈ nbrs u) :
    π v ∈ nbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem π hv

/-- The image of a non-neighbour is a non-neighbour of the image. -/
theorem not_mem_nbrs_map (π : Perm275) (hpres : PreservesNbrs π)
    {{u u' v : Fin 275}} (hu : π u = u') (hv : v ∉ nbrs u) :
    π v ∉ nbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (π.injective hww ▸ hw)

/-- Distinct points have distinct images. -/
theorem ne_of_value (π : Perm275) {{u w e : Fin 275}}
    (hu : π u = e) (hne : w ≠ u) : π w ≠ e := fun h =>
  hne (π.injective (h.trans hu.symm))

/-! ## Structural pins used by the stabilizer chain -/

/-- The 112 line-vertices. -/
def lineVertices : Finset (Fin 275) :=
  {fin_lit(range(112))}

/-- The level-three orbit (30 vertices). -/
def orb30Set : Finset (Fin 275) :=
  {fin_lit(chain["orb30"])}

/-- The level-four orbit (54 vertices). -/
def orb54Set : Finset (Fin 275) :=
  {fin_lit(chain["orb54"])}

/-- The level-five orbit (9 vertices). -/
def orb9Set : Finset (Fin 275) :=
  {fin_lit(chain["orb9"])}

set_option maxRecDepth 400000 in
/-- The neighbours of `*` are exactly the 112 line-vertices. -/
theorem nbrs_star : nbrs 274 = lineVertices := by
  decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 400000 in
/-- The level-three orbit pin. -/
theorem pin_orb30 :
{pin_stmt(*pin_l3, img_id, "orb30Set")}
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 400000 in
/-- The level-four orbit pin. -/
theorem pin_orb54 :
{pin_stmt(*pin_l4, img_id, "orb54Set")}
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 400000 in
/-- The level-five orbit pin. -/
theorem pin_orb9 :
{pin_stmt(*pin_l5, img_id, "orb9Set")}
  decide +kernel

end Graph
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "Graph.lean").write_text(text)


def gen_chain_words(l1_words, l2_words, l3_words, l4_words, l5_words,
                    hemi_words, tail_words, b30, b54, b9):
    tail_lits = ",\n".join(fmt_word_wrapped(w) for w in tail_words)
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.Certificates.Words
import FiniteSimpleGroups.Sporadic.McL.Certificates.Graph

/-!
# Stabilizer-chain certificates

Verified word data for the cardinality route with base
`*(274), 0, {b30}, {b54}, {b9}` and orbit sizes
`275, 112, 30, 54, 9`, with a two-element final stabilizer:

* `levelOneWord x` sends `*` to `x` (all ten letters);
* `levelTwoWord`..`levelFiveWord` are words in the `U43` letters
  `a..d` (which fix `*`), transferred from the U43 layer;
* `hemiWord x` fixes `*` and sends `112` to the hemisystem vertex `x`
  (used by the rank-3 simplicity argument);
* `tailWordList` gives the two final-stabilizer elements.
-/

namespace Sporadic
namespace McLCertificates
namespace StabilizerChain

open Graph

/-- The product of the target stabilizer-chain indices. -/
theorem target_index_product :
    275 * 112 * 30 * 54 * 9 * 2 = 898128000 := by
  norm_num

/-- First-step words: `levelOneWord x` sends `*` to `x`. -/
def levelOneWord (x : Fin 275) : Word :=
  match x.val with
{word_table(l1_words)}

/-- Words fixing `*` and sending `0` to any line-vertex. -/
def levelTwoWord (x : Fin 275) : Word :=
  match x.val with
{word_table({k: v for k, v in l2_words.items()})}

/-- Words fixing `*, 0` and sending `{b30}` through the 30-orbit. -/
def levelThreeWord (x : Fin 275) : Word :=
  match x.val with
{word_table(l3_words)}

/-- Words fixing `*, 0, {b30}` and sending `{b54}` through the
54-orbit. -/
def levelFourWord (x : Fin 275) : Word :=
  match x.val with
{word_table(l4_words)}

/-- Words fixing `*, 0, {b30}, {b54}` and sending `{b9}` through the
9-orbit. -/
def levelFiveWord (x : Fin 275) : Word :=
  match x.val with
{word_table(l5_words)}

/-- Words fixing `*` and sending `112` to any hemisystem vertex. -/
def hemiWord (x : Fin 275) : Word :=
  match x.val with
{word_table(hemi_words)}

/-- The two final-stabilizer words. -/
def tailWordList : List Word :=
  [
{tail_lits}
  ]

set_option maxRecDepth 400000 in
/-- The first-step certificate words send `*` to every vertex. -/
theorem levelOneWord_maps_star_all :
    ∀ x : Fin 275, (Word.eval (levelOneWord x)) (274 : Fin 275) = x := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The second-step certificate words fix `*`. -/
theorem levelTwoWord_fixes_star_all :
    ∀ x : Fin 275, x ∈ nbrs 274 →
      (Word.eval (levelTwoWord x)) (274 : Fin 275) = 274 := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The second-step certificate words send `0` to the requested
vertex. -/
theorem levelTwoWord_maps_0_all :
    ∀ x : Fin 275, x ∈ nbrs 274 →
      (Word.eval (levelTwoWord x)) (0 : Fin 275) = x := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The third-step certificate words fix `*` and `0`. -/
theorem levelThreeWord_fixes_all :
    ∀ x : Fin 275, x ∈ orb30Set →
      (Word.eval (levelThreeWord x)) (274 : Fin 275) = 274 ∧
      (Word.eval (levelThreeWord x)) (0 : Fin 275) = 0 := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The third-step certificate words send `{b30}` to the requested
vertex. -/
theorem levelThreeWord_maps_all :
    ∀ x : Fin 275, x ∈ orb30Set →
      (Word.eval (levelThreeWord x)) ({b30} : Fin 275) = x := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The fourth-step certificate words fix `*`, `0`, `{b30}`. -/
theorem levelFourWord_fixes_all :
    ∀ x : Fin 275, x ∈ orb54Set →
      (Word.eval (levelFourWord x)) (274 : Fin 275) = 274 ∧
      (Word.eval (levelFourWord x)) (0 : Fin 275) = 0 ∧
      (Word.eval (levelFourWord x)) ({b30} : Fin 275) = {b30} := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The fourth-step certificate words send `{b54}` to the requested
vertex. -/
theorem levelFourWord_maps_all :
    ∀ x : Fin 275, x ∈ orb54Set →
      (Word.eval (levelFourWord x)) ({b54} : Fin 275) = x := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The fifth-step certificate words fix `*`, `0`, `{b30}`, `{b54}`. -/
theorem levelFiveWord_fixes_all :
    ∀ x : Fin 275, x ∈ orb9Set →
      (Word.eval (levelFiveWord x)) (274 : Fin 275) = 274 ∧
      (Word.eval (levelFiveWord x)) (0 : Fin 275) = 0 ∧
      (Word.eval (levelFiveWord x)) ({b30} : Fin 275) = {b30} ∧
      (Word.eval (levelFiveWord x)) ({b54} : Fin 275) = {b54} := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The fifth-step certificate words send `{b9}` to the requested
vertex. -/
theorem levelFiveWord_maps_all :
    ∀ x : Fin 275, x ∈ orb9Set →
      (Word.eval (levelFiveWord x)) ({b9} : Fin 275) = x := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The hemi words fix `*`. -/
theorem hemiWord_fixes_star_all :
    ∀ x : Fin 275, x ∉ nbrs 274 → x ≠ 274 →
      (Word.eval (hemiWord x)) (274 : Fin 275) = 274 := by
  decide

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 400000 in
/-- The hemi words send `112` to the requested vertex. -/
theorem hemiWord_maps_all :
    ∀ x : Fin 275, x ∉ nbrs 274 → x ≠ 274 →
      (Word.eval (hemiWord x)) (112 : Fin 275) = x := by
  decide

set_option maxRecDepth 400000 in
theorem tailWordList_length : tailWordList.length = 2 := by
  decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 400000 in
/-- The tail words fix the five base points. -/
theorem tailWordList_fixes_base :
    ∀ w ∈ tailWordList,
      (Word.eval w) (274 : Fin 275) = 274 ∧
      (Word.eval w) (0 : Fin 275) = 0 ∧
      (Word.eval w) ({b30} : Fin 275) = {b30} ∧
      (Word.eval w) ({b54} : Fin 275) = {b54} ∧
      (Word.eval w) ({b9} : Fin 275) = {b9} := by
  decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 400000 in
/-- The evaluations of the two tail words are distinct. -/
theorem tailWordList_evals_nodup :
    (tailWordList.map Word.eval).Nodup := by
  decide

end StabilizerChain
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "StabilizerChain.lean").write_text(text)


def gen_edge_parity(tau, t_lift, ranges, edge_counts, tau_counts,
                    t_counts, s_tau, s_t):
    """Data and counting shards for the edge-parity certificate."""
    a2 = (s_tau - s_t) // 2
    b4 = s_t // 4

    def table_perm(nm, p, doc):
        q = pinv_t(p)
        fwd = wrap_chain([str(x) for x in p], ",", "  [", "   ", tail="]")
        inv = wrap_chain([str(x) for x in q], ",", "  [", "   ", tail="]")
        return f"""
set_option maxHeartbeats 6400000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- Value table of `{nm}`. -/
def {nm}Fwd : List (Fin 275) :=
{fwd}

set_option maxHeartbeats 6400000 in
-- Large generated data literal; elaboration only, no proof content.
set_option maxRecDepth 400000 in
/-- Inverse value table of `{nm}`. -/
def {nm}Inv : List (Fin 275) :=
{inv}

set_option maxHeartbeats 6400000 in
-- The 275-point bijectivity certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
private theorem {nm}_leftInv :
    ∀ x : Fin 275, ({nm}Inv.getD ({nm}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- The 275-point bijectivity certificate is intentionally checked by
-- computation.
set_option maxRecDepth 400000 in
private theorem {nm}_rightInv :
    ∀ x : Fin 275, ({nm}Fwd.getD ({nm}Inv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- {doc} -/
def {nm} : Perm275 :=
  ⟨fun x => {nm}Fwd.getD x.1 0, fun x => {nm}Inv.getD x.1 0,
    {nm}_leftInv, {nm}_rightInv⟩
"""

    table_perm_defs = (
        table_perm("outerComp0", tau,
                   "The first outer completion (order 4, in"
                   " `McL:2 \\\\ McL`).")
        + table_perm("outerComp1", pinv_t(tau),
                     "The second outer completion (`= outerComp0⁻¹`).")
        + table_perm("tailPerm1", t_lift,
                     "The inner final-stabilizer involution"
                     " (`= outerComp0 ^ 2`)."))
    # data module with the two outer permutations
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.Certificates.Graph

/-!
# Edge-parity certificate data

The base-fixing outer completions of the McLaughlin graph.  They are
EVEN on the 275 vertices, so the vertex sign cannot separate `McL:2`
from `McL`; the separation happens on the 15400 edges, where
`outerComp0` induces an odd permutation ({a2} two-cycles and {b4}
four-cycles).  `outerComp0` has order 4 with square `tailComp1` (the
inner final-stabilizer element), and `outerComp1 = outerComp0⁻¹`.
-/

namespace Sporadic
namespace McLCertificates
namespace EdgeParity

open Graph

set_option Elab.async false

{table_perm_defs}

set_option maxRecDepth 400000 in
theorem outerComp0_sq : outerComp0 * outerComp0 = tailPerm1 := by
  apply Equiv.ext
  decide

set_option maxRecDepth 400000 in
theorem tailPerm1_sq : tailPerm1 * tailPerm1 = 1 := by
  apply Equiv.ext
  decide

set_option maxRecDepth 400000 in
theorem outerComp1_eq_inv : outerComp1 = outerComp0⁻¹ := by
  apply Equiv.ext
  decide

/-- An edge datum: an ordered pair `(u, v)` with `u < v` adjacent. -/
def IsEdge (e : Fin 275 × Fin 275) : Prop :=
  e.1.val < e.2.val ∧ e.2 ∈ nbrs e.1

instance (e : Fin 275 × Fin 275) : Decidable (IsEdge e) := by
  unfold IsEdge
  infer_instance

/-- The (unordered) edge is fixed by `π`. -/
def EdgeFixed (π : Perm275) (e : Fin 275 × Fin 275) : Prop :=
  (π e.1 = e.1 ∧ π e.2 = e.2) ∨ (π e.1 = e.2 ∧ π e.2 = e.1)

instance (π : Perm275) (e : Fin 275 × Fin 275) :
    Decidable (EdgeFixed π e) := by
  unfold EdgeFixed
  infer_instance

/-- Edges from `u` to a larger neighbour, as counted in row `u`.
Row iteration keeps the kernel away from the `Fin 275 × Fin 275`
product space, whose 75625-pair traversal exceeds the memory budget. -/
def rowEdge (u : Fin 275) : Nat :=
  ((nbrsRow u).filter (fun v => u.val < v.val)).length

/-- The number of `π`-moved edges based at `u`, from row `u`. -/
def rowMoved (π : Perm275) (u : Fin 275) : Nat :=
  ((nbrsRow u).filter (fun v =>
    u.val < v.val ∧ ¬ EdgeFixed π (u, v))).length

/-- The number of edges with first coordinate in `[lo, hi)`. -/
def edgeCount (lo hi : Nat) : Nat :=
  ((List.finRange 275).map (fun u =>
    if lo ≤ u.val ∧ u.val < hi then rowEdge u else 0)).sum

/-- The number of `π`-moved edges with first coordinate in `[lo, hi)`. -/
def movedCount (π : Perm275) (lo hi : Nat) : Nat :=
  ((List.finRange 275).map (fun u =>
    if lo ≤ u.val ∧ u.val < hi then rowMoved π u else 0)).sum

end EdgeParity
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "EdgeParityData.lean").write_text(text)

    # counting shards: one count kind per module
    previous = "FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeParityData"
    shard_dir = MCLDIR / "Certificates" / "EdgeShards"
    kinds = [
        ("edgeCount", "edgeCount {lo} {hi} = {cnt}",
         [(0, NV)], [15400]),
        ("movedOuter", "movedCount outerComp0 {lo} {hi} = {cnt}",
         ranges, tau_counts),
        ("movedTail", "movedCount tailPerm1 {lo} {hi} = {cnt}",
         ranges, t_counts),
    ]
    total_shards = sum(len(r) for (_, _, r, _) in kinds)
    expected = {f"Shard{si:02d}.lean" for si in range(total_shards)}
    for old in shard_dir.glob("Shard*.lean"):
        if old.name not in expected:
            old.unlink()
    si = 0
    for kname, stmt, kranges, counts in kinds:
        for ri, (lo, hi) in enumerate(kranges):
            tag = f"{lo:03d}_{hi:03d}"
            module = ("FiniteSimpleGroups.Sporadic.McL.Certificates."
                      f"EdgeShards.Shard{si:02d}")
            body = stmt.format(lo=lo, hi=hi, cnt=counts[ri])
            text = f"""{HEADER}import {previous}

/-!
# Edge-count kernel-check shard {si + 1}/{total_shards}

One `{kname}` count over edges with first coordinate in
`[{lo}, {hi})`.
-/

namespace Sporadic
namespace McLCertificates
namespace EdgeParity
namespace Shards

set_option Elab.async false

set_option maxHeartbeats 102400000 in
-- Generated finite reduction; a single count per module keeps the
-- kernel within the per-process budget.
set_option maxRecDepth 1000000 in
theorem {kname}_{tag} : {body} := by
  decide +kernel

end Shards
end EdgeParity
end McLCertificates
end Sporadic
"""
            (shard_dir / f"Shard{si:02d}.lean").write_text(text)
            previous = module
            si += 1

    # assembly
    last = previous
    sum_edge = " + ".join(str(c) for c in edge_counts)
    sum_tau = " + ".join(str(c) for c in tau_counts)
    sum_t = " + ".join(str(c) for c in t_counts)
    edge_args = "\n".join(
        f"    Shards.edgeCount_{lo:03d}_{hi:03d}" for lo, hi in ranges)
    tau_args = "\n".join(
        f"    Shards.movedOuter_{lo:03d}_{hi:03d}" for lo, hi in ranges)
    t_args = "\n".join(
        f"    Shards.movedTail_{lo:03d}_{hi:03d}" for lo, hi in ranges)
    bounds = [lo for (lo, hi) in ranges] + [NV]
    step_lemmas = []
    for stem, counts, total in (("edgeCount", edge_counts, 15400),
                                ):
        pass
    text = f"""{HEADER}import {last}

/-!
# Edge-count assembly

The per-range counts are summed inside Lean: the range splits are
proved from the filter partition of the first coordinate.
-/

namespace Sporadic
namespace McLCertificates
namespace EdgeParity

/-- Splitting a ranged row-sum at a middle bound. -/
private theorem sum_ite_split (f : Fin 275 → Nat) (lo mid hi : Nat)
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    ∀ l : List (Fin 275),
      (l.map (fun u => if lo ≤ u.val ∧ u.val < hi then f u else 0)).sum =
        (l.map (fun u =>
          if lo ≤ u.val ∧ u.val < mid then f u else 0)).sum +
          (l.map (fun u =>
            if mid ≤ u.val ∧ u.val < hi then f u else 0)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : (if lo ≤ a.val ∧ a.val < hi then f a else 0) =
        (if lo ≤ a.val ∧ a.val < mid then f a else 0) +
          (if mid ≤ a.val ∧ a.val < hi then f a else 0) := by
      split_ifs <;> omega
    omega

/-- Splitting `edgeCount` at a middle bound. -/
theorem edgeCount_split (lo mid hi : Nat) (hlm : lo ≤ mid)
    (hmh : mid ≤ hi) :
    edgeCount lo hi = edgeCount lo mid + edgeCount mid hi := by
  unfold edgeCount
  exact sum_ite_split rowEdge lo mid hi hlm hmh _

/-- Splitting `movedCount` at a middle bound. -/
theorem movedCount_split (π : Perm275) (lo mid hi : Nat) (hlm : lo ≤ mid)
    (hmh : mid ≤ hi) :
    movedCount π lo hi =
      movedCount π lo mid + movedCount π mid hi := by
  unfold movedCount
  exact sum_ite_split (rowMoved π) lo mid hi hlm hmh _
"""

    def sum_proof(kind, thm_prefix, total, target_expr):
        haves = "\n".join(
            f"  have h{i} := Shards.{thm_prefix}_{lo:03d}_{hi:03d}"
            for i, (lo, hi) in enumerate(ranges))
        splits = []
        for i, (lo, hi) in enumerate(ranges[:-1]):
            if kind == "edge":
                splits.append(
                    f"  have s{i} : edgeCount {lo} 275 =\n"
                    f"      edgeCount {lo} {hi} + edgeCount {hi} 275 :=\n"
                    f"    edgeCount_split {lo} {hi} 275 (by norm_num) "
                    f"(by norm_num)")
            else:
                splits.append(
                    f"  have s{i} : movedCount {target_expr} {lo} 275 =\n"
                    f"      movedCount {target_expr} {lo} {hi} +\n"
                    f"        movedCount {target_expr} {hi} 275 :=\n"
                    f"    movedCount_split {target_expr} {lo} {hi} 275 "
                    f"(by norm_num) (by norm_num)")
        return haves + "\n" + "\n".join(splits) + "\n  omega"

    text += f"""
theorem edgeCount_total : edgeCount 0 275 = 15400 :=
  Shards.edgeCount_000_275

theorem movedOuter_total : movedCount outerComp0 0 275 = {s_tau} := by
{sum_proof("moved", "movedOuter", s_tau, "outerComp0")}

theorem movedTail_total : movedCount tailPerm1 0 275 = {s_t} := by
{sum_proof("moved", "movedTail", s_t, "tailPerm1")}

end EdgeParity
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "EdgeCounts.lean").write_text(text)


def gen_final_stabilizer(tree, ident, t_lift, tau, nbrs, base):
    lemmas, proof0, leaves = tree
    base_hyps = " ".join(f"(h{v} : π {v} = {v})" for v in base)

    def leaf_ending(perm, hname, indent):
        lines = []
        if perm == ident:
            target = "tailComp0"
            wrap = "Or.inl heq"
        elif perm == t_lift:
            target = "tailComp1"
            wrap = "Or.inr heq"
        elif perm == tau:
            target = None
            outer = "outerComp0"
        else:
            target = None
            outer = "outerComp1"
        if target is not None:
            lines.append(f"{indent}have heq : π = {target} := by")
            lines.append(f"{indent}  apply Equiv.ext")
            lines.append(f"{indent}  intro x")
            lines.append(f"{indent}  fin_cases x")
            for x in range(NV):
                lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
            lines.append(f"{indent}exact {wrap}")
        else:
            killname = "hkill" if outer == "outerComp0" else "hkill'"
            lines.append(f"{indent}exfalso")
            lines.append(f"{indent}have houter : π = EdgeParity.{outer} := by")
            lines.append(f"{indent}  apply Equiv.ext")
            lines.append(f"{indent}  intro x")
            lines.append(f"{indent}  fin_cases x")
            for x in range(NV):
                lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
            lines.append(f"{indent}exact {killname} houter")
        return lines

    for (perm, proof, indent, hname) in leaves:
        proof.extend(leaf_ending(perm, hname, indent))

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
                    out.extend(sub)

    body_lines = []
    render(proof0, body_lines)
    body = "\n".join(body_lines)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeCounts

/-!
# The final stabilizer certificate

A degree-275 permutation preserving the McLaughlin neighbour map and
fixing the base pointwise is one of four completions: the two listed
group elements (`tailComp0 = 1` and the involution `tailComp1`), or the
two outer elements of `McL:2 \\\\ McL`, which the caller excludes with
the edge-parity certificate (hypotheses `hkill`, `hkill'`).

All propagation steps are Lean-checked `decide` certificates generated
by `scripts/build_mcl.py`.
-/

namespace Sporadic
namespace McLCertificates
namespace FinalStabilizer

open Graph

-- The propagation step certificates unfold the 275-entry table.
set_option maxRecDepth 200000
set_option Elab.async false

/-- Final-stabilizer element 0 (the identity). -/
def tailComp0 : Perm275 :=
  1

/-- Final-stabilizer element 1 (the inner involution). -/
def tailComp1 : Perm275 :=
  EdgeParity.tailPerm1

{chr(10).join(lemmas)}
set_option maxHeartbeats 409600000 in
-- The four-leaf forced propagation is elaboration-heavy.
/--
Any degree-275 permutation that preserves the neighbour map, fixes the
base pointwise, and is not one of the two outer completions (hypotheses
discharged by the edge-parity certificate) is one of the two listed
final-stabilizer elements.
-/
theorem fixed_base_cases (π : Perm275)
    (hpres : PreservesNbrs π)
    (hkill : π ≠ EdgeParity.outerComp0)
    (hkill' : π ≠ EdgeParity.outerComp1)
    {base_hyps} :
    π = tailComp0 ∨ π = tailComp1 := by
{body}

end FinalStabilizer
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "FinalStabilizer.lean").write_text(text)


def gen_familyhom(letters8, hemis, hidx):
    # index tables for the eight letters on the hemisystems
    tabs = []
    for lname in ("e1", "e1Inv", "e2", "e2Inv", "e3", "e3Inv", "e4",
                  "e4Inv"):
        g = letters8[lname]
        tab = [hidx[frozenset(g[x] for x in h)] for h in hemis]
        tabs.append((lname, tab))

    letter_perm = {"e1": "u43e1", "e1Inv": "u43e1⁻¹", "e2": "u43e2",
                   "e2Inv": "u43e2⁻¹", "e3": "u43e3", "e3Inv": "u43e3⁻¹",
                   "e4": "u43e4", "e4Inv": "u43e4⁻¹"}

    shard_dir = MCLDIR / "Certificates" / "FamilyIdxShards"
    shard_dir.mkdir(parents=True, exist_ok=True)
    previous = "FiniteSimpleGroups.Sporadic.McL.Certificates.Families"

    # two idxOf shard modules
    idx_ranges = [(lo, min(lo + 18, 162)) for lo in range(0, 162, 18)]
    halves = [idx_ranges[:5], idx_ranges[5:]]
    for si, half in enumerate(halves):
        thms = "\n".join(
            f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a narrow index range.
set_option maxRecDepth 400000 in
theorem hemi_idxOf_{lo:03d}_{hi:03d} :
    ∀ i : Fin 162, {lo} ≤ i.val → i.val < {hi} →
      hemiList.idxOf (hemiAt i) = i.1 := by
  decide +kernel
""" for (lo, hi) in half)
        module = ("FiniteSimpleGroups.Sporadic.McL.Certificates."
                  f"FamilyIdxShards.Shard{si:02d}")
        text = f"""{HEADER}import {previous}

/-!
# Hemisystem index-position certificates ({si + 1}/2)

Kernel checks that the `i`-th hemisystem sits at list position `i`
(replacing a distinctness certificate for the 56-element sets).
-/

namespace Sporadic
namespace McLCertificates
namespace Families

set_option Elab.async false

{thms}
end Families
end McLCertificates
end Sporadic
"""
        (shard_dir / f"Shard{si:02d}.lean").write_text(text)
        previous = module

    # one module per letter with its four hemiMap ranges and assembly
    hranges = [(lo, min(lo + 5, 162)) for lo in range(0, 162, 5)]
    for li, (lname, tab) in enumerate(tabs):
        nm = lname[0].upper() + lname[1:]
        toks = [str(x) for x in tab]
        lit = wrap_chain(toks, ",", "  [", "   ", tail="]")
        hshards = "\n".join(
            f"""set_option maxHeartbeats 25600000 in
-- Generated finite reduction over a 41-row hemisystem range.
set_option maxRecDepth 400000 in
private theorem hemiMap_{lname}_{lo:03d}_{hi:03d} :
    ∀ i : Fin 162, {lo} ≤ i.val → i.val < {hi} →
      hemiMap ({letter_perm[lname]}) (hemiAt i) =
        hemiAt (hemiIdx{nm}.getD i.1 0) := by
  decide +kernel
""" for (lo, hi) in hranges)
        hcases = "\n".join(
            f"  · exact hemiMap_{lname}_{lo:03d}_{hi:03d} i hlo hhi"
            for (lo, hi) in hranges)
        disj = "\n".join(
            ("      " + ("∨ " if lo > 0 else "") +
             f"({lo} ≤ i.val ∧ i.val < {hi})")
            for (lo, hi) in hranges)
        pats = " | ".join("⟨hlo, hhi⟩" for _ in hranges)
        module = ("FiniteSimpleGroups.Sporadic.McL.Certificates."
                  f"FamilyIdxShards.Shard{li + 2:02d}")
        text = f"""{HEADER}import {previous}

/-!
# Hemisystem image certificates for `{letter_perm[lname]}`
-/

namespace Sporadic
namespace McLCertificates
namespace Families

open U43

set_option Elab.async false

set_option maxRecDepth 400000 in
-- Large generated data literal; elaboration only, no proof content.
/-- Hemisystem-index certificate for `{letter_perm[lname]}`. -/
def hemiIdx{nm} : List (Fin 162) :=
{lit}

{hshards}
theorem hemiMap_{lname} :
    ∀ i : Fin 162, hemiMap ({letter_perm[lname]}) (hemiAt i) =
      hemiAt (hemiIdx{nm}.getD i.1 0) := by
  intro i
  have hlt := i.isLt
  rcases (by omega :
{disj}) with
    {pats}
{hcases}

end Families
end McLCertificates
end Sporadic
"""
        (shard_dir / f"Shard{li + 2:02d}.lean").write_text(text)
        previous = module

    # the FamilyIdx assembly module
    idx_disj = "\n".join(
        ("      " + ("∨ " if lo > 0 else "") +
         f"({lo} ≤ i.val ∧ i.val < {hi})")
        for (lo, hi) in idx_ranges)
    idx_pats = " | ".join("⟨hlo, hhi⟩" for _ in idx_ranges)
    idx_cases = "\n".join(
        f"  · exact hemi_idxOf_{lo:03d}_{hi:03d} i hlo hhi"
        for (lo, hi) in idx_ranges)
    text = f"""{HEADER}import {previous}

/-!
# Hemisystem certificate assembly

The list-position certificate `hemi_idxOf_all` and the closure of the
hemisystem family under the eight letters.
-/

namespace Sporadic
namespace McLCertificates
namespace Families

open U43

/-- The list position of the `i`-th hemisystem is `i`. -/
theorem hemi_idxOf_all :
    ∀ i : Fin 162, hemiList.idxOf (hemiAt i) = i.1 := by
  intro i
  have hlt := i.isLt
  rcases (by omega :
{idx_disj}) with
    {idx_pats}
{idx_cases}

theorem forall_hemi_of_at (g : Perm112) (idx : List (Fin 162))
    (h : ∀ i : Fin 162, hemiMap g (hemiAt i) = hemiAt (idx.getD i.1 0)) :
    ∀ H ∈ hemiList, hemiMap g H ∈ hemis := by
  intro H hH
  obtain ⟨i, rfl⟩ := mem_hemiList_exists_at hH
  rw [h i]
  exact hemiAt_mem _

/-- Every element of `U43Subgroup` preserves the hemisystem family. -/
theorem U43_preserves_hemis {{g : Perm112}} (hg : g ∈ U43Subgroup) :
    PreservesHemis g := by
  refine Subgroup.closure_induction
    (p := fun x _ => PreservesHemis x) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨forall_hemi_of_at _ _ hemiMap_e1,
        forall_hemi_of_at _ _ hemiMap_e1Inv⟩
    · exact ⟨forall_hemi_of_at _ _ hemiMap_e2,
        forall_hemi_of_at _ _ hemiMap_e2Inv⟩
    · exact ⟨forall_hemi_of_at _ _ hemiMap_e3,
        forall_hemi_of_at _ _ hemiMap_e3Inv⟩
    · exact ⟨forall_hemi_of_at _ _ hemiMap_e4,
        forall_hemi_of_at _ _ hemiMap_e4Inv⟩
  · exact preservesHemis_one
  · intro x y _ _ hx hy
    exact preservesHemis_mul hx hy
  · intro x _ hx
    exact preservesHemis_inv hx

end Families
end McLCertificates
end Sporadic
"""
    (MCLDIR / "Certificates" / "FamilyIdx.lean").write_text(text)

    # the FamilyHom module itself
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.Certificates.FamilyIdx
import FiniteSimpleGroups.Sporadic.McL.U43.Simplicity
import FiniteSimpleGroups.Sporadic.McL.Certificates.Graph
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The 275-vertex representation of U4(3)

The point stabilizer of `McL` at `*` acts on the 274 other vertices as
`U43` acts on its 112 lines together with the 162 hemisystems.  This
file constructs that degree-275 representation as an injective
homomorphism `χ : U43 →* Perm275`: the natural action on `Fin 112`
plus the index-certificate action on the hemisystem subtype, summed
and extended to `Fin 275` (fixing `*`).

Injectivity is free from the simplicity of `U43`: the kernel is a
normal subgroup, and `χ` sends the first generator to `mcla ≠ 1`.
-/

namespace Sporadic
namespace McLFamilyHom

open U43 McLCertificates McLCertificates.Families

/-- The subtype of hemisystems. -/
abbrev Hemi : Type :=
  {{H : Finset (Fin 112) // H ∈ hemis}}

/-- `U43` acts on the hemisystems by `hemiMap`. -/
instance instMulActionHemi : MulAction U43Subgroup Hemi where
  smul g H :=
    ⟨hemiMap g.1 H.1,
      (Families.U43_preserves_hemis g.2).1 H.1
        (mem_hemiList_of_mem H.2)⟩
  one_smul H := by
    apply Subtype.ext
    change hemiMap ((1 : U43Subgroup) : Perm112) H.1 = H.1
    rw [OneMemClass.coe_one, hemiMap_one]
  mul_smul g h H := by
    apply Subtype.ext
    change hemiMap ((g * h : U43Subgroup) : Perm112) H.1
      = hemiMap g.1 (hemiMap h.1 H.1)
    rw [MulMemClass.coe_mul, hemiMap_mul]

/-- The hemisystems are identified with `Fin 162` by the list; the
inverse direction is the kernel-checked `hemi_idxOf_all` certificate,
so no distinctness certificate for the full 56-element sets is
needed. -/
def hemiEquiv : Hemi ≃ Fin 162 where
  toFun H :=
    ⟨hemiList.idxOf H.1, by
      have hmem : H.1 ∈ hemiList := mem_hemiList_of_mem H.2
      have h : hemiList.idxOf H.1 < hemiList.length :=
        List.idxOf_lt_length_of_mem hmem
      rwa [hemiList_length] at h⟩
  invFun i := ⟨hemiAt i, hemiAt_mem i⟩
  left_inv H := by
    apply Subtype.ext
    obtain ⟨i, hi⟩ := mem_hemiList_exists_at (mem_hemiList_of_mem H.2)
    change hemiAt _ = H.1
    rw [hi]
    congr 1
    apply Fin.ext
    simp only [hi, hemi_idxOf_all i]
  right_inv i := by
    apply Fin.ext
    change hemiList.idxOf (hemiAt i) = i.1
    exact hemi_idxOf_all i

/-- The hemisystem-permutation homomorphism into `Perm (Fin 162)`. -/
def hemiPermHom : U43Subgroup →* Equiv.Perm (Fin 162) where
  toFun g := hemiEquiv.permCongr (MulAction.toPermHom U43Subgroup Hemi g)
  map_one' := by
    apply Equiv.ext
    intro i
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro i
    simp [Equiv.permCongr_apply, mul_smul]

/-- The natural degree-112 homomorphism (the subgroup inclusion). -/
def linePermHom : U43Subgroup →* Perm112 :=
  U43Subgroup.subtype

/-- `Fin 274` as the subtype of vertices of `Fin 275` below `274`. -/
def finTwoSeventyFourEquiv : Fin 274 ≃ {{x : Fin 275 // x.val < 274}} where
  toFun i := ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, i.isLt⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The non-`*` vertices: line-vertices first, then hemisystems. -/
def vertexEquiv : Fin 112 ⊕ Fin 162 ≃ {{x : Fin 275 // x.val < 274}} :=
  finSumFinEquiv.trans finTwoSeventyFourEquiv

/-- The degree-275 representation of `U43`. -/
def chi : U43Subgroup →* Perm275 :=
  (Equiv.Perm.extendDomainHom vertexEquiv).comp
    ((Equiv.Perm.sumCongrHom (Fin 112) (Fin 162)).comp
      (linePermHom.prod hemiPermHom))


/-- `P` holds on the half-open value range `[lo, hi)` in `Fin 275`. -/
def HoldsOnV (lo hi : Nat) (P : Fin 275 → Prop) : Prop :=
  ∀ x : Fin 275, lo ≤ x.val → x.val < hi → P x

theorem holdsOnV_union {{lo mid hi : Nat}} {{P : Fin 275 → Prop}}
    (h₁ : HoldsOnV lo mid P) (h₂ : HoldsOnV mid hi P) :
    HoldsOnV lo hi P := by
  intro v hlo hhi
  by_cases hmid : v.val < mid
  · exact h₁ v hlo hmid
  · exact h₂ v (Nat.le_of_not_gt hmid) hhi

theorem holdsOnV_blocks {{P : Fin 275 → Prop}}
    (h0 : HoldsOnV 0 25 P)\n    (h1 : HoldsOnV 25 50 P)\n    (h2 : HoldsOnV 50 75 P)\n    (h3 : HoldsOnV 75 100 P)\n    (h4 : HoldsOnV 100 125 P)\n    (h5 : HoldsOnV 125 150 P)\n    (h6 : HoldsOnV 150 175 P)\n    (h7 : HoldsOnV 175 200 P)\n    (h8 : HoldsOnV 200 225 P)\n    (h9 : HoldsOnV 225 250 P)\n    (h10 : HoldsOnV 250 275 P) :
    ∀ x : Fin 275, P x := by
  have h0_1 : HoldsOnV 0 50 P := holdsOnV_union h0 h1\n  have h0_2 : HoldsOnV 0 75 P := holdsOnV_union h0_1 h2\n  have h0_3 : HoldsOnV 0 100 P := holdsOnV_union h0_2 h3\n  have h0_4 : HoldsOnV 0 125 P := holdsOnV_union h0_3 h4\n  have h0_5 : HoldsOnV 0 150 P := holdsOnV_union h0_4 h5\n  have h0_6 : HoldsOnV 0 175 P := holdsOnV_union h0_5 h6\n  have h0_7 : HoldsOnV 0 200 P := holdsOnV_union h0_6 h7\n  have h0_8 : HoldsOnV 0 225 P := holdsOnV_union h0_7 h8\n  have h0_9 : HoldsOnV 0 250 P := holdsOnV_union h0_8 h9\n  have h0_10 : HoldsOnV 0 275 P := holdsOnV_union h0_9 h10
  intro x
  exact h0_10 x (Nat.zero_le _) x.isLt

end McLFamilyHom
end Sporadic
"""
    (MCLDIR / "FamilyHomDefs.lean").write_text(text)

    # per-generator certificate shard modules
    previous = "FiniteSimpleGroups.Sporadic.McL.FamilyHomDefs"
    for gi, (uname, mname) in enumerate(
            [("u43e1", "mcla"), ("u43e2", "mclb"), ("u43e3", "mclc"),
             ("u43e4", "mcld")]):
        text = f"""{HEADER}import {previous}

/-!
# Representation certificate shard {gi + 1}/4

Kernel checks, over eleven point ranges, that the degree-275
representation sends `{uname}` to `{mname}`.
-/

namespace Sporadic
namespace McLFamilyHom

open U43

set_option Elab.async false
"""
        for lo in range(0, 275, 25):
            hi = min(lo + 25, 275)
            text += f"""
set_option maxHeartbeats 51200000 in
-- Generated finite reduction over a 25-vertex range.
set_option maxRecDepth 1000000 in
private theorem chi_{uname}_{lo:03d}_{hi:03d} :
    HoldsOnV {lo} {hi} (fun x : Fin 275 =>
      chi ⟨{uname}, {uname}_mem⟩ x = {mname} x) := by
  unfold HoldsOnV
  decide +kernel
"""
        args = "\n".join(
            f"    chi_{uname}_{lo:03d}_{min(lo + 25, 275):03d}"
            for lo in range(0, 275, 25))
        text += f"""
/-- The representation sends `{uname}` to `{mname}`. -/
theorem chi_{uname} : chi ⟨{uname}, {uname}_mem⟩ = {mname} := by
  apply Equiv.ext
  exact holdsOnV_blocks
{args}

end McLFamilyHom
end Sporadic
"""
        (MCLDIR / "FamilyHomShards" / f"Shard{gi:02d}.lean").write_text(text)
        previous = ("FiniteSimpleGroups.Sporadic.McL.FamilyHomShards."
                    f"Shard{gi:02d}")

    # the assembly module keeps the downstream lemmas
    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.McL.FamilyHomShards.Shard03

/-!
# The 275-vertex representation of U4(3): assembly

Injectivity and range identification for `χ : U43 →* Perm275`, built on
the sharded representation certificates.
-/

namespace Sporadic
namespace McLFamilyHom

open U43 McLCertificates McLCertificates.Families

set_option maxRecDepth 400000 in
theorem mcla_ne_one : mcla ≠ 1 := by
  intro h
  have h0 : mcla (1 : Fin 275) = 1 := by
    rw [h]
    rfl
  exact absurd h0 (by decide)

/-- Injectivity of the representation, from the simplicity of `U43`. -/
theorem chi_injective : Function.Injective chi := by
  rw [← MonoidHom.ker_eq_bot_iff]
  haveI : IsSimpleGroup U43Subgroup := simple_U43
  rcases Subgroup.Normal.eq_bot_or_eq_top (MonoidHom.normal_ker chi) with h | h
  · exact h
  · exfalso
    have hmem : (⟨u43e1, u43e1_mem⟩ : U43Subgroup) ∈ chi.ker := by
      rw [h]
      exact Subgroup.mem_top _
    rw [MonoidHom.mem_ker, chi_u43e1] at hmem
    exact mcla_ne_one hmem

open Classical in
/-- `chi` extended by a junk value to all of `Perm112`. -/
noncomputable def chiExt (x : Perm112) : Perm275 :=
  if hx : x ∈ U43Subgroup then chi ⟨x, hx⟩ else 1

theorem chiExt_eq (x : Perm112) (hx : x ∈ U43Subgroup) :
    chiExt x = chi ⟨x, hx⟩ :=
  dif_pos hx

/-- Every value of the representation lies in the subgroup generated by
`mcla, mclb, mclc, mcld`. -/
theorem chi_mem_closure (g : U43Subgroup) :
    chi g ∈ Subgroup.closure ({{mcla, mclb, mclc, mcld}} : Set Perm275) := by
  have key : ∀ x, x ∈ U43Subgroup →
      chiExt x ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275) := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun y _ => chiExt y ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rw [chiExt_eq u43e1 u43e1_mem, chi_u43e1]
        exact Subgroup.subset_closure (Set.mem_insert _ _)
      · rw [chiExt_eq u43e2 u43e2_mem, chi_u43e2]
        exact Subgroup.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [chiExt_eq u43e3 u43e3_mem, chi_u43e3]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [chiExt_eq u43e4 u43e4_mem, chi_u43e4]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    · show chiExt 1 ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275)
      have h1 : chiExt 1 = chi 1 := chiExt_eq 1 (Subgroup.one_mem _)
      rw [h1, map_one]
      exact Subgroup.one_mem _
    · intro a b ha hb hpa hpb
      show chiExt (a * b) ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275)
      have hpa' : chiExt a ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275) := hpa
      have hpb' : chiExt b ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275) := hpb
      have hab : chiExt (a * b) = chi (⟨a, ha⟩ * ⟨b, hb⟩ : U43Subgroup) :=
        chiExt_eq (a * b) (Subgroup.mul_mem _ ha hb)
      rw [hab, map_mul]
      rw [chiExt_eq a ha] at hpa'
      rw [chiExt_eq b hb] at hpb'
      exact Subgroup.mul_mem _ hpa' hpb'
    · intro a ha hpa
      show chiExt a⁻¹ ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275)
      have hpa' : chiExt a ∈ Subgroup.closure
        ({{mcla, mclb, mclc, mcld}} : Set Perm275) := hpa
      have hai : chiExt a⁻¹ = chi ((⟨a, ha⟩ : U43Subgroup)⁻¹) :=
        chiExt_eq a⁻¹ (Subgroup.inv_mem _ ha)
      rw [hai, map_inv]
      rw [chiExt_eq a ha] at hpa'
      exact Subgroup.inv_mem _ hpa'
  have hg : chi g = chiExt g.1 := (chiExt_eq g.1 g.2).symm
  rw [hg]
  exact key g.1 g.2

/-- The embedded degree-275 copy of `U43`. -/
def EmbeddedU43 : Subgroup Perm275 :=
  chi.range

/-- The embedded copy is generated by the four lifted generators. -/
theorem embeddedU43_eq_closure :
    EmbeddedU43 = Subgroup.closure
      ({{mcla, mclb, mclc, mcld}} : Set Perm275) := by
  apply le_antisymm
  · rintro g hg
    obtain ⟨p, rfl⟩ := hg
    exact chi_mem_closure p
  · rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨⟨u43e1, u43e1_mem⟩, chi_u43e1⟩
    · exact ⟨⟨u43e2, u43e2_mem⟩, chi_u43e2⟩
    · exact ⟨⟨u43e3, u43e3_mem⟩, chi_u43e3⟩
    · exact ⟨⟨u43e4, u43e4_mem⟩, chi_u43e4⟩

/-- The embedded copy is isomorphic to `U43`. -/
noncomputable def embeddedU43Equiv : U43Subgroup ≃* EmbeddedU43 :=
  MonoidHom.ofInjective chi_injective

theorem card_embeddedU43 :
    Nat.card EmbeddedU43 = Nat.card U43Subgroup := by
  rw [← Nat.card_congr embeddedU43Equiv.toEquiv]

theorem embeddedU43_le_McLSubgroup : EmbeddedU43 ≤ McLSubgroup := by
  rw [embeddedU43_eq_closure, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact mcla_mem
  · exact mclb_mem
  · exact mclc_mem
  · exact mcld_mem

/-- Every element of the embedded copy fixes the vertex `*`. -/
theorem fixes_star_of_mem_embeddedU43 {{g : Perm275}}
    (hg : g ∈ EmbeddedU43) : g 274 = 274 := by
  obtain ⟨p, rfl⟩ := hg
  exact Equiv.Perm.extendDomain_apply_not_subtype _ vertexEquiv (by decide)

end McLFamilyHom
end Sporadic
"""
    (MCLDIR / "FamilyHom.lean").write_text(text)


if __name__ == "__main__":
    main()

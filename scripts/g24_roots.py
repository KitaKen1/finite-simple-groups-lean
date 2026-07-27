#!/usr/bin/env python3
"""The 4095-class of G2(4): partition into 1365 long-root triples,
their fixed-set shadows on 416 points, and the outer-fusion test."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from explore_co3 import pmul, pinv, porder, bsgs_order
from explore_g24 import construct

def construct_family():
    """Deterministic family data for the G2(4) upper-bound machinery.

    Returns (named, gadj, cls, fixsets, triples_idx, act_tables, ghat,
    ghat3, tri_tables) where act_tables[nm] is the 4095-index action of
    each generator, tri_tables the corresponding 1365-actions, and
    ghat3 = ghat^3 with its actions included under key "ghat3".
    """
    import random
    random.seed(20260727)
    named, gadj, cls2a, base, j2gens = construct()
    gens = list(named.values())
    ident = tuple(range(416))

    # find a representative of the size-4095 involution class
    def cclass(x, cap=10000):
        orb = {x}; q = [x]
        for z in q:
            if len(orb) > cap:
                return None
            for g in gens:
                y = pmul(pmul(pinv(g), z), g)
                if y not in orb:
                    orb.add(y); q.append(y)
        return orb

    rep = None
    for _ in range(600):
        w = ident
        for _ in range(random.randint(2, 12)):
            w = pmul(w, random.choice(gens))
        o = porder(w)
        if o % 2 == 0:
            k = o // 2
            r = ident; b = w
            while k:
                if k & 1: r = pmul(r, b)
                b = pmul(b, b); k >>= 1
            cl = cclass(r)
            if cl is not None and len(cl) == 4095:
                rep = r; cls = sorted(cl)
                break
    assert rep is not None
    print("4095-class found")

    clset = set(cls)
    def fixset(p):
        return frozenset(v for v in range(416) if p[v] == v)
    t0 = cls[0]
    print("fix-size of 2A rep:", len(fixset(t0)))
    partners = [t for t in cls if t != t0 and
                pmul(t0, t) == pmul(t, t0) and pmul(t0, t) in clset]
    print("partners of t0 in class:", len(partners))
    import collections
    prof = collections.Counter(
        len(fixset(t0) & fixset(t)) for t in partners)
    print("partner joint-fix profile:", dict(prof))

    # centralizer of t0 via conjugation-orbit Schreier generators
    conj_words = {t0: ident}
    q = [t0]
    for z in q:
        tz = conj_words[z]
        for g in gens:
            y = pmul(pmul(pinv(g), z), g)
            if y not in conj_words:
                conj_words[y] = pmul(tz, g)
                q.append(y)
    assert len(conj_words) == 4095
    cgens = []
    for z, tz in conj_words.items():
        for g in gens:
            y = pmul(pmul(pinv(g), z), g)
            s_ = pmul(pmul(tz, g), pinv(conj_words[y]))
            if s_ != ident and pmul(pmul(pinv(s_), t0), s_) == t0:
                cgens.append(s_)
    cgens = list(dict.fromkeys(cgens))[:50]
    print("centralizer Schreier gens:", len(cgens))
    # X = elements of the class commuting with ALL centralizer gens
    Xmates = [t for t in cls if t != t0 and
              all(pmul(t, c) == pmul(c, t) for c in cgens)]
    print("central mates of t0:", len(Xmates))
    X0 = frozenset([t0] + Xmates)
    # G-orbit of the subgroup-as-triple
    def conj_tri(tri, g):
        gi = pinv(g)
        return frozenset(pmul(pmul(gi, t), g) for t in tri)
    orb = {X0}
    q = [X0]
    for tri in q:
        for g in gens:
            t2 = conj_tri(tri, g)
            if t2 not in orb:
                orb.add(t2); q.append(t2)
    triples = orb
    print("root-subgroup orbit size:", len(triples))
    fams = set()
    sizes = set()
    for tri in triples:
        f = frozenset.intersection(*[fixset(t) for t in tri])
        sizes.add(len(f))
        fams.add(f)
    print("shadow sizes:", sizes, "distinct shadows:", len(fams))

    # outer lift (reuse pattern)
    glist = list(j2gens.values())
    adj100 = [set() for _ in range(100)]
    for u in range(100):
        for v in gadj[u]:
            if v < 100:
                adj100[u].add(v)
    def sift_member(perm, gl, n):
        o1, _, _ = bsgs_order(gl, n, base_hint=(0,), rounds=250)
        o2, _, _ = bsgs_order(gl + [perm], n, base_hint=(0,), rounds=250)
        return o1 == o2
    def find_outer():
        n = 100
        order_vs = [0]; seen = {0}; frontier = list(adj100[0])
        rest = [v for v in range(n) if v != 0]
        while rest:
            nxt = next((v for v in rest if v in frontier), rest[0])
            order_vs.append(nxt); rest.remove(nxt); seen.add(nxt)
            for w in adj100[nxt]:
                if w not in seen:
                    frontier.append(w)
        def cand(v, img, used):
            cs = [t for t in range(n) if t not in used and all(
                (u in adj100[v]) == (tu in adj100[t])
                for u, tu in img.items())]
            random.shuffle(cs); return cs
        def extend(i, img, used):
            if i == len(order_vs):
                return dict(img)
            v = order_vs[i]
            for t in cand(v, img, used):
                img[v] = t; used.add(t)
                r = extend(i+1, img, used)
                if r is not None:
                    return r
                del img[v]; used.discard(t)
            return None
        for _ in range(40):
            img = extend(0, {}, set())
            perm = tuple(img[v] for v in range(n))
            if not sift_member(perm, glist, n):
                return perm
        return None
    sigma = find_outer()
    tindex = {t: 100 + i for i, t in enumerate(cls2a)}
    def lift416(p):
        img = [0]*416
        img[415] = 415
        for u in range(100):
            img[u] = p[u]
        for t in cls2a:
            tc = pmul(pmul(pinv(p), t), p)
            img[tindex[t]] = tindex[tc]
        return tuple(img)
    ghat = lift416(sigma)

    # the 1365-action: index the triples; compute the sign of the
    # outer and of the generators on the family
    tri_list = sorted(triples, key=lambda tri: sorted(min(t) for t in tri))
    tri_idx = {tri: i for i, tri in enumerate(tri_list)}
    def action_perm(g):
        img = [0] * len(tri_list)
        for i, tri in enumerate(tri_list):
            img[i] = tri_idx[conj_tri(tri, g)]
        return tuple(img)
    def psign(p):
        n = len(p); seen = [False]*n; sg = 1
        for i in range(n):
            if not seen[i]:
                l, j = 0, i
                while not seen[j]:
                    seen[j] = True; j = p[j]; l += 1
                if l % 2 == 0:
                    sg = -sg
        return sg
    ghat_tri = action_perm(ghat)
    print("outer on 1365-family: sign", psign(ghat_tri),
          "moved", sum(1 for i in range(len(tri_list))
                       if ghat_tri[i] != i))
    for nm, g in named.items():
        pg = action_perm(g)
        print(nm, "family-action sign", psign(pg))
    # Lean-encoding checks on the 4095-involution family itself:
    fixsets = [fixset(t) for t in cls]
    print("fix-set sizes:", {len(f) for f in fixsets},
          "distinct fix-sets:", len(set(fixsets)), "of", len(cls))
    # action of everything on the 4095 (conjugation), via fix-transport
    idx_of = {f: i for i, f in enumerate(fixsets)}
    def action4095(g):
        img = [0]*len(cls)
        gi = pinv(g)
        for i, t in enumerate(cls):
            y = pmul(pmul(gi, t), g)
            img[i] = idx_of[fixset(y)]
        return tuple(img)
    def psign(p):
        n = len(p); seen=[False]*n; sg=1
        for i in range(n):
            if not seen[i]:
                l,j=0,i
                while not seen[j]:
                    seen[j]=True; j=p[j]; l+=1
                if l%2==0: sg=-sg
        return sg
    pg = action4095(ghat)
    print("outer on 4095: sign", psign(pg),
          "moved", sum(1 for i in range(len(cls)) if pg[i]!=i))
    for nm, g in named.items():
        print(nm, "4095-action sign", psign(action4095(g)))
    # data for the SignPow certificate of the outer on the triples
    def tri_action(g):
        img = [0]*len(tri_list)
        for i, tri in enumerate(tri_list):
            img[i] = tri_idx[conj_tri(tri, g)]
        return tuple(img)
    pg13 = tri_action(ghat)
    def support(p):
        return sum(1 for i in range(len(p)) if p[i] != i)
    o = porder(pg13)
    print("outer tri-action order:", o)
    def ppow(a, k):
        r = tuple(range(len(a))); b = a
        while k:
            if k & 1: r = pmul(r, b)
            b = pmul(b, b); k >>= 1
        return r
    for k in (1, 2, 3, 4, 6, 8):
        print(f"  s(pi^{k}) =", support(ppow(pg13, k)))
    p3 = ppow(pg13, 3)
    print("pi^3 order:", porder(p3), "sign:", psign(p3),
          "s:", support(p3), "s^2:", support(pmul(p3, p3)))

    def ppow416(a, k):
        r = tuple(range(416)); b = a
        while k:
            if k & 1: r = pmul(r, b)
            b = pmul(b, b); k >>= 1
        return r
    ghat3 = ppow416(ghat, 3)
    act_tables = {nm: action4095(g) for nm, g in named.items()}
    act_tables["ghat3"] = action4095(ghat3)
    tri_tables = {nm: tri_action(g) for nm, g in named.items()}
    tri_tables["ghat3"] = tri_action(ghat3)
    fix_lists = [sorted(f) for f in fixsets]
    triples_idx = []
    fix_to_i = {frozenset(f): i for i, f in enumerate(fix_lists)}
    for tri in tri_list:
        triples_idx.append(sorted(fix_to_i[fixset(t)] for t in tri))
    return (named, gadj, cls, fix_lists, triples_idx, act_tables,
            ghat, ghat3, tri_tables)


def main():
    construct_family()

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Part 6 of the G2(4) generator: the Hall-Janko descent.

Emits the induced 100-point graph (with a bridge certificate to the
416-graph), the pin certificates for the base `(99, 0, 38)`, the
8-branch forced completion tree (plus two dead branches), the lifted
outer's graph-preservation shards, and the omega restriction data.
Together these bound the full automorphism group of the Hall-Janko
graph by `100 * 36 * 42 * 8 = 1209600 = 2|J2|`, which drives the
Lagrange dichotomy for `|G2(4)|`.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import pinv  # noqa: E402
import build_mcl  # noqa: E402

NHJ = 100
NG = 416
BASE = [99, 0, 38]
BRANCH_PT = 1
GHAT_SHARD_W = 16

G24DIR = Path(__file__).resolve().parent.parent / \
    "FiniteSimpleGroups" / "Sporadic" / "G24"


def wrap_list(vals, first_indent="  [", indent="   "):
    lines, cur = [], first_indent
    for i, v in enumerate(vals):
        piece = str(v) + ("," if i < len(vals) - 1 else "")
        if len(cur) + len(piece) + 1 > 98:
            lines.append(cur)
            cur = indent
        cur += piece
    lines.append(cur + "]")
    return "\n".join(lines)


def propagate_branch(hj, c):
    """Forced propagation from base + pi(1) = c.

    Returns ("ok", steps, img) on completion or ("dead", steps,
    (v, mems, notmems, excl)) when some point's candidate set empties.
    """
    img = {99: 99, 0: 0, 38: 38, BRANCH_PT: c}
    steps = []
    while len(img) < NHJ:
        # dead point?
        for v in range(NHJ):
            if v in img:
                continue
            cands = set(range(NHJ)) - set(img.values())
            for u in img:
                if v in hj[u]:
                    cands &= hj[img[u]]
                else:
                    cands -= hj[img[u]] | {img[u]}
            if not cands:
                res = build_mcl.lean_pin(hj, v, img, list(img), set(), 6)
                assert res is not None, ("dead pin failed", c, v)
                mems, notmems, excl = res
                assert build_mcl.verify_cert(
                    hj, img, mems, notmems, excl, set()), ("bad dead", c, v)
                return "dead", steps, (v, mems, notmems, excl)
        made = False
        for v in range(NHJ):
            if v in img:
                continue
            cands = set(range(NHJ)) - set(img.values())
            for u in img:
                if v in hj[u]:
                    cands &= hj[img[u]]
                else:
                    cands -= hj[img[u]] | {img[u]}
            if len(cands) != 1:
                continue
            target = next(iter(cands))
            res = build_mcl.lean_pin(hj, v, img, list(img), {target}, 6)
            if res is None:
                continue
            mems, notmems, excl = res
            assert build_mcl.verify_cert(
                hj, img, mems, notmems, excl, {target}), ("bad step", c, v)
            steps.append((v, target, mems, notmems, excl))
            img[v] = target
            made = True
            break
        if not made:
            raise AssertionError(f"branch {c}: propagation stalled")
    return "ok", steps, img


def step_lemma(tag, k, v, target, mems, notmems, excl, hname):
    """One forced-step lemma plus its application line."""
    hyps, args = [], []
    for u in mems:
        hyps.append(f"w ∈ hjNbrs {hname[u][1]}")
        args.append(f"(hj_mem_map ρ hpres {hname[u][0]} (by decide))")
    for u in notmems:
        hyps.append(f"w ∉ hjNbrs {hname[u][1]}")
        args.append(f"(hj_not_mem_map ρ hpres {hname[u][0]} (by decide))")
    for u in excl:
        hyps.append(f"w ≠ {hname[u][1]}")
        args.append(f"(hj_ne_of_value ρ {hname[u][0]} (by decide))")
    concl = f" → w = {target}" if target is not None else " → False"
    stmt = build_mcl.wrap_chain(
        hyps, " →", "    ∀ w : Fin 100,", "      ",
        tail=f"{concl} := by")
    lemma = (f"private theorem {tag}_{k} :\n{stmt}\n"
             "  decide +kernel\n")
    body = build_mcl.wrap_chain(args, "", f"  {tag}_{k} _", "    ")
    return lemma, body


def gen_hj_graph(header, hj):
    rows_lit = ",\n".join(
        wrap_list(sorted(hj[v]), first_indent="   [", indent="    ")
        for v in range(NHJ))
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamLinked

/-!
# The induced Hall-Janko graph on the first 100 points

The neighbourhood of the fixed point 415 in the 416-graph induces the
Hall-Janko strongly regular graph `srg(100, 36, 14, 12)`; the bridge
certificate ties the stored rows to the 416-graph rows.
-/

namespace Sporadic
namespace G24HJ

open G24Graph

set_option Elab.async false

set_option maxHeartbeats 25600000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Rows of the induced Hall-Janko graph. -/
def hjRows : List (List (Fin 100)) :=
  [
{rows_lit}]

/-- The neighbour row of a point. -/
def hjRow (v : Fin 100) : List (Fin 100) :=
  hjRows.getD v.val []

set_option maxHeartbeats 25600000 in
-- Generated finite reduction: row distinctness.
set_option maxRecDepth 400000 in
theorem hjRow_nodup : ∀ v : Fin 100, (hjRow v).Nodup := by
  decide +kernel

set_option maxHeartbeats 25600000 in
-- Generated finite reduction: row lengths.
set_option maxRecDepth 400000 in
theorem hjRow_length : ∀ v : Fin 100, (hjRow v).length = 36 := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Generated finite reduction: the induced rows agree with the
-- 416-graph adjacency.
set_option maxRecDepth 400000 in
theorem hjRow_iff416 :
    ∀ v w : Fin 100,
      w ∈ hjRow v ↔
        (⟨w.val, by omega⟩ : Fin 416) ∈ nbrs ⟨v.val, by omega⟩ := by
  decide +kernel

/-- The neighbour set of a point. -/
def hjNbrs (v : Fin 100) : Finset (Fin 100) :=
  ⟨(↑(hjRow v) : Multiset (Fin 100)),
    Multiset.coe_nodup.mpr (hjRow_nodup v)⟩

theorem mem_hjNbrs {{w v : Fin 100}} : w ∈ hjNbrs v ↔ w ∈ hjRow v := by
  simp [hjNbrs]

theorem hjNbrs_card (v : Fin 100) : (hjNbrs v).card = 36 := by
  show Multiset.card (↑(hjRow v) : Multiset (Fin 100)) = 36
  rw [Multiset.coe_card]
  exact hjRow_length v

/-- Neighbour-map preservation on the induced graph. -/
def PreservesHJ (ρ : Equiv.Perm (Fin 100)) : Prop :=
  ∀ v : Fin 100, (hjNbrs v).image ρ = hjNbrs (ρ v)

theorem hj_mem_map (ρ : Equiv.Perm (Fin 100)) (hpres : PreservesHJ ρ)
    {{u u' v : Fin 100}} (hu : ρ u = u') (hv : v ∈ hjNbrs u) :
    ρ v ∈ hjNbrs u' := by
  rw [← hu, ← hpres u]
  exact Finset.mem_image_of_mem ρ hv

theorem hj_not_mem_map (ρ : Equiv.Perm (Fin 100))
    (hpres : PreservesHJ ρ)
    {{u u' v : Fin 100}} (hu : ρ u = u') (hv : v ∉ hjNbrs u) :
    ρ v ∉ hjNbrs u' := by
  rw [← hu, ← hpres u]
  intro hmem
  obtain ⟨w, hw, hww⟩ := Finset.mem_image.mp hmem
  exact hv (ρ.injective hww ▸ hw)

theorem hj_ne_of_value (ρ : Equiv.Perm (Fin 100)) {{u w e : Fin 100}}
    (hu : ρ u = e) (hne : w ≠ u) : ρ w ≠ e := fun h =>
  hne (ρ.injective (h.trans hu.symm))

theorem preservesHJ_one : PreservesHJ 1 := by
  intro v
  simp

theorem preservesHJ_mul {{g h : Equiv.Perm (Fin 100)}}
    (hg : PreservesHJ g) (hh : PreservesHJ h) :
    PreservesHJ (g * h) := by
  intro v
  have himg : (hjNbrs v).image ⇑(g * h) = ((hjNbrs v).image h).image g := by
    rw [Finset.image_image]
    rfl
  rw [himg, hh v, hg (h v)]
  rfl

theorem preservesHJ_inv {{g : Equiv.Perm (Fin 100)}}
    (hg : PreservesHJ g) : PreservesHJ g⁻¹ := by
  intro v
  have h := hg (g⁻¹ v)
  have hv : g (g⁻¹ v) = v := Equiv.Perm.eq_inv_iff_eq.mp rfl
  rw [hv] at h
  rw [← h, Finset.image_image]
  have hcomp : (⇑g⁻¹ ∘ ⇑g) = id := by
    funext x
    exact Equiv.Perm.inv_eq_iff_eq.mpr rfl
  rw [hcomp, Finset.image_id]

end G24HJ
end Sporadic
"""
    (G24DIR / "HJGraph.lean").write_text(text)


def gen_hj_pins(header, hj):
    pin3 = sorted(x for x in range(NHJ)
                  if x not in hj[99] and x not in hj[0]
                  and x not in (99, 0))
    assert len(pin3) == 42 and 38 in pin3
    prof1 = (BRANCH_PT in hj[99], BRANCH_PT in hj[0], BRANCH_PT in hj[38])
    assert prof1 == (True, True, False)
    pin1 = sorted(x for x in range(NHJ) if x not in BASE
                  and (x in hj[99], x in hj[0], x in hj[38]) == prof1)
    disj = " ∨ ".join(f"x = {c}" for c in pin1)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.HJGraph

/-!
# Pin certificates for the Hall-Janko base `(99, 0, 38)`

`pin3List` (42 points) collects the common non-neighbours of 99 and 0;
`pin1List` (10 points) collects the candidates for the image of the
branch point 1, of which two die during forced propagation.
-/

namespace Sporadic
namespace G24HJ

set_option Elab.async false

/-- The 42 candidates for the image of 38. -/
def pin3List : List (Fin 100) :=
{wrap_list(pin3)}

set_option maxHeartbeats 25600000 in
-- Generated finite reduction.
set_option maxRecDepth 400000 in
theorem pin3_cert :
    ∀ x : Fin 100, x ∉ hjNbrs 99 → x ∉ hjNbrs 0 → x ≠ 99 → x ≠ 0 →
      x ∈ pin3List := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- Generated finite reduction.
set_option maxRecDepth 400000 in
theorem pin3_nodup : pin3List.Nodup := by
  decide +kernel

theorem pin3_length : pin3List.length = 42 := by
  decide +kernel

/-- The 10 profile-consistent candidates for the image of 1. -/
def pin1List : List (Fin 100) :=
{wrap_list(pin1)}

set_option maxHeartbeats 25600000 in
-- Generated finite reduction.
set_option maxRecDepth 400000 in
theorem pin1_cert :
    ∀ x : Fin 100, x ∈ hjNbrs 99 → x ∈ hjNbrs 0 → x ∉ hjNbrs 38 →
      x ∈ pin1List := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- Generated finite reduction.
set_option maxRecDepth 400000 in
theorem pin1_cases :
    ∀ x : Fin 100, x ∈ pin1List → {disj} := by
  decide +kernel

end G24HJ
end Sporadic
"""
    (G24DIR / "HJPins.lean").write_text(text)
    return pin1


def gen_tail_perms(header, sols):
    parts = []
    for k, sol in enumerate(sols):
        inv = pinv(sol)
        parts.append(f"""
set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Value table of tail completion {k}. -/
def tailFwd{k} : List (Fin 100) :=
{wrap_list(list(sol))}

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Inverse table of tail completion {k}. -/
def tailInv{k} : List (Fin 100) :=
{wrap_list(list(inv))}

set_option maxHeartbeats 6400000 in
-- 100-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem tail{k}_leftInv :
    ∀ x : Fin 100, (tailInv{k}.getD (tailFwd{k}.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 100-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem tail{k}_rightInv :
    ∀ x : Fin 100, (tailFwd{k}.getD (tailInv{k}.getD x.1 0).1 0) = x := by
  decide +kernel

/-- Tail completion {k} as a permutation. -/
def tailPerm{k} : Equiv.Perm (Fin 100) :=
  ⟨fun x => tailFwd{k}.getD x.1 0, fun x => tailInv{k}.getD x.1 0,
    tail{k}_leftInv, tail{k}_rightInv⟩
""")
    tail8 = ", ".join(f"tailPerm{k}" for k in range(len(sols)))
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.HJPins

/-!
# The eight base-fixing completions of the Hall-Janko graph
-/

namespace Sporadic
namespace G24HJ

set_option Elab.async false
{"".join(parts)}
/-- All eight completions. -/
def tail8List : List (Equiv.Perm (Fin 100)) :=
  [{tail8}]

end G24HJ
end Sporadic
"""
    (G24DIR / "HJTailPerms.lean").write_text(text)


def gen_tail_branch(header, k, c, steps, sol, prev):
    hname = {99: ("h99", "99"), 0: ("h0", "0"), 38: ("h38", "38"),
             BRANCH_PT: ("h1", str(c))}
    lemmas, proof = [], []
    for i, (v, target, mems, notmems, excl) in enumerate(steps):
        lemma, body = step_lemma(f"stepT{k}", i, v, target, mems,
                                 notmems, excl, hname)
        lemmas.append(lemma)
        proof.append(f"  have hv{v} : ρ {v} = {target} :=\n{body}")
        hname[v] = (f"hv{v}", str(target))
    leaf = ["  apply Equiv.ext", "  intro x", "  fin_cases x"]
    for x in range(NHJ):
        leaf.append(f"  · exact {hname[x][0]}")
    text = f"""{header}import {prev}

/-!
# Forced completion branch {k}: `ρ 1 = {c}`
-/

namespace Sporadic
namespace G24HJ

set_option maxRecDepth 200000
set_option Elab.async false

{chr(10).join(lemmas)}
set_option maxHeartbeats 819200000 in
-- Forced propagation with 100 case checks; elaboration-heavy.
/-- Branch {k} of the completion tree. -/
theorem tail_branch_{k} (ρ : Equiv.Perm (Fin 100))
    (hpres : PreservesHJ ρ) (h99 : ρ 99 = 99) (h0 : ρ 0 = 0)
    (h38 : ρ 38 = 38) (h1 : ρ 1 = {c}) :
    ρ = tailPerm{k} := by
{chr(10).join(proof)}
{chr(10).join(leaf)}

end G24HJ
end Sporadic
"""
    (G24DIR / f"HJTail{k}.lean").write_text(text)
    return f"FiniteSimpleGroups.Sporadic.G24.HJTail{k}"


def gen_dead_branch(header, deads, prev):
    parts = []
    for c, steps, (v, mems, notmems, excl) in deads:
        hname = {99: ("h99", "99"), 0: ("h0", "0"), 38: ("h38", "38"),
                 BRANCH_PT: ("h1", str(c))}
        lemmas, proof = [], []
        for i, (sv, target, sm, snm, sx) in enumerate(steps):
            lemma, body = step_lemma(f"stepD{c}", i, sv, target, sm,
                                     snm, sx, hname)
            lemmas.append(lemma)
            proof.append(f"  have hv{sv} : ρ {sv} = {target} :=\n{body}")
            hname[sv] = (f"hv{sv}", str(target))
        lemma, body = step_lemma(f"stepD{c}", len(steps), v, None, mems,
                                 notmems, excl, hname)
        lemmas.append(lemma)
        proof.append(f"  exact\n{body}")
        parts.append(f"""
{chr(10).join(lemmas)}
set_option maxHeartbeats 102400000 in
-- Dead branch: the constraints are unsatisfiable.
/-- The branch `ρ 1 = {c}` admits no completion. -/
theorem dead_{c} (ρ : Equiv.Perm (Fin 100)) (hpres : PreservesHJ ρ)
    (h99 : ρ 99 = 99) (h0 : ρ 0 = 0) (h38 : ρ 38 = 38)
    (h1 : ρ 1 = {c}) : False := by
{chr(10).join(proof)}
""")
    text = f"""{header}import {prev}

/-!
# The two dead branches of the completion tree
-/

namespace Sporadic
namespace G24HJ

set_option maxRecDepth 200000
set_option Elab.async false
{"".join(parts)}
end G24HJ
end Sporadic
"""
    (G24DIR / "HJDead.lean").write_text(text)
    return "FiniteSimpleGroups.Sporadic.G24.HJDead"


def gen_assembly(header, pin1, live_vals, dead_vals, prev):
    cases = []
    for c in pin1:
        if c in live_vals:
            k = live_vals.index(c)
            wrap = "List.Mem.head _"
            for _ in range(k):
                wrap = f"List.Mem.tail _ ({wrap})"
            cases.append(
                f"  · rw [tail_branch_{k} ρ hpres h99 h0 h38 h]\n"
                f"    exact {wrap}")
        else:
            cases.append(
                f"  · exact (dead_{c} ρ hpres h99 h0 h38 h).elim")
    rc = " | ".join("h" for _ in pin1)
    text = f"""{header}import {prev}

/-!
# The completion tree assembled

A neighbour-preserving permutation fixing `99`, `0`, `38` is one of
the eight tail completions.
-/

namespace Sporadic
namespace G24HJ

set_option Elab.async false

/-- The base-fixing automorphisms are exactly the eight tails. -/
theorem tail_eight (ρ : Equiv.Perm (Fin 100)) (hpres : PreservesHJ ρ)
    (h99 : ρ 99 = 99) (h0 : ρ 0 = 0) (h38 : ρ 38 = 38) :
    ρ ∈ tail8List := by
  have hp1 : ρ 1 ∈ pin1List :=
    pin1_cert _ (hj_mem_map ρ hpres h99 (by decide))
      (hj_mem_map ρ hpres h0 (by decide))
      (hj_not_mem_map ρ hpres h38 (by decide))
  rcases pin1_cases _ hp1 with {rc}
{chr(10).join(cases)}

theorem tail8_length : tail8List.length = 8 := by
  rfl

end G24HJ
end Sporadic
"""
    (G24DIR / "HJAssembly.lean").write_text(text)
    return "FiniteSimpleGroups.Sporadic.G24.HJAssembly"


def gen_ghat_shards(header, prev):
    ranges = [(lo, min(lo + GHAT_SHARD_W, NG))
              for lo in range(0, NG, GHAT_SHARD_W)]
    shard_dir = G24DIR / "GhatPres"
    shard_dir.mkdir(parents=True, exist_ok=True)
    expected = {f"Shard{si:02d}.lean" for si in range(len(ranges))}
    for old in shard_dir.glob("Shard*.lean"):
        if old.name not in expected:
            old.unlink()
    for si, (lo, hi) in enumerate(ranges):
        module = f"FiniteSimpleGroups.Sporadic.G24.GhatPres.Shard{si:02d}"
        text = f"""{header}import {prev}

/-!
# `ghatT` preservation certificate: rows `[{lo}, {hi})`
-/

namespace Sporadic
namespace G24HJ
namespace GhatShards

open G24Graph G24Fam

set_option Elab.async false

set_option maxHeartbeats 102400000 in
-- Generated finite reduction; row-quantified to bound memory.
set_option maxRecDepth 400000 in
theorem ghat_maps_{lo:03d}_{hi:03d} :
    ∀ v : Fin 416, {lo} ≤ v.val → v.val < {hi} →
      ∀ w ∈ nbrsRow v, ghatT w ∈ nbrsRow (ghatT v) := by
  decide +kernel

end GhatShards
end G24HJ
end Sporadic
"""
        (shard_dir / f"Shard{si:02d}.lean").write_text(text)
        prev = module
    return ranges, prev


def gen_omega(header, omega, ranges, prev):
    inv = pinv(omega)
    cases = []
    for si, (lo, hi) in enumerate(ranges):
        if hi < NG:
            cases.append(
                f"  rcases Nat.lt_or_ge v.val {hi} with h{si + 1} | h{si + 1}\n"
                f"  · exact GhatShards.ghat_maps_{lo:03d}_{hi:03d} v "
                f"{'(by omega)' if lo == 0 else f'h{si}'} h{si + 1} w hw")
        else:
            cases.append(
                f"  exact GhatShards.ghat_maps_{lo:03d}_{hi:03d} v "
                f"h{si} v.isLt w hw")
    text = f"""{header}import {prev}

/-!
# The lifted outer preserves the graph; its restriction is `omegaPerm`

`ghatT` fixes 415 and preserves the 416-graph, so it restricts to an
automorphism `omegaPerm` of the induced Hall-Janko graph.  The
restriction certificate mirrors the Bridge certificates for the
generators.
-/

namespace Sporadic
namespace G24HJ

open G24Graph G24Fam

set_option Elab.async false

private theorem ghat_maps_nbrs :
    ∀ v : Fin 416, ∀ w ∈ nbrsRow v, ghatT w ∈ nbrsRow (ghatT v) := by
  intro v w hw
{chr(10).join(cases)}

/-- The lifted outer preserves the 416-graph. -/
theorem ghatT_preserves : PreservesNbrs ghatT := by
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact mem_nbrs_iff.mpr (ghat_maps_nbrs v u (mem_nbrs_iff.mp hu))
  · rw [Finset.card_image_of_injective _ ghatT.injective,
      nbrs_card_all v, nbrs_card_all (ghatT v)]

set_option maxHeartbeats 6400000 in
-- The lifted outer fixes infinity.
theorem ghatT_fixes_inf : ghatT (415 : Fin 416) = 415 := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Value table of the outer restriction. -/
def omegaFwd : List (Fin 100) :=
{wrap_list(list(omega))}

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Inverse table of the outer restriction. -/
def omegaInv : List (Fin 100) :=
{wrap_list(list(inv))}

set_option maxHeartbeats 6400000 in
-- 100-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem omega_leftInv :
    ∀ x : Fin 100, (omegaInv.getD (omegaFwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 100-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem omega_rightInv :
    ∀ x : Fin 100, (omegaFwd.getD (omegaInv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- The Hall-Janko outer automorphism as a 100-point permutation. -/
def omegaPerm : Equiv.Perm (Fin 100) :=
  ⟨fun x => omegaFwd.getD x.1 0, fun x => omegaInv.getD x.1 0,
    omega_leftInv, omega_rightInv⟩

set_option maxHeartbeats 51200000 in
-- The lift acts on the Hall-Janko part as the outer restriction.
set_option maxRecDepth 400000 in
theorem ghatT_restr :
    ∀ v : Fin 100,
      (ghatT ⟨v.val, by omega⟩ : Fin 416).val = (omegaPerm v).val := by
  decide +kernel

set_option maxHeartbeats 102400000 in
-- Generated finite reduction: omega preserves the induced rows.
set_option maxRecDepth 400000 in
private theorem omega_maps :
    ∀ v : Fin 100, ∀ w ∈ hjRow v, omegaPerm w ∈ hjRow (omegaPerm v) := by
  decide +kernel

/-- The outer restriction preserves the Hall-Janko graph. -/
theorem omega_preservesHJ : PreservesHJ omegaPerm := by
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact mem_hjNbrs.mpr (omega_maps v u (mem_hjNbrs.mp hu))
  · rw [Finset.card_image_of_injective _ omegaPerm.injective,
      hjNbrs_card, hjNbrs_card]

end G24HJ
end Sporadic
"""
    (G24DIR / "OmegaData.lean").write_text(text)


def main():
    from build_g24 import HEADER
    from g24_roots import construct_family

    print("constructing G2(4) data for part6 (takes a few minutes) ...")
    (named, gadj, cls, fix_lists, triples_idx, act_tables,
     ghat, ghat3, tri_tables) = construct_family()

    hj = [frozenset(w for w in gadj[v] if w < NHJ) for v in range(NHJ)]
    build_mcl.NV = NHJ

    prof1 = (BRANCH_PT in hj[99], BRANCH_PT in hj[0], BRANCH_PT in hj[38])
    pin1 = sorted(x for x in range(NHJ) if x not in BASE
                  and (x in hj[99], x in hj[0], x in hj[38]) == prof1)
    assert len(pin1) == 10

    live, deads = [], []
    for c in pin1:
        kind, steps, extra = propagate_branch(hj, c)
        if kind == "ok":
            sol = [extra[v] for v in range(NHJ)]
            live.append((c, steps, sol))
            print(f"branch pi(1)={c}: complete in {len(steps)} steps")
        else:
            deads.append((c, steps, extra))
            print(f"branch pi(1)={c}: dead after {len(steps)} steps")
    assert len(live) == 8 and len(deads) == 2
    assert live[0][2] == list(range(NHJ)), "identity must be branch 0"

    # omega
    assert ghat[415] == 415 and all(ghat[v] < NHJ for v in range(NHJ))
    omega = [ghat[v] for v in range(NHJ)]
    assert all((omega[w] in hj[omega[v]]) == (w in hj[v])
               for v in range(NHJ) for w in range(NHJ))

    gen_hj_graph(HEADER, hj)
    pin1_l = gen_hj_pins(HEADER, hj)
    assert pin1_l == pin1
    sols = [sol for (_, _, sol) in live]
    gen_tail_perms(HEADER, sols)
    prev = "FiniteSimpleGroups.Sporadic.G24.HJTailPerms"
    for k, (c, steps, sol) in enumerate(live):
        prev = gen_tail_branch(HEADER, k, c, steps, sol, prev)
    prev = gen_dead_branch(HEADER, deads, prev)
    live_vals = [c for (c, _, _) in live]
    dead_vals = [c for (c, _, _) in deads]
    prev = gen_assembly(HEADER, pin1, live_vals, dead_vals, prev)
    ranges, prev = gen_ghat_shards(HEADER, prev)
    gen_omega(HEADER, omega, ranges, prev)
    print(f"wrote part6: HJGraph, HJPins, HJTailPerms, 8 branches, "
          f"HJDead, HJAssembly, {len(ranges)} GhatPres shards, OmegaData")


if __name__ == "__main__":
    main()

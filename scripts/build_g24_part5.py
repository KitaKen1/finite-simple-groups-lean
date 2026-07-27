#!/usr/bin/env python3
"""Part 5 of the G2(4) generator: the 1365-family separation machinery.

The 1365 long-root subgroups are materialized as their 96-point
fixed-set unions, lexicographically sorted.  Certificates:
  * family data (6 chunks) with per-row sortedness and adjacent
    lexicographic strictness (injectivity without quadratic cost);
  * per-generator (and for the cubed outer-lift) row-image
    certificates `image g (famAt j) = famAt (tau_g j)`;
  * table-backed permutations of `Fin 1365` for each action.

The `Linked` relation and the sign argument live in the hand layer.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_co3 import pmul, pinv  # noqa: E402

NG = 416
NF = 1365
FAM_CHUNK = 228
ACT_SHARD_ROWS = 90

ACT_NAMES = ["g24a", "g24b", "g24c", "g24e", "ghat3"]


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


def gen_fam_data(g24dir, header, unions):
    n_chunks = (NF + FAM_CHUNK - 1) // FAM_CHUNK
    chunk_texts = []
    for k in range(n_chunks):
        lo, hi = k * FAM_CHUNK, min((k + 1) * FAM_CHUNK, NF)
        rows_lit = ",\n".join(
            wrap_list(unions[j], first_indent="   [", indent="    ")
            for j in range(lo, hi))
        chunk_texts.append(f"""
set_option maxHeartbeats 51200000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Family rows `{lo}..{hi - 1}`. -/
def famChunk{k} : List (List (Fin 416)) :=
  [
{rows_lit}]
""")
    dispatch = []
    for k in range(n_chunks):
        lo = k * FAM_CHUNK
        hi = min(lo + FAM_CHUNK, NF)
        if k < n_chunks - 1:
            dispatch.append(f"  if j.val < {hi} then"
                            f" famChunk{k}.getD (j.val - {lo}) [] else")
        else:
            dispatch.append(f"  famChunk{k}.getD (j.val - {lo}) []")
    disp = "\n".join(dispatch)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.Bridge

/-!
# The 1365-family of long-root fixed-set unions

Each of the 1365 long-root subgroups of G2(4) is materialized as the
96-point union of the fixed sets of its three involutions, sorted
lexicographically across the family.
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false
{"".join(chunk_texts)}
/-- The family row of an index. -/
def famRow (j : Fin 1365) : List (Fin 416) :=
{disp}

/-- Bitmask of a row. -/
def rowMask (l : List (Fin 416)) : Nat :=
  l.foldr (fun v m => m ||| (1 <<< v.val)) 0

end G24Fam
end Sporadic
"""
    (g24dir / "FamData.lean").write_text(text)


def gen_fam_order(g24dir, header):
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamData

/-!
# Family well-formedness: sorted rows, strict lexicographic order

Row sortedness gives per-row distinctness; adjacent lexicographic
strictness across the family gives global injectivity at linear cost.
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false

/-- Linear boolean sortedness check (kernel-friendly: the proof
object stays linear in the row length, unlike the `Pairwise`
instance). -/
def sortedB : List (Fin 416) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (decide (a < b)) && sortedB (b :: t)

set_option maxHeartbeats 409600000 in
-- Generated finite reduction: each row passes the boolean check.
set_option maxRecDepth 400000 in
theorem famRow_sortedB : ∀ j : Fin 1365, sortedB (famRow j) = true := by
  decide +kernel

theorem sortedB_pairwise :
    ∀ l : List (Fin 416), sortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp
  | a :: b :: t, h => by
      rw [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hab, ht⟩ := h
      have hp := sortedB_pairwise (b :: t) ht
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · exact lt_trans hab ((List.pairwise_cons.mp hp).1 x hx')

/-- Each family row is strictly sorted. -/
theorem famRow_sorted :
    ∀ j : Fin 1365, (famRow j).Pairwise (· < ·) := fun j =>
  sortedB_pairwise _ (famRow_sortedB j)

set_option maxHeartbeats 409600000 in
-- Generated finite reduction: row masks are strictly increasing,
-- hence rows are pairwise distinct as sets.
set_option maxRecDepth 400000 in
theorem famRow_mask_lt :
    ∀ j : Fin 1364,
      rowMask (famRow ⟨j.val, by omega⟩) <
        rowMask (famRow ⟨j.val + 1, by omega⟩) := by
  decide +kernel

set_option maxHeartbeats 409600000 in
-- Generated finite reduction: every row has exactly 96 points.
set_option maxRecDepth 400000 in
theorem famRow_length : ∀ j : Fin 1365, (famRow j).length = 96 := by
  decide +kernel

end G24Fam
end Sporadic
"""
    (g24dir / "FamOrder.lean").write_text(text)


def gen_fam_perms(g24dir, header, named, ghat3):
    """Chunk-dispatched copies of the acting permutations.

    Kernel getD walks on the monolithic 416-tables are quadratic in
    expression count across a shard; the 8x52 chunked copies keep
    every walk short.  A one-time agreement certificate ties each copy
    to the verified permutation.
    """
    perms = {nm: list(named[nm]) for nm in
             ("g24a", "g24b", "g24c", "g24e")}
    perms["ghat3"] = list(ghat3)
    ref = {nm: (f"G24Perm.{nm}" if nm != "ghat3" else "ghatCubed")
           for nm in perms}
    parts = []
    for nm, tbl in perms.items():
        chunk_defs = []
        n_chunks = 8
        width = 52
        for k in range(n_chunks):
            lo, hi = k * width, min((k + 1) * width, NG)
            chunk_defs.append(f"""
set_option maxHeartbeats 6400000 in
-- Generated table chunk; elaboration only.
set_option maxRecDepth 400000 in
/-- Chunk {k} of the dispatched copy of `{nm}`. -/
def permFChunk{k}_{nm} : List (Fin 416) :=
{wrap_list(tbl[lo:hi])}
""")
        dispatch = []
        for k in range(n_chunks):
            lo, hi = k * width, min((k + 1) * width, NG)
            if k < n_chunks - 1:
                dispatch.append(f"  if v.val < {hi} then"
                                f" permFChunk{k}_{nm}.getD"
                                f" (v.val - {lo}) 0 else")
            else:
                dispatch.append(f"  permFChunk{k}_{nm}.getD"
                                f" (v.val - {lo}) 0")
        disp = "\n".join(dispatch)
        parts.append(f"""{"".join(chunk_defs)}
/-- Chunk-dispatched copy of `{nm}`. -/
def permF_{nm} (v : Fin 416) : Fin 416 :=
{disp}

set_option maxHeartbeats 51200000 in
-- The dispatched copy agrees with the verified permutation.
set_option maxRecDepth 400000 in
theorem permF_{nm}_eq : ∀ v : Fin 416, permF_{nm} v = {ref[nm]} v := by
  decide +kernel
""")
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamTabsE

/-!
# Chunk-dispatched permutation copies for the family shards
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false
{"".join(parts)}
end G24Fam
end Sporadic
"""
    (g24dir / "FamPerms.lean").write_text(text)


def gen_fam_tabs(g24dir, header, tri_tabs_sorted):
    groups = [("A", "g24a", "GhatData"),
              ("B", "g24b", "FamTabsA"),
              ("C", "g24c", "FamTabsB"),
              ("D", "g24e", "FamTabsC"),
              ("E", "ghat3", "FamTabsD")]
    ranges4 = [(0, 342), (342, 684), (684, 1026), (1026, 1365)]
    for suffix, nm, prev in groups:
        tbl = tri_tabs_sorted[nm]
        inv = [0] * NF
        for j, v in enumerate(tbl):
            inv[v] = j
        pieces = []
        for tag, data in (("F", tbl), ("FInv", inv)):
            chunk_defs = []
            n_chunks = (NF + FAM_CHUNK - 1) // FAM_CHUNK
            for k in range(n_chunks):
                lo = k * FAM_CHUNK
                hi = min(lo + FAM_CHUNK, NF)
                chunk_defs.append(f"""
set_option maxHeartbeats 25600000 in
-- Generated index table chunk; elaboration only.
set_option maxRecDepth 400000 in
/-- Chunk {k} of `famTab{tag}_{nm}`. -/
def famTab{tag}Chunk{k}_{nm} : List (Fin 1365) :=
{wrap_list(data[lo:hi])}
""")
            dispatch = []
            for k in range(n_chunks):
                lo = k * FAM_CHUNK
                hi = min(lo + FAM_CHUNK, NF)
                if k < n_chunks - 1:
                    dispatch.append(
                        f"  if j.val < {hi} then"
                        f" famTab{tag}Chunk{k}_{nm}.getD"
                        f" (j.val - {lo}) 0 else")
                else:
                    dispatch.append(
                        f"  famTab{tag}Chunk{k}_{nm}.getD"
                        f" (j.val - {lo}) 0")
            disp = "\n".join(dispatch)
            pieces.append(f"""{"".join(chunk_defs)}
/-- Family index action table of `{nm}` (chunk-dispatched: getD
walks stay short, keeping kernel memory linear). -/
def famTab{tag}_{nm} (j : Fin 1365) : Fin 1365 :=
{disp}
""")
        certs = []
        for direction in ("left", "right"):
            if direction == "left":
                expr = f"famTabFInv_{nm} (famTabF_{nm} x) = x"
            else:
                expr = f"famTabF_{nm} (famTabFInv_{nm} x) = x"
            for i, (lo, hi) in enumerate(ranges4):
                certs.append(f"""set_option maxHeartbeats 409600000 in
-- 1365-point bijectivity certificate, sharded to bound memory.
set_option maxRecDepth 400000 in
private theorem famTab_{nm}_{direction}Inv_{i} :
    ∀ x : Fin 1365, {lo} ≤ x.val → x.val < {hi} →
      {expr} := by
  decide +kernel
""")
            asm = [f"private theorem famTab_{nm}_{direction}Inv :\n"
                   f"    ∀ x : Fin 1365, {expr} := by\n  intro x"]
            for i, (lo, hi) in enumerate(ranges4):
                lb = "(by omega)" if i == 0 else f"h{i}"
                if hi < NF:
                    asm.append(f"  rcases Nat.lt_or_ge x.val {hi}"
                               f" with h{i + 1} | h{i + 1}")
                    asm.append(f"  · exact famTab_{nm}_{direction}"
                               f"Inv_{i} x {lb} h{i + 1}")
                else:
                    asm.append(f"  exact famTab_{nm}_{direction}"
                               f"Inv_{i} x {lb} x.isLt")
            certs.append("\n".join(asm) + "\n")
        certs_text = "\n".join(certs)
        text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.{prev}

/-!
# Family index table and permutation: `{nm}`

One action per module, chunk-dispatched tables: both choices keep the
kernel memory of the bijectivity certificates bounded.
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false
{"".join(pieces)}
{certs_text}
/-- The family index action of `{nm}` as a permutation. -/
def sig_{nm} : Equiv.Perm (Fin 1365) :=
  ⟨famTabF_{nm}, famTabFInv_{nm},
    famTab_{nm}_leftInv, famTab_{nm}_rightInv⟩

end G24Fam
end Sporadic
"""
        (g24dir / f"FamTabs{suffix}.lean").write_text(text)


def gen_fam_maps(g24dir, header):
    core = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamPerms
import Mathlib.Data.Nat.Bitwise

/-!
# Bitmask family-membership checker and its soundness bridge

Each target row is folded into a single natural-number bitmask; the
membership tests are then GMP-accelerated `testBit` calls, keeping
both the kernel time and the kernel memory of the certificates flat.
This is the certified prototype of the bitmask infrastructure planned
for the 1782-point Suzuki layer.
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false

/-- Mask-based membership check over an index range. -/
def famOkM (g : Fin 416 → Fin 416) (f : Fin 1365 → Fin 1365)
    (lo len : Nat) : Bool :=
  (List.range' lo len).all fun n =>
    if h : n < 1365 then
      (famRow ⟨n, h⟩).all fun v =>
        (rowMask (famRow (f ⟨n, h⟩))).testBit (g v).val
    else true

theorem mem_of_testBit_rowMask :
    ∀ (l : List (Fin 416)) (i : Nat),
      (rowMask l).testBit i = true →
      ∀ (h : i < 416), (⟨i, h⟩ : Fin 416) ∈ l := by
  intro l
  induction l with
  | nil =>
      intro i hbit _
      rw [rowMask] at hbit
      simp [Nat.zero_testBit] at hbit
  | cons a t ih =>
      intro i hbit h
      have hunf : rowMask (a :: t) = rowMask t ||| (1 <<< a.val) := rfl
      rw [hunf, Nat.testBit_lor, Bool.or_eq_true] at hbit
      rcases hbit with hbit | hbit
      · exact List.Mem.tail _ (ih i hbit h)
      · rw [Nat.one_shiftLeft] at hbit
        by_cases hia : a.val = i
        · have hfin : (⟨i, h⟩ : Fin 416) = a := Fin.ext hia.symm
          rw [hfin]
          exact List.Mem.head _
        · rw [Nat.testBit_two_pow_of_ne hia] at hbit
          exact absurd hbit (by simp)

theorem famOkM_sound (g : Fin 416 → Fin 416)
    (f : Fin 1365 → Fin 1365) :
    ∀ (len lo : Nat), famOkM g f lo len = true →
      ∀ j : Fin 1365, lo ≤ j.val → j.val < lo + len →
        ∀ v ∈ famRow j, g v ∈ famRow (f j) := by
  intro len
  induction len with
  | zero =>
      intro lo _ j hlo hhi
      exact absurd hhi (by omega)
  | succ n ih =>
      intro lo hOk j hlo hhi v hv
      rw [famOkM, List.range'_succ, List.all_cons,
        Bool.and_eq_true] at hOk
      obtain ⟨hhead, htail⟩ := hOk
      by_cases hj : j.val = lo
      · have hlt : lo < 1365 := hj ▸ j.isLt
        have hhead' : (if h : lo < 1365 then
            (famRow ⟨lo, h⟩).all (fun w =>
              (rowMask (famRow (f ⟨lo, h⟩))).testBit (g w).val)
            else true) = true := hhead
        rw [dif_pos hlt] at hhead'
        have hjeq : (⟨lo, hlt⟩ : Fin 1365) = j := Fin.ext hj.symm
        rw [hjeq] at hhead'
        have hbit := List.all_eq_true.mp hhead' v hv
        have hmem := mem_of_testBit_rowMask _ _ hbit (g v).isLt
        rwa [Fin.eta] at hmem
      · have hlo' : lo + 1 ≤ j.val := by omega
        exact ih (lo + 1) htail j hlo' (by omega) v hv

end G24Fam
end Sporadic
"""
    (g24dir / "FamMapsCore.lean").write_text(core)
    groups = [("A", "g24a", "FamMapsCore"),
              ("B", "g24b", "FamMapsA"),
              ("C", "g24c", "FamMapsB"),
              ("D", "g24e", "FamMapsC"),
              ("E", "ghat3", "FamMapsD")]
    for suffix, nm, prev in groups:
        real = f"G24Perm.{nm}" if nm != "ghat3" else "ghatCubed"
        text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.{prev}

/-!
# Family action certificate: `{nm}` (bitmask form)
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false

set_option maxHeartbeats 819200000 in
-- Generated bitmask membership certificate; all 1365 rows.
set_option maxRecDepth 400000 in
private theorem {nm}_famOkM :
    famOkM permF_{nm} famTabF_{nm} 0 1365 = true := by
  decide +kernel

/-- Every family row maps into its designated target row under
`{nm}`. -/
theorem {nm}_fam_maps :
    ∀ j : Fin 1365, ∀ v ∈ famRow j,
      {real} v ∈ famRow (famTabF_{nm} j) := by
  intro j v hv
  have h := famOkM_sound permF_{nm} famTabF_{nm} 1365 0
    {nm}_famOkM j (by omega) (by omega) v hv
  rwa [permF_{nm}_eq] at h

end G24Fam
end Sporadic
"""
        (g24dir / f"FamMaps{suffix}.lean").write_text(text)


def gen_dword(g24dir, header, word):
    """Certificate `g24d = word(a, b, c, e)`.

    The word string is read as a function composition in letter order:
    `c1 c2 ... cn` denotes `g_{c1} * g_{c2} * ... * g_{cn}` (Lean's
    `*` on `Equiv.Perm` is function composition), verified against the
    numeric data before emission.
    """
    letter = {"a": "G24Perm.g24a", "b": "G24Perm.g24b",
              "c": "G24Perm.g24c", "e": "G24Perm.g24e",
              "A": "G24Perm.g24a⁻¹", "B": "G24Perm.g24b⁻¹",
              "C": "G24Perm.g24c⁻¹", "E": "G24Perm.g24e⁻¹"}
    chunk_sz = 64
    chunks = [word[i:i + chunk_sz] for i in range(0, len(word), chunk_sz)]
    defs = []
    for k, ch in enumerate(chunks):
        body = ""
        for i, c in enumerate(reversed(ch)):
            body = (letter[c] if i == 0
                    else f"{letter[c]} *\n    ({body})")
        defs.append(f"""
/-- Chunk {k} of the word for `g24d`. -/
def dwChunk{k} : Equiv.Perm (Fin 416) :=
  {body}
""")
    prod = ""
    for k in range(len(chunks)):
        prod = (f"dwChunk{k}" if not prod
                else f"{prod} *\n    dwChunk{k}")
    ranges8 = [(lo, min(lo + 52, NG)) for lo in range(0, NG, 52)]
    certs = []
    for i, (lo, hi) in enumerate(ranges8):
        certs.append(f"""set_option maxHeartbeats 409600000 in
-- Pointwise word evaluation, sharded to bound memory.
set_option maxRecDepth 400000 in
private theorem dword_eq_{i} :
    ∀ x : Fin 416, {lo} ≤ x.val → x.val < {hi} →
      dwordPerm x = G24Perm.g24d x := by
  decide +kernel
""")
    asm = ["theorem dword_eq : dwordPerm = G24Perm.g24d := by",
           "  apply Equiv.ext", "  intro x"]
    for i, (lo, hi) in enumerate(ranges8):
        lb = "(by omega)" if i == 0 else f"h{i}"
        if hi < NG:
            asm.append(f"  rcases Nat.lt_or_ge x.val {hi}"
                       f" with h{i + 1} | h{i + 1}")
            asm.append(f"  · exact dword_eq_{i} x {lb} h{i + 1}")
        else:
            asm.append(f"  exact dword_eq_{i} x {lb} x.isLt")
    certs_text = "\n".join(certs) + "\n" + "\n".join(asm)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamOrder

/-!
# `g24d` as a word in the order-3 generators

The generator `g24d` (of order 10) lies in the subgroup generated by
the four order-3 generators; the explicit word below certifies it.
This removes the need for any sign certificate for `g24d` in the
family separation argument.
-/

namespace Sporadic
namespace G24Fam
{"".join(defs)}
/-- The full word. -/
def dwordPerm : Equiv.Perm (Fin 416) :=
  {prod}

{certs_text}

end G24Fam
end Sporadic
"""
    (g24dir / "DWord.lean").write_text(text)


def gen_ghat_data(g24dir, header, ghat, ghat3):
    parts = []
    for nm, perm in (("ghatT", ghat), ("ghatCubed", ghat3)):
        fwd = wrap_list(list(perm))
        inv = wrap_list(list(pinv(perm)))
        parts.append(f"""
set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Value table of `{nm}`. -/
def {nm}Fwd : List (Fin 416) :=
{fwd}

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Inverse table of `{nm}`. -/
def {nm}Inv : List (Fin 416) :=
{inv}

set_option maxHeartbeats 6400000 in
-- 416-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem {nm}_leftInv :
    ∀ x : Fin 416, ({nm}Inv.getD ({nm}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 416-point bijectivity certificate.
set_option maxRecDepth 400000 in
private theorem {nm}_rightInv :
    ∀ x : Fin 416, ({nm}Fwd.getD ({nm}Inv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- `{nm}` as a permutation. -/
def {nm} : Equiv.Perm (Fin 416) :=
  ⟨fun x => {nm}Fwd.getD x.1 0, fun x => {nm}Inv.getD x.1 0,
    {nm}_leftInv, {nm}_rightInv⟩
""")
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.FamOrder

/-!
# The lifted outer, its cube, and the family index tables

`ghatT` is the lift of the Hall-Janko outer automorphism (the field
automorphism side of `G2(4).2`); `ghatCubed = ghatT ^ 3` realizes an
order-4 action on the 1365-family whose sign is `-1` -- the invariant
separating `G2(4)` from its automorphism extension.
-/

namespace Sporadic
namespace G24Fam

set_option Elab.async false
{"".join(parts)}
set_option maxHeartbeats 25600000 in
-- The cube relation between the two tables; kernel-checked.
theorem ghatCubed_eq : ghatT * ghatT * ghatT = ghatCubed := by
  apply Equiv.ext
  decide +kernel

end G24Fam
end Sporadic
"""
    (g24dir / "GhatData.lean").write_text(text)


def main():
    from build_g24 import G24DIR, HEADER
    from g24_roots import construct_family

    print("constructing G2(4) family data (takes a few minutes) ...")
    (named, gadj, cls, fix_lists, triples_idx, act_tables,
     ghat, ghat3, tri_tables) = construct_family()

    # 96-point unions, lexicographically sorted across the family
    raw = []
    for tri in triples_idx:
        u = set()
        for i in tri:
            u |= set(fix_lists[i])
        raw.append(sorted(u))
    assert all(len(u) == 96 for u in raw)
    order = sorted(range(NF), key=lambda j: sum(1 << v for v in raw[j]))
    rank = [0] * NF
    for r, j in enumerate(order):
        rank[j] = r
    unions = [raw[j] for j in order]
    masks = [sum(1 << v for v in u) for u in unions]
    assert all(masks[r] < masks[r + 1] for r in range(NF - 1))

    # remap the index tables through the sort and re-verify them fully
    tabs_sorted = {}
    for nm in ACT_NAMES:
        old = tri_tables[nm]
        tabs_sorted[nm] = [rank[old[order[r]]] for r in range(NF)]
    perms = {nm: named[nm] for nm in ACT_NAMES if nm != "ghat3"}
    perms["ghat3"] = ghat3
    for nm in ACT_NAMES:
        p, t = perms[nm], tabs_sorted[nm]
        for j in range(NF):
            assert sorted(p[v] for v in unions[j]) == unions[t[j]], (nm, j)
    print("family action tables re-verified after sorting")

    # sign data of the cubed outer on the sorted family (relabeling
    # conjugation preserves all of it)
    t = tabs_sorted["ghat3"]
    fix1 = sum(1 for j in range(NF) if t[j] == j)
    t2 = [t[t[j]] for j in range(NF)]
    fix2 = sum(1 for j in range(NF) if t2[j] == j)
    t4 = [t2[t2[j]] for j in range(NF)]
    assert all(t4[j] == j for j in range(NF))
    assert (fix1, fix2) == (9, 25), (fix1, fix2)
    a = (fix2 - fix1) // 2
    b = (NF - fix2) // 4
    assert (a + b) % 2 == 1
    print(f"sign data: support {NF - fix1}, square support {NF - fix2},"
          f" a={a}, b={b}")

    # the d-word, verified compositionally (function composition in
    # letter order, matching Lean's `*`)
    dword = ("BeBaceAeBcbEAbcBCAEAeAcBAcbaAcABCabCacbCBAeBcbEAAeBcbE"
             "AbcBCAcBAcba")
    gens = {"a": named["g24a"], "b": named["g24b"], "c": named["g24c"],
            "e": named["g24e"]}
    for k in list(gens):
        gens[k.upper()] = pinv(gens[k])
    p = list(range(NG))
    for chx in dword:
        g = gens[chx]
        p = [p[g[i]] for i in range(NG)]
    assert p == list(named["g24d"]), "d-word verification failed"
    print(f"d-word verified, length {len(dword)}")

    gen_fam_data(G24DIR, HEADER, unions)
    gen_fam_order(G24DIR, HEADER)
    gen_ghat_data(G24DIR, HEADER, ghat, ghat3)
    gen_fam_tabs(G24DIR, HEADER, tabs_sorted)
    gen_fam_perms(G24DIR, HEADER, named, ghat3)
    gen_fam_maps(G24DIR, HEADER)
    gen_dword(G24DIR, HEADER, dword)
    print(f"wrote part5: FamData, FamOrder, GhatData, FamTabs A-E, "
          f"FamPerms, FamMaps core+A-E, DWord under {G24DIR}")


if __name__ == "__main__":
    main()

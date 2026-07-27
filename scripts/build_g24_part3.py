#!/usr/bin/env python3
"""Part 3 of the G2(4) generator: chain words and the residual tree.

The chain runs along [415, 0, 1, 2, 3, 6, 12] with orbit sizes
[416, 100, 36, 7, 6, 2, 2].  Word tables come from a word-tracking
Schreier-Sims; the residual certificate is the 409-step forced
propagation ending in the unique identity completion.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from co3_words import word_bsgs, simplify, inv_word, eval_word  # noqa: E402
from explore_co3 import pmul, pinv  # noqa: E402

NG = 416
BASE = [415, 0, 1, 2, 3, 6, 12]
ORBS = [416, 100, 36, 7, 6, 2, 2]

LETTER = {"a": "Gen.a", "A": "Gen.aInv", "b": "Gen.b", "B": "Gen.bInv",
          "c": "Gen.c", "C": "Gen.cInv", "d": "Gen.d", "D": "Gen.dInv",
          "e": "Gen.e", "E": "Gen.eInv"}

LEVEL_NAMES = ["levelZeroWord", "levelOneWord", "levelTwoWord",
               "levelThreeWord", "levelFourWord", "levelFiveWord",
               "levelSixWord"]


def word_lit(w):
    return "[" + ", ".join(LETTER[ch] for ch in w) + "]"


def build_words(named):
    import co3_words
    co3_words.CUBE_LETTERS = set("abceABCE")
    letters = {}
    for ch, nm in zip("abcde", ["g24a", "g24b", "g24c", "g24d", "g24e"]):
        letters[ch] = named[nm]
        letters[ch.upper()] = pinv(named[nm])
    base, levels, order, sift = word_bsgs(letters, NG, tuple(BASE),
                                          rounds=2000)
    assert order == 251596800, order
    tables = []
    for li, lv in enumerate(levels[:7]):
        pts = sorted(lv["orb"].keys())
        assert len(pts) == ORBS[li], (li, len(pts))
        rows = {}
        for x in pts:
            w, p = lv["orb"][x]
            chk = eval_word(w, letters, NG)
            assert chk == p and p[lv["pt"]] == x, (li, x)
            for b in BASE[:li]:
                assert p[b] == b, (li, x, b)
            rows[x] = w
        tables.append((lv["pt"], rows))
    return tables, letters


def gen_chain_words(g24dir, header, tables):
    sections = []
    maxlen = 0
    for li, (bpt, rows) in enumerate(tables):
        arms = []
        for x in sorted(rows):
            w = rows[x]
            maxlen = max(maxlen, len(w))
            arms.append(f"  | {x} => {word_lit(w)}")
        arms_txt = "\n".join(arms)
        concl_parts = [
            f"(Word.eval ({LEVEL_NAMES[li]} x)) ({b} : Fin 416) = {b}"
            for b in BASE[:li]]
        concl_parts.append(
            f"(Word.eval ({LEVEL_NAMES[li]} x)) ({bpt} : Fin 416) = x")
        concl = " ∧\n      ".join(concl_parts)
        pts = sorted(rows)
        pts_def = ""
        if len(pts) == NG:
            quant = "∀ x : Fin 416,"
            hyp = ""
        else:
            lst_lines = []
            cur = "  ["
            for i, x in enumerate(pts):
                piece = str(x) + ("," if i < len(pts) - 1 else "")
                if len(cur) + len(piece) + 2 > 96:
                    lst_lines.append(cur)
                    cur = "   "
                cur += (" " if not cur.endswith("[") and cur.strip()
                        else "") + piece
            lst_lines.append(cur + "]")
            lst_lit = "\n".join(lst_lines)
            pts_def = f"""
set_option maxRecDepth 400000 in
/-- Level-{li} orbit points. -/
def {LEVEL_NAMES[li]}Pts : List (Fin 416) :=
{lst_lit}
"""
            quant = "∀ x : Fin 416,"
            hyp = f"\n      x ∈ {LEVEL_NAMES[li]}Pts →"
        sections.append(f"""{pts_def}
set_option maxHeartbeats 51200000 in
-- Generated word table; elaboration only.
set_option maxRecDepth 400000 in
/-- Level-{li} transversal words. -/
def {LEVEL_NAMES[li]} (x : Fin 416) : Word :=
  match x.val with
{arms_txt}
  | _ => []

set_option maxHeartbeats 409600000 in
-- Kernel evaluation of the level-{li} words at the base points.
set_option maxRecDepth 1000000 in
theorem {LEVEL_NAMES[li]}_cert :
    {quant}{hyp}
      {concl} := by
  decide +kernel
""")
    body = "".join(sections)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.Words

/-!
# Chain word tables for the seven levels

Transversal words along the base `[415, 0, 1, 2, 3, 6, 12]`, with
kernel-checked fixing and mapping certificates.
-/

namespace Sporadic
namespace G24Chain

open G24Words G24Words.Word

set_option Elab.async false
{body}
end G24Chain
end Sporadic
"""
    (g24dir / "ChainWords.lean").write_text(text)
    return maxlen


def build_tree(nbrs_sets, base):
    """Forced propagation tree at 416; expects a single identity leaf."""
    import build_mcl
    build_mcl.NV = NG
    lemmas = []
    kcount = [0]

    def emit_steps(steps, hname, proof, indent):
        for (v, target, mems, notmems, excl) in steps:
            kcount[0] += 1
            k = kcount[0]
            hyps, args = [], []
            for u in mems:
                hyps.append(f"w ∈ nbrs {hname[u][1]}")
                args.append(
                    f"(mem_nbrs_map π hpres {hname[u][0]} (by decide))")
            for u in notmems:
                hyps.append(f"w ∉ nbrs {hname[u][1]}")
                args.append(
                    f"(not_mem_nbrs_map π hpres {hname[u][0]}"
                    f" (by decide))")
            for u in excl:
                hyps.append(f"w ≠ {hname[u][1]}")
                args.append(
                    f"(ne_of_value π {hname[u][0]} (by decide))")
            assert len(hyps) <= 6
            stmt = build_mcl.wrap_chain(
                hyps, " →", "    ∀ w : Fin 416,", "      ",
                tail=f" → w = {target} := by")
            lemmas.append(f"private theorem stepQ_{k} :\n{stmt}\n"
                          "  decide +kernel\n")
            body = build_mcl.wrap_chain(
                args, "", f"  stepQ_{k} _", "    ")
            proof.append(f"  have hv{v} : π {v} = {target} :=\n{body}")
            hname[v] = (f"hv{v}", str(target))

    hname0 = {}
    for v in base:
        hname0[v] = (f"h{v}", str(v))
    img0 = {v: v for v in base}
    import build_mcl as bm
    steps, img = bm.forced_steps_partial(nbrs_sets, img0)
    assert len(img) == NG, "propagation incomplete"
    assert all(img[v] == v for v in range(NG)), "non-identity completion"
    proof0 = []
    emit_steps(steps, hname0, proof0, "  ")
    return lemmas, proof0, hname0


def gen_residual(g24dir, header, nbrs_sets, base):
    lemmas, proof0, hname = build_tree(nbrs_sets, base)
    body = "\n".join(proof0)
    base_hyps = " ".join(f"(h{v} : π {v} = {v})" for v in base)
    leaf_lines = []
    leaf_lines.append("  apply Equiv.ext")
    leaf_lines.append("  intro x")
    leaf_lines.append("  fin_cases x")
    for x in range(NG):
        leaf_lines.append(f"  · exact {hname[x][0]}")
    leaf = "\n".join(leaf_lines)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.G24.ChainWords
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-!
# The residual certificate: the base pins everything

A neighbour-preserving permutation fixing the base
`[415, 0, 1, 2, 3, 6, 12]` pointwise is the identity: 409 forced
propagation steps pin every remaining vertex.  No parity mechanism is
needed at this layer -- the outer automorphism cannot fix the base.
-/

namespace Sporadic
namespace G24Residual

open G24Graph

-- The propagation step certificates unfold the 416-entry rows.
set_option maxRecDepth 200000
set_option Elab.async false

{chr(10).join(lemmas)}
set_option maxHeartbeats 819200000 in
-- The forced propagation with 416 case checks is elaboration-heavy.
/-- A base-fixing neighbour-preserving permutation is the identity. -/
theorem fixed_base_unique (π : Equiv.Perm (Fin 416))
    (hpres : PreservesNbrs π)
    {base_hyps} :
    π = 1 := by
{body}
{leaf}

end G24Residual
end Sporadic
"""
    (g24dir / "Residual.lean").write_text(text)
    return len(lemmas)

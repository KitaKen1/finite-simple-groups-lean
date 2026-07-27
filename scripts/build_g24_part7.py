#!/usr/bin/env python3
"""Part 7 of the G2(4) generator: stabilizer words over the 315-part.

The simplicity proof needs the point stabilizer of 415 to act
transitively on both suborbits of the remaining 415 points: the 100
neighbours (covered by the level-1 words) and the 315 non-neighbours,
covered here.  Words use only the four lifted generators, which fix
415; the certificate records both the fixing and the transport from
the base non-neighbour 100.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from explore_g24 import construct  # noqa: E402
from explore_co3 import pinv  # noqa: E402

NG = 416
G24DIR = Path(__file__).resolve().parent.parent / \
    "FiniteSimpleGroups" / "Sporadic" / "G24"

GEN_LEAN = {"a": "Gen.a", "A": "Gen.aInv", "b": "Gen.b", "B": "Gen.bInv",
            "c": "Gen.c", "C": "Gen.cInv", "d": "Gen.d", "D": "Gen.dInv"}


def main():
    from build_g24 import HEADER

    print("constructing G2(4) data for part7 ...")
    named, gadj, cls2a, base_full, j2gens = construct()

    gens = {"a": named["g24a"], "b": named["g24b"], "c": named["g24c"],
            "d": named["g24d"]}
    for k in list(gens):
        gens[k.upper()] = pinv(gens[k])
    for p in gens.values():
        assert p[415] == 415

    # BFS words over the 315-part from base non-neighbour 100
    start = 100
    words = {start: ""}
    frontier = [start]
    while frontier:
        nf = []
        for x in frontier:
            for letter, p in gens.items():
                y = p[x]
                if y >= 100 and y not in words:
                    # word applied first-letter-first (Word.eval semantics:
                    # eval (g :: rest) = eval rest * g.toPerm, so the head
                    # letter acts first); appending the letter to the end
                    # applies it last.
                    words[y] = words[x] + letter
                    nf.append(y)
        frontier = nf
    pts = sorted(words)
    assert pts == list(range(100, 415)), f"orbit incomplete: {len(pts)}"

    # verify: eval word from 100 reaches x, first letter acting first
    def apply_word(w, v):
        for ch in w:
            v = gens[ch][v]
        return v
    for x, w in words.items():
        assert apply_word(w, start) == x
    maxlen = max(len(w) for w in words.values())
    print(f"315-part words complete; max length {maxlen}")

    arms = []
    for x in pts:
        letters = ", ".join(GEN_LEAN[ch] for ch in words[x])
        arms.append(f"  | {x} => [{letters}]")
    arms_text = "\n".join(arms)
    pts_lit_lines = []
    cur = "  ["
    for i, x in enumerate(pts):
        piece = str(x) + ("," if i < len(pts) - 1 else "")
        if len(cur) + len(piece) + 1 > 96:
            pts_lit_lines.append(cur)
            cur = "   "
        cur += piece
    pts_lit_lines.append(cur + "]")
    pts_lit = "\n".join(pts_lit_lines)

    text = f"""{HEADER}import FiniteSimpleGroups.Sporadic.G24.ChainWords

/-!
# Stabilizer words over the 315-part

Words in the four lifted generators (which fix 415) carrying the base
non-neighbour 100 to every point of the 315-suborbit.
-/

namespace Sporadic
namespace G24Chain

open G24Words G24Words.Word

set_option Elab.async false

set_option maxRecDepth 400000 in
/-- The 315 non-neighbour points. -/
def level1bWordPts : List (Fin 416) :=
{pts_lit}

set_option maxHeartbeats 51200000 in
-- Generated word table; elaboration only.
set_option maxRecDepth 400000 in
/-- Stabilizer words reaching the 315-part from 100. -/
def level1bWord (x : Fin 416) : Word :=
  match x.val with
{arms_text}
  | _ => []

set_option maxHeartbeats 409600000 in
-- Kernel evaluation of the 315-part words at the base points.
set_option maxRecDepth 1000000 in
theorem level1bWord_cert :
    ∀ x : Fin 416,
      x ∈ level1bWordPts →
      (Word.eval (level1bWord x)) (415 : Fin 416) = 415 ∧
      (Word.eval (level1bWord x)) (100 : Fin 416) = x := by
  decide +kernel

set_option maxHeartbeats 25600000 in
-- Membership in the 315-part list is equivalent to the value range.
set_option maxRecDepth 400000 in
theorem mem_level1bWordPts :
    ∀ x : Fin 416, x ∈ level1bWordPts ↔ (100 ≤ x.val ∧ x.val < 415) := by
  decide +kernel

end G24Chain
end Sporadic
"""
    (G24DIR / "ChainWords315.lean").write_text(text)
    print(f"wrote ChainWords315.lean ({len(pts)} words)")


if __name__ == "__main__":
    main()

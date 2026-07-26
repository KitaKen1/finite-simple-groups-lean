#!/usr/bin/env python3
"""Part 3 of the Co3 generator: the tau membership certificate.

The McL:2 outer completion tau lifts to a 276-point permutation that
belongs to Co3 but not to the lifted McL; its 1027-letter factorization
over the six generators is verified in eight kernel-checked chunks:
each chunk word evaluates to a table-backed segment permutation, and
the segments multiply to the table of tau.
"""

N_CHUNKS = 16

LETTER = {"a": "Gen.a", "A": "Gen.aInv", "b": "Gen.b", "B": "Gen.bInv",
          "c": "Gen.c", "C": "Gen.cInv", "d": "Gen.d", "D": "Gen.dInv",
          "e": "Gen.e", "E": "Gen.eInv", "f": "Gen.f", "F": "Gen.fInv"}


def word_lines(word, indent="    "):
    """Render a letter string as a wrapped Lean list literal."""
    toks = [LETTER[ch] for ch in word]
    lines, cur = [], indent + "["
    for i, t in enumerate(toks):
        piece = t + ("," if i < len(toks) - 1 else "")
        if len(cur) + len(piece) + 2 > 98:
            lines.append(cur)
            cur = indent + " "
        cur += (" " if cur.strip() else "") + piece
    lines.append(cur + "]")
    return "\n".join(lines)


def gen_tail_certs(co3dir, header, fin_list, tau_word, tau276, pmul, pinv,
                   letters):
    seg_len = (len(tau_word) + N_CHUNKS - 1) // N_CHUNKS
    segs = [tau_word[i * seg_len:(i + 1) * seg_len]
            for i in range(N_CHUNKS)]
    segs = [s for s in segs if s]
    seg_perms = []
    for s in segs:
        p = tuple(range(276))
        for ch in s:
            p = pmul(p, letters[ch])
        seg_perms.append(p)
    total = tuple(range(276))
    for p in seg_perms:
        total = pmul(total, p)
    assert total == tau276, "segment product mismatch"

    chunk_dir = co3dir / "TailChunks"
    chunk_dir.mkdir(parents=True, exist_ok=True)
    expected = {f"Chunk{ci:02d}.lean" for ci in range(len(segs))}
    for old in chunk_dir.glob("Chunk*.lean"):
        if old.name not in expected:
            old.unlink()

    previous = "FiniteSimpleGroups.Sporadic.Co3.Words"
    for ci, (s, p) in enumerate(zip(segs, seg_perms)):
        module = f"FiniteSimpleGroups.Sporadic.Co3.TailChunks.Chunk{ci:02d}"
        fwd = fin_list(list(p))
        inv = fin_list(list(pinv(p)))
        wl = word_lines(s)
        text = f"""{header}import {previous}

/-!
# tau-word segment {ci + 1}/{len(segs)}

A table-backed segment of the 1027-letter factorization of the outer
completion, with its kernel-checked word evaluation.
-/

namespace Sporadic
namespace Co3Tail

open Co3Words

set_option Elab.async false

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Value table of segment {ci}. -/
def seg{ci}Fwd : List (Fin 276) :=
{fwd}

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Inverse value table of segment {ci}. -/
def seg{ci}Inv : List (Fin 276) :=
{inv}

set_option maxHeartbeats 6400000 in
-- 276-point bijectivity certificate, checked by computation.
set_option maxRecDepth 400000 in
private theorem seg{ci}_leftInv :
    ∀ x : Fin 276, (seg{ci}Inv.getD (seg{ci}Fwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 276-point bijectivity certificate, checked by computation.
set_option maxRecDepth 400000 in
private theorem seg{ci}_rightInv :
    ∀ x : Fin 276, (seg{ci}Fwd.getD (seg{ci}Inv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- Segment {ci} of the tau factorization. -/
def seg{ci} : Equiv.Perm (Fin 276) :=
  ⟨fun x => seg{ci}Fwd.getD x.1 0, fun x => seg{ci}Inv.getD x.1 0,
    seg{ci}_leftInv, seg{ci}_rightInv⟩

set_option maxHeartbeats 6400000 in
-- Generated word literal; elaboration only.
set_option maxRecDepth 400000 in
/-- The letters of segment {ci}. -/
def seg{ci}Word : Word :=
{wl}

set_option maxHeartbeats 102400000 in
-- Kernel evaluation of the segment word ({len(s)} letters, 276
-- points).
set_option maxRecDepth 1000000 in
theorem seg{ci}_eval : ∀ x : Fin 276, Word.eval seg{ci}Word x = seg{ci} x := by
  decide +kernel

end Co3Tail
end Sporadic
"""
        (chunk_dir / f"Chunk{ci:02d}.lean").write_text(text)
        previous = module

    fwd = fin_list(list(tau276))
    inv = fin_list(list(pinv(tau276)))
    # right-nested product matching the eval_append decomposition of a
    # left-associated append chain: segN * (segN-1 * (... * seg0))
    prod_expr = "seg0"
    for ci in range(1, len(segs)):
        prod_expr = f"seg{ci} * ({prod_expr})"
    toks = prod_expr.split(" ")
    prod_lines, cur = [], "    "
    for t in toks:
        if len(cur) + len(t) + 1 > 96:
            prod_lines.append(cur)
            cur = "      "
        cur += ("" if cur.strip() == "" else " ") + t
    prod_lines.append(cur)
    prod = chr(10).join(prod_lines).lstrip()
    app_toks = [f"seg{ci}Word" for ci in range(len(segs))]
    app_lines, cur = [], "  "
    for i, t in enumerate(app_toks):
        piece = t + (" ++" if i < len(app_toks) - 1 else "")
        if len(cur) + len(piece) + 1 > 96:
            app_lines.append(cur)
            cur = "    "
        cur += ("" if cur.strip() == "" else " ") + piece
    app_lines.append(cur)
    appends = chr(10).join(app_lines).lstrip()
    rw_toks = ["eval_append"] * (len(segs) - 1)
    rw_lines, cur = [], "  rw ["
    for i, t in enumerate(rw_toks):
        piece = t + ("," if i < len(rw_toks) - 1 else "]")
        if len(cur) + len(piece) + 1 > 96:
            rw_lines.append(cur)
            cur = "    "
        cur += ("" if cur.endswith("[") or cur.strip() == "" else " ") + piece
    rw_lines.append(cur) if cur.strip() else None
    rw_chain = chr(10).join(rw_lines)
    h_toks = [f"h{ci}" for ci in range(len(segs))]
    h_lines, cur = [], "  rw ["
    for i, t in enumerate(h_toks):
        piece = t + ("," if i < len(h_toks) - 1 else "]")
        if len(cur) + len(piece) + 1 > 96:
            h_lines.append(cur)
            cur = "    "
        cur += ("" if cur.endswith("[") or cur.strip() == "" else " ") + piece
    h_lines.append(cur) if cur.strip() else None
    h_rw_chain = chr(10).join(h_lines)
    text = f"""{header}import {previous}

/-!
# The outer completion tau belongs to Co3

`tauC` is the table of the lifted outer completion.  The segment words
concatenate to a factorization of `tauC` over the six generators, so
`tauC` (and its inverse) lies in `Co3Subgroup`.  Together with the
lifted inner involution this realizes all four base-fixing completions
inside Co3 -- the tail of the stabilizer chain has size exactly 4.
-/

namespace Sporadic
namespace Co3Tail

open Co3Words Co3Group Co3Perm

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Value table of the lifted outer completion. -/
def tauCFwd : List (Fin 276) :=
{fwd}

set_option maxHeartbeats 6400000 in
-- Generated data literal; elaboration only.
set_option maxRecDepth 400000 in
/-- Inverse value table of the lifted outer completion. -/
def tauCInv : List (Fin 276) :=
{inv}

set_option maxHeartbeats 6400000 in
-- 276-point bijectivity certificate, checked by computation.
set_option maxRecDepth 400000 in
private theorem tauC_leftInv :
    ∀ x : Fin 276, (tauCInv.getD (tauCFwd.getD x.1 0).1 0) = x := by
  decide +kernel

set_option maxHeartbeats 6400000 in
-- 276-point bijectivity certificate, checked by computation.
set_option maxRecDepth 400000 in
private theorem tauC_rightInv :
    ∀ x : Fin 276, (tauCFwd.getD (tauCInv.getD x.1 0).1 0) = x := by
  decide +kernel

/-- The lifted outer completion as an explicit permutation. -/
def tauC : Equiv.Perm (Fin 276) :=
  ⟨fun x => tauCFwd.getD x.1 0, fun x => tauCInv.getD x.1 0,
    tauC_leftInv, tauC_rightInv⟩

set_option maxHeartbeats 25600000 in
-- 276-point product certificate, checked by computation.
set_option maxRecDepth 400000 in
/-- The segments multiply to `tauC`. -/
theorem seg_prod :
    {prod} = tauC := by
  apply Equiv.ext
  decide +kernel

/-- Word evaluation distributes over concatenation. -/
theorem eval_append (u v : Word) :
    Word.eval (u ++ v) = Word.eval v * Word.eval u := by
  induction u with
  | nil =>
    rw [List.nil_append, Word.eval_nil, mul_one]
  | cons g rest ih =>
    rw [List.cons_append, Word.eval_cons, Word.eval_cons, ih, mul_assoc]

set_option maxHeartbeats 25600000 in
-- Concatenation of sixteen 64-letter word literals; elaboration only.
set_option maxRecDepth 400000 in
/-- The full tau word. -/
def tauWord : Word :=
  {appends}

set_option maxHeartbeats 25600000 in
-- Symbolic assembly over the sixteen kernel-checked segments.
set_option maxRecDepth 400000 in
theorem tauWord_eval : Word.eval tauWord = tauC := by
  unfold tauWord
{rw_chain}
{chr(10).join(f"  have h{ci} : Word.eval seg{ci}Word = seg{ci} :="
              f" Equiv.ext seg{ci}_eval" for ci in range(len(segs)))}
{h_rw_chain}
  exact seg_prod

/-- tau lies in the Co3 subgroup. -/
theorem tauC_mem : tauC ∈ Co3Subgroup := by
  rw [← tauWord_eval]
  exact Word.eval_mem tauWord

end Co3Tail
end Sporadic
"""
    (co3dir / "TailCert.lean").write_text(text)
    return len(segs)

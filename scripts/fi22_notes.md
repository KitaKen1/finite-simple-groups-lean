# Fi22 construction — state as of 2026-08-01 23:20

## What is verified (explore_fi22.py, seed 20260801)

* U6(2) on the 693 isotropic points of H(5,4): order checked.
* A U4(3) < U6(2) found (17th random pair, orders 7x5), orbits on the
  693 are [126, 567] as required.
* Randomized-but-order-certified BSGS chain for U4(3); canonical right
  coset labels; O2 = 2816 cosets built; canon coset-invariance tested.
* O1 internal adjacency = perpendicularity (valency 180, forced by
  lambda(*, u) = 180 and the point-stabilizer orbits 180+512).
* O1<->O2 incidence = single orbit of one incident pair; global count
  identity 2816*C(126,2) = 62370*128 + 177408*80 = 22,176,000 holds,
  i.e. perp pairs lie in 128 cosets, non-perp pairs in 80 — the
  (O1, O1) side of the srg is fully consistent.
* Stabilizer suborbits on O2: [1(self), 1(fiber partner), 567, 567,
  1680].  Fiber partner and 1680 rows are PERFECT (total common = 126,
  non-adjacent).  The two 567s fail with totals 60 and 246 — note
  60 + 246 = 306 = 180 + 126.

## The obstruction

The true Fi22 O2-adjacency (567-valent) must be a stabilizer-invariant
union, but with THIS U4(3)-coset model the only degree-567 unions are
the two 567-suborbits, and each fails the srg by exactly the amounts
that average correctly.  So the O2 G-set is right in size but wrong in
orbital structure: the genuine adjacency cuts across these suborbits.

## Attack vectors for tomorrow

1. **Other U4(3) classes.**  U6(2) has outer automorphism group S3 and
   several maximal classes come in Out-permuted triples (M22, U4(3).2).
   Collect several random U4(3) hits, fingerprint each by the
   pair-orbital signature of its coset action, and rerun the pipeline
   on a representative of each distinct fingerprint.  A different
   class can have the same point-orbit sizes [126, 567] but different
   suborbit structure on 2816.
2. **Forced propagation without the coset model.**  The known part of
   the graph (* + O1 complete, incidence degrees 126/512, missing only
   O2xO2) plus srg counts may determine the O2-adjacency by direct
   constraint propagation over the 2816 unknown rows, seeded from the
   perfect rows (partner, 1680) and the 60/246 discrepancy pattern.
3. **Fischer line structure bottom-up.**  The fibers over the 1408
   U4(3).2-cosets are the lines through *; use the line-map (third
   point of {s, t, s^t}) to EXTEND partial adjacency instead of
   guessing it: adjacency between O2 points may be derivable from the
   already-correct O1 rows via line closure.

## Plan after the graph closes

chain design (fi22_layered_chain.py) -> build_fi22.py from the fixed
Co2 templates (memory law: certificates sized ~6-8 GB at 3510 points)
-> EC2 r7g.8xlarge if the 32-vCPU quota is approved, else 4xlarge ->
Sylow-13 simplicity endgame (13 || |Fi22|, generating pair of
order-13 elements already part of the script's final checks).

## BREAKTHROUGH (2026-08-01 23:15) — the double-cover theory, CONFIRMED

The obstruction is now fully understood.  C(d) = 2.U6(2) is a
NON-SPLIT double cover, so O2 (2816 points) is not a U6(2)-set at all:
d itself acts on O2 as the global fiber flip.  Every U4(3)-coset model
was therefore doomed (the 60/246 paradox is the cover's cocycle
obstruction).

The correct picture, with all numbers verified in Python tonight:

* The 1408 fibers form the honest U6(2)-set U6(2)/U4(3).2, and the
  fiber-level adjacency is the UNIQUE invariant 567-suborbit, giving
  **srg(1408, 567, 246, 216)** — fully verified, zero violations.
* O2 is a Z2-signed double cover of this graph: adjacent fiber pairs
  carry exactly two of the four cross-edges (a sign), non-adjacent
  pairs none; the (w, w-bar) fibers have zero common O2-neighbours.
* The srg conditions decompose per fiber-edge as 246 = 150 + 96 and
  per non-edge as 216 = 108 + 108, matching lambda/mu exactly.

Remaining problem (the only one): determine the edge signs sigma.
Three routes: (a) gauge-fix a spanning tree, propagate signs via the
150-count triangle-parity constraints; (b) spectral: the signed cover
matrix has eigenvalues 63/-9 on the odd isotypics — solve in the
U4(3).2-decomposition; (c) recognize the standard antipodal
2-cover construction (Godsil-Hensel) for this parameter set.

Then: mover via line map with signs known, |Fi22| by BSGS, and the
chain/Lean pipeline as planned.

## CONSTRUCTION COMPLETE (2026-08-02 00:15) — ALL CHECKS PASSED

fi22_cover.py + fi22_final.py, fully from scratch:

* Triangle orbits on a fiber edge: [30, 96, 120]; UNIQUE subset-sum
  (the 96-orbit negative, 150 = 30 + 120) determines the
  gauge-invariant T; pure spanning-tree gauge reconstructs the cover;
  multi-triangle consistency votes never disagreed.
* Cover verified: 567-regular, splits 150/96/108, partners 0.
* Full graph: srg(3510, 693, 180, 126), zero violations.
* Fischer line-map transpositions at points [1, 694, 900, 1800, 2700,
  3300] generate a group of order exactly 64561751654400 = |Fi22|
  (growth 24 -> 648 -> 27371520 -> |Fi22|).
* Order-13 generating pair saved with the graph in /tmp/fi22_group.pkl
  (regenerable deterministically; seed 20260801).

The method (fiber graph + triangle-orbit signs) applies verbatim to
the larger Fischer groups' transposition graphs.

Next: fi22_layered_chain.py (chain with layered words, mirroring Co2),
fi22_chain_data.py, build_fi22.py from the debugged Co2 templates
(file-wide heartbeats, nested bullets, singleton simp, memory law:
z-width for ~6-8 GB certificates), then EC2 verification and the
rank-3 + Sylow-13 simplicity endgame.

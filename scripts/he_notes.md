# He (Held group) campaign notes

Target: |He| = 4030387200 = 2^10 · 3^3 · 5^2 · 7^3 · 17, minimal
faithful degree 2058, point stabilizer S4(4):2 (order 1958400), rank-5
action with suborbits 1 + 136 + 136 + 425 + 1360.

## Bootstrap strategy (2026-08-02/03)

Only external input: the 7-relator presentation of He on its ATLAS
standard generators (a in 2A, b in 7C, ab order 17), checkable by eye
(`explore_he.py:he_relators`).  Everything else derived by Todd-Coxeter.

### The subgroup that works (2026-08-03)

The ATLAS Magma file HeG1-P1.M (mirror: brauer.maths.qmul.ac.uk
/Atlas/spor/He/mag/HeG1-P1.M) states, with the SAME presentation we
use (relator-by-relator match verified):

    M1 = < x, x^(y^2), x^(y^-2) >   -- S4(4):2, index 2058
    "None of the enumerations ... requires more than 1500000 cosets"
    (with ACE)

So the coset enumeration target is ⟨a, a^(b²), a^(b⁻²)⟩ — three short
conjugates of a, NOT the long straight-line-program word.  For the
record, the ATLAS SLP HeG1-max1W1 decodes to generators {a, W} with

    X = b·(ab)⁴·b·(ab)²·b   (length 15),
    W = (ab²)⁻⁷ · X⁷ · (ab²)⁷  (length 147)

which is exactly the word guessed on 2026-08-02 — the word was right,
but ⟨a, W⟩ HLT-enumeration overflows even a 4M-coset table (long
subgroup generators scan terribly), while ⟨a, a^(b²), a^(b⁻²)⟩ is the
form the ATLAS actually certifies as enumerable.

### Enumerator lessons

* TC2 ("HLT + lookahead" in its docstring) had NO lookahead — on a
  full table it just raised.  Pure HLT overshoots ACE's bound by a lot;
  400k and 4M tables both died on all subgroup variants.
* TC3 (`/tmp/tc3.py`, to be promoted into scripts/) implements real
  Havas-style lookahead: on Full, scan [current, n) fill-free against
  all relators (forces coincidences), then compact (renumber live
  cosets, rebuild table).  First cycle on M1: 5.0M -> 3.6M live.
  Memory: 20 bytes/coset flat arrays, 5M limit ≈ 100 MB + compaction
  copy — safe on the 24 GB laptop.

## Simplicity plan — REVISED 2026-08-03 (Co2 pattern generalizes; J1
## refutation certificates NOT needed)

Key discoveries that collapsed the original J1-style plan:

* **He's rank-5 action is primitive by arithmetic alone**: every
  proper nonempty union sum of {136, 136, 425, 1360} plus 1
  (137, 273, 426, 562, 698, 834, 1361, 1497, 1633, 1786, 1922) fails
  to divide 2058 = 2·3·7³.  So Co2's generic
  `isPreprimitive_of_three_suborbits` just needs a five-suborbit
  version (same proof shape, 16 `by_cases` branches), fed by the
  emitted `Suborbits.lean` (cover + orbit_of_mem + cards).  No
  refutation certificates (found in /tmp/he_refut.pkl anyway, unused).
* **S0 := [K1,K1] = Sp4(4)** — three commutators of the K1 strong
  generators generate exactly 979200.  Its orbits on the 2058 points
  are the SAME partition 1+425+1360+136+136 (no 85-point orbit).
* **The 136-point orbit Y (base 33) is rank 3 for S0: 1 + 60 + 75**,
  with 61 ∤ 136 and 76 ∤ 136 — Co2's rank-3 primitivity applies
  verbatim on the Y-subtype.  17² ∤ 979200 and an order-17 generating
  PAIR of S0 exists (/tmp/he_s0_orbit.pkl) — so S0 gets defined as
  `closure {g17a, g17b}` (both order 17, words over K1's alphabet) and
  Co2's whole Simplicity template (primitive → normal transitive →
  136 | |N| → 17 | |N| → `mem_of_orderOf_eq_prime` → contains both
  order-17 generators) transfers with p = 17 on X = Y.
  Faithfulness on Y: build S0's Sims chain with its BASE inside Y —
  the trivial final stabilizer then certifies the pointwise
  Y-stabilizer is trivial.
* **Endgame** (N ⊴ He nontrivial → transitive → |N| = 2058·|N∩Stab|):
  - N∩S0 ≠ ⊥ → = S0 (S0 simple) → |N| ≥ |He|/2 → index ≤ 2 → killed:
    He = ⟨b, ab⟩ with orders 7 and 17, both coprime to 2, so an
    index-2 quotient kills both generators.
  - N∩S0 = ⊥ → N∩K1 injects into K1/S0 (order 2) → |N| ∈ {2058, 4116}
    → Sylow-7 count in N is 1 (≡1 mod 7, divides 6 resp. 12) → the
    343-torsion of N is exactly the unique Sylow P; n ↦ n·0 is
    injective on P (odd order vs |N∩Stab| ≤ 2) → a Stab-invariant
    342-point set minus base = union of suborbits, but 342 is not a
    subset sum of {136, 136, 425, 1360}.  Contradiction.  (J1 step-4
    counting pattern, prime 7 instead of 19.)

Module plan: Simplicity.lean (generic five-suborbit lemma + Co2's
generic lemmas + He assembly), S0Basic/S0Chain*/S0Suborbits (emitted,
second run of the chain machinery over gens g17a, g17b with base ⊆ Y),
S0Simplicity (rank-3 on the Y-subtype), PointStabilizer (card K1 =
1958400, stabEquiv0, [K1:S0] = 2), Endgame, Statement.

## Original J1-style plan (superseded, kept for reference)

1. **S4(4) layer** (`explore_s44.py`): Sp4(4) on the 85 points of
   PG(3,4) (all points isotropic) is RANK 3 with suborbits 1 + 20 + 64;
   85 = 5·17, 21 ∤ 85, 65 ∤ 85 — the Co3/Co2 rank-3 primitivity
   divisibility argument + Sylow 17 apply verbatim.
   |Sp4(4)| = 979200 = 2^8·3^2·5^2·17.  Built from 11 symplectic
   transvections, thinned to a 2-generator pair (orders 3, 17;
   product order 17).  /tmp/s44_group.pkl.
2. **Stabilizer identification for free:** coset 0 of the enumeration
   IS M1 = ⟨a, a^(b²), a^(b⁻²)⟩, so stabilizer generators are explicit
   short words; |Stab| = 1958400 comes from level 1 of the Sims chain.
   Embed Sp4(4) -> Stab by FamilyHom (McL/U43 machinery), index 2.
3. **Transitivity of a nontrivial normal subgroup N:** J1-style — the
   N-orbit of * is {*} ∪ (union of suborbits from {136,136,425,1360});
   stabilizer words make Stab transitive on each suborbit; refutation
   certificates kill each proper nonempty union (14 cases).
4. **Endgame cases** (S := Stab, S0 := embedded Sp4(4), N∩S0 ⊴ S0
   simple):
   * S0 ≤ N: |N| ≥ |He|/2; index 2 is impossible — in a quotient of
     order 2 the image of b dies (order 7) and the image of ab dies
     (order 17), so the image of a dies and the quotient is trivial.
   * N∩S0 = ⊥: [N∩S : N∩S0] ≤ [S:S0] = 2 gives |N| ∈ {2058, 4116} =
     {2·3·7³, 2²·3·7³}; Sylow-7 count is ≡ 1 (mod 7) and divides 6
     resp. 12, hence 1; the unique Sylow-7 subgroup (order 343) is
     characteristic in N, hence normal in He — but a nontrivial normal
     subgroup is transitive (step 3) and 343 < 2058.  Contradiction.
     (Alternative J1-style count: {n·* : n^343 = 1} would be a
     Stab-invariant set of size 343 = 1 + subset-sum of
     {136,136,425,1360}, and no such subset-sum is 342.)

## Scale expectations

He is ~16× smaller than Co2 with ~2058 points (vs 2300): certificate
layer should be laptop-sized (no EC2).  Follow the Co2 memory law:
size certificates by kernel-steps first; measure ONE sift certificate
before mass emission.

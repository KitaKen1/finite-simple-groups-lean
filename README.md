# FiniteSimpleGroups

This repository is a Lean/mathlib project for formalizing concrete finite
simple groups and the certificates needed to verify them inside Lean.

## Status

Among the standard finite simple group families, this repository currently
contains complete Lean proofs for the sporadic Mathieu groups `M11`, `M12`,
`M22`, `M23`, `M24`, the Higman-Sims group `HS`, and the Janko group `J2`,
together with the projective group `PSL(3,4)` and the unitary group
`PSU(3,3)`. The `J1` and `PSL(2,11)` proof sources are included. On
2026-07-25, `bash scripts/check_j1.sh` completed successfully in the current
development workspace, including its public-theorem axiom-whitelist audit.
This was a resumable current-workspace run, not a build from a fresh checkout
or empty project build directory; that clean-from-empty check remains to be
recorded.

| Family | Groups | Lean status |
| --- | --- | --- |
| Cyclic groups of prime order | `C_p` | basic results exist in mathlib; not mirrored here |
| Alternating groups | `A_n`, `5 <= n` | basic results exist in mathlib; not mirrored here |
| Groups of Lie type | `PSL(3,4)` | `Sporadic.L34.simple_L34`, order `20160` (`M22PointStabilizer.card_L34`) |
| Groups of Lie type | `PSU(3,3)` | `Sporadic.simple_U33`, order `6048` (`Sporadic.card_U33`) |
| Groups of Lie type | `PSL(2,11)` | `Sporadic.simple_L211`, order `660` (`Sporadic.card_L211`) |
| Sporadic groups | `M11` | `Sporadic.card_M11` (= 7920), `Sporadic.simple_M11` |
| Sporadic groups | `M12` | `Sporadic.card_M12` (= 95040), `Sporadic.simple_M12` |
| Sporadic groups | `M22` | `Sporadic.card_M22` (= 443520), `Sporadic.simple_M22` |
| Sporadic groups | `M23` | `Sporadic.card_M23` (= 10200960), `Sporadic.simple_M23` |
| Sporadic groups | `M24` | `Sporadic.card_M24` (= 244823040), `Sporadic.simple_M24` |
| Sporadic groups | `HS` | `Sporadic.card_HS` (= 44352000), `Sporadic.simple_HS` |
| Sporadic groups | `J2` | `Sporadic.card_J2` (= 604800), `Sporadic.simple_J2` |
| Sporadic groups | `J1` | current-workspace sequential driver and axiom audit passed 2026-07-25; clean-from-empty run not yet recorded (`scripts/check_j1.sh`) |
| Sporadic groups | `McL` | `Sporadic.simple_McL`, order `898128000` (`Sporadic.card_McL`); fully verified 2026-07-26 via `scripts/check_mcl.sh` (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Sporadic groups | `Co3` | `Sporadic.simple_Co3`, order `495766656000` (`Sporadic.card_Co3`); fully verified 2026-07-27 via `scripts/check_co3.sh` (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Groups of Lie type | `PSU(4,3)` | `Sporadic.simple_U43`, order `3265920` (`Sporadic.card_U43`); fully verified 2026-07-26 (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Sporadic groups | `Suz` | `Sporadic.simple_Suz`, order `448345497600` (`Sporadic.card_Suz`); fully verified 2026-07-28 via `scripts/check_suz.sh` (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Groups of Lie type | `G2(4)` | `Sporadic.simple_G24`, order `251596800` (`Sporadic.card_G24`); fully verified 2026-07-28 via `scripts/check_g24.sh` (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Sporadic groups | `Fi22` | `Sporadic.simple_Fi22`, order `64561751654400` (`Sporadic.card_Fi22`); fully verified 2026-08-02 — the 3510-point 3-transposition representation was built from scratch (U6(2) hermitian geometry plus a signed double cover, see `scripts/fi22_notes.md`); certificate layer (2160 bins) checked across two 16-vCPU/128 GiB EC2 hosts, axiom audit replayed locally (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Sporadic groups | `Co2` | `Sporadic.simple_Co2`, order `42305421312000` (`Sporadic.card_Co2`); fully verified 2026-08-01 — certificate layer (640 bins) checked 16-way on a 16-vCPU/128 GiB EC2 host because one sift certificate peaks near 16 GiB of kernel memory, then the axiom audit was replayed locally against the retrieved oleans (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Sporadic groups | `He` | `Sporadic.simple_He`, order `4030387200` (`Sporadic.card_He`); fully verified 2026-08-03 via `scripts/check_he.sh` — the first group here bootstrapped by Todd-Coxeter coset enumeration from its 7-relator presentation alone (2058 points, see `scripts/he_notes.md`), and the first whose point stabilizer is not simple (`S4(4):2`, handled through its index-2 subgroup `Sp(4,4)`); certificate layer (381 bins, plus 8 for the `Sp(4,4)` layer) checked from a fresh checkout on a 16-vCPU/128 GiB EC2 host, axiom audit replayed locally (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |
| Groups of Lie type | `Sp(4,4)` | `Sporadic.simple_S44`, order `979200` (`Sporadic.card_S44`); the simple index-2 layer of the `S4(4):2` point stabilizer of `He`, verified 2026-08-03 alongside it (axioms: `propext`, `Classical.choice`, `Quot.sound` only) |

```lean
import FiniteSimpleGroups

#check Sporadic.card_M11
#check Sporadic.simple_M11
#check Sporadic.card_M12
#check Sporadic.simple_M12
#check Sporadic.card_M22
#check Sporadic.simple_M22
#check Sporadic.card_M23
#check Sporadic.simple_M23
#check Sporadic.card_M24
#check Sporadic.simple_M24
#check Sporadic.card_HS
#check Sporadic.simple_HS
#check Sporadic.card_J2
#check Sporadic.simple_J2
#check Sporadic.card_U33
#check Sporadic.simple_U33
#check Sporadic.card_J1
#check Sporadic.simple_J1
#check Sporadic.card_L211
#check Sporadic.simple_L211
#check Sporadic.card_He
#check Sporadic.simple_He
#check Sporadic.card_S44
#check Sporadic.simple_S44
```

The verification policy for all twenty public theorems permits only
`propext`, `Classical.choice`, and `Quot.sound` (no `sorry`, no extra
`axiom`, no `native_decide`; some heavy
`M22`/`M23`/`M24`/`HS`/`J2`/`J1` certificates use `decide +kernel`, which
is kernel-checked reduction and adds no axioms). The 2026-07-25
current-workspace J1 audit found no dependency of the four public
`J1`/`PSL(2,11)` theorems outside this whitelist.

## Trust model

The external generators are untrusted preprocessing tools. They search for
candidate words, tables, graph data, propagation traces, and shard boundaries,
but neither their implementation nor their assertions are premises of a Lean
theorem. The generated certificate data is committed as Lean source, and Lean
independently checks every property needed by the final order and simplicity
theorems. Incorrect or incomplete certificate data is rejected during
elaboration or kernel checking; generated Lean source is separately scanned
for proof escape hatches and the public theorems receive an axiom-whitelist
audit. Python is not needed to check the committed proofs.

Finite certificate computations use kernel-checked `decide` or
`decide +kernel`. The project does not use `sorry`, additional axioms, or
`native_decide` to accept certificate results. The permitted axiom
dependencies of the public theorems are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

Large finite checks may be split into separately compiled shards. Sharding is
exhaustive, not sampling: Lean checks the target predicate on every element of
each shard, proves that the shards cover the full finite domain, and derives the
original unsharded theorem inside Lean. Sharding changes compilation order and
peak memory use only; it does not move verification outside the Lean kernel.

For future large groups, generated certificates should follow the same
resource contract: keep data, heavy leaf checks, and the final combining proof
in separate modules; split each finite universal check into complete ranges;
serialize memory-heavy modules through their import chain or a driver script;
and reduce shard width when a module exceeds the current target of 12 GiB peak
RSS on a 24 GiB development host. The threshold is an engineering target, not
a logical assumption. If even one outer-domain case is too large, split the
inner finite domain or introduce smaller checked intermediate certificates
rather than weakening the proof. A final public-theorem audit must still
reject every axiom dependency outside `propext`, `Classical.choice`, and
`Quot.sound`.

## Proof architecture

Each group is defined as the subgroup of `Equiv.Perm (Fin n)` generated by
explicit permutations. External computation (Python; for
`M23`/`M24`/`HS`/`J2`/`J1` the scripts `scripts/build_m23.py`,
`scripts/build_m24.py`, `scripts/build_hs.py`, `scripts/build_u33.py`,
`scripts/build_j2.py`, `scripts/build_l211.py`, and `scripts/build_j1.py`
are kept in this repository, the older scripts in
the private development repositories)
generated the candidate certificate data — words in the generators,
Steiner-system blocks, block-index permutations, conjugation tables — and
Lean re-verifies every claim by kernel-checked `decide` proofs, so the
library is self-contained.

* **Orders** are proved by verified stabilizer chains
  (`M11`: 11·10·9·8, `M12`: 12·11·10·9·8, `M22`: 22·21·20·16·3,
  `M23`: 23·22·21·20·16·3, `M24`: 24·23·22·21·20·16·3,
  `HS`: 100·22·21·20·16·3, `J2`: 100·36·42·4, `J1`: 266·11·10·6,
  `McL`: 275·112·30·54·9·2), with the
  Witt designs `S(4,5,11)`, `S(5,6,12)`, `S(3,6,22)`, `S(4,7,23)`,
  `S(5,8,24)`, the strongly regular graphs `srg(100,22,0,6)` (Higman-Sims)
  and `srg(100,36,14,12)` (Hall-Janko), and the distance-regular
  Livingstone graph (11-regular on 266 vertices, for `J1`) certifying the
  final stabilizer steps and the non-sharply-transitive orbit bounds.  Each chain reuses the
  previous group's chain words verbatim below its first level: the tower is
  built by adding one generator per degree, the earlier generators being
  read on the larger point set (fixing the new point; for `HS` the `M22`
  generators act on the 100 graph vertices through the block action on the
  77 hexads, for `J2` the `U3(3)` generators act on the 100 vertices
  through the actions on a 36-element family of secant sets and on the 63
  secants of the Hermitian unital, and for `J1` the `PSL(2,11)` generators
  act on the 266 vertices through the actions on 11 matchings, the 12
  points of `P¹(F11)`, and two hexad families of sizes 110 and 132).  The
  four-element final stabilizer of the `J2` chain is pinned by forced
  propagation: an even neighbour-map-preserving permutation fixing the
  base is one of four listed elements (the four odd completions are killed
  by the parity certificate, which cuts the graph's `Aut = J2:2` down to
  `J2`).  The six-element final stabilizer of the `J1` chain closes the
  same way but without a parity certificate: all three generators are
  checked to preserve the committed adjacency, distance-2, and distance-4
  tables, and their joint propagation leaves exactly the six listed
  base-stabilizer completions.  The formal upper bound does not require a
  theorem identifying the full automorphism group of the adjacency graph.
  The `McL` chain closes with a two-element final stabilizer and a new
  parity mechanism: the base-fixing outer completions of the McLaughlin
  graph (`Aut = McL:2`) are even on the 275 vertices, so the `J2`-style
  sign certificate cannot apply; instead all five generators are taken of
  order 3 (an odd-order element acts evenly on every finite set), while
  the outer completions have order 4 and act oddly on the 15400 edges —
  kernel-checked moved-edge counts and the cycle-type formula for
  `σ⁴ = 1` exclude them.
  The `Co3` chain runs over the two-graph of the McLaughlin graph on
  276 points: two-graph preservation collapses to a single
  descendant-graph certificate per generator through an XOR
  reconstruction identity (no triple enumeration), five of the six
  order-3 generators are `extendDomain` lifts of the verified McL
  generators, and the four-element final stabilizer realizes both
  outer completions of the McLaughlin graph inside `Co3` — the
  membership certificate is a kernel-checked 1027-letter word.
  The `G2(4)` order is pinned through a descent to the Hall-Janko
  point stabilizer: the stabilizer of a point of the 416-vertex
  rank-3 graph restricts faithfully into the automorphism group of
  the induced Hall-Janko graph, which pin certificates and an 8-way
  forced completion tree bound by `2 |J2|`; the Lagrange dichotomy
  `{|J2|, 2 |J2|}` is decided by the fourth parity mechanism of the
  project — a second permutation representation on the 1365
  long-root subgroups (materialized as 96-point fixed-set unions
  with GMP-bitmask membership certificates), on which every member
  acts evenly (order-3 generators for free, `g24d` via a 66-letter
  word) while the cube of the lifted outer field automorphism is an
  odd permutation by the `σ⁴ = 1` cycle-type formula.
  The `Suz` order is pinned at the summit of the tower: the Suzuki
  graph `srg(1782, 416, 100, 96)` is stored as one GMP bitmask per
  vertex (adjacency tests and all bulk certificates are `testBit`
  folds), the six generators carry mask-transport certificates
  bridged by a generic injective-fold lemma, the stabilizer of a
  point restricts faithfully onto the verified 416-graph with image
  exactly `G2(4)` (`Aut` of the 416-graph is bounded by
  `2 |G2(4)|` through the Hall-Janko descent, and the doubled case
  dies on vertex parity: every member is even on the 1782 points —
  the four order-3 lifts, the order-3 mover, and the transplanted
  66-letter word — while the order-4 outer witness has support
  counts `1768 / 1740` and is odd), and the level-0 words are
  transitive.
* **Simplicity** of `M11` is by a conjugacy-class counting certificate.
  `M12`, `M22`, `M23`, `M24`, `HS`, `J2`, and `J1` use the classical
  point-stabilizer route: the stabilizer of a point is identified with the
  previously formalized group (`M11`, `PSL(3,4)`, `M22`, `M23`, `M22` again
  for `HS`, `PSU(3,3)` for `J2`, and `PSL(2,11)` for `J1`), and a
  nontrivial normal subgroup is forced to be everything.  The regular case is excluded by Cauchy's
  theorem for `M12`/`M22`/`M24` (two distinct prime orders in a single
  conjugacy class); for `M23` the regular subgroup has prime order 23, so a
  conjugation-power certificate is used (`j^5 ≡ 1 (mod 23)` pins `j = 1`,
  making an order-5 element a centralizing point stabilizer of a transitive
  group — impossible).  `HS` and `J2` are only rank 3, so transitivity of
  the normal subgroup comes from edge/non-edge orbital word certificates
  plus diameter-two certificates for the graph and its complement, and the
  regular case of order 100 is excluded by counting elements of order 5:
  the count is a union of stabilizer orbits (`22`, `77`, or `99` for `HS`;
  `36`, `63`, or `99` for `J2`), yet for `HS` it must be divisible by
  `φ(5) = 4`, and for `J2` a subgroup of order 100 has a unique Sylow
  5-subgroup (the Sylow count divides 100 and is `≡ 1 mod 5`), which holds
  at most 24 elements of order 5.  `J1` is rank 5: the orbit of `*` under
  a normal subgroup is `{*}` together with a union of the four suborbits
  (word certificates make the stabilizer transitive on each), and fourteen
  refutation certificates — one per proper nonempty union — force the
  orbit to be everything; the regular case of order `266 = 2·7·19` has a
  unique Sylow 19-subgroup, hence exactly `18` elements of order 19, but
  the image of that element set on the vertices is a union of suborbits,
  of size `11`, `12`, `23`, `110`, `132`, or larger — never `18`.  `McL`
  follows the `HS`/`J2` rank-3 route with point stabilizer `PSU(4,3)`:
  the regular case of order `275 = 5²·11` has a unique Sylow 11-subgroup
  of order 11, hence at most `10` elements of order 11, but the
  stabilizer-orbit structure forces the order-11 count to be `112`,
  `162`, or `274`.
* **`PSL(3,4)`** is proved simple by a certificate-driven Iwasawa-style
  argument: the 21×15 family of elations of PG(2,4), their conjugation
  tables and commutator identities make the group perfect and force every
  nontrivial normal subgroup to contain the commutator subgroup.
  **`PSU(3,3)`** mirrors the same argument on the 28 points of the
  Hermitian unital of `GF(9)`, with the 28×2 family of transvection-like
  words; its order `6048` closes through the embedding into the point
  stabilizer of `J2` (mirroring how `PSL(3,4)` closes through `M22`).
  **`PSL(2,11)`** mirrors it again on the 12 points of `P¹(F11)` with the
  12×10 family of unipotents; its order `660` closes through the embedding
  into the point stabilizer of `J1`.  **`PSU(4,3)`** upgrades the Iwasawa
  pattern to a rank-3 domain: it acts on the 112 totally isotropic lines
  of `H(3,9)` (the `GQ(3,9)` collinearity graph `srg(112,30,2,10)`), four
  transvection generators are necessary (three always fix the radical of
  the span of their centres), a nontrivial normal subgroup is made
  transitive by the `J2`-style edge/non-edge orbital certificates, and
  the abelian Iwasawa subgroup is generated by the 20 pairwise-commuting
  transvections with centre on the base line; its order `3265920` closes
  through the embedding into the point stabilizer of `McL`.

## Build

```bash
lake build
```

For the J1 target on a 24 GiB machine, use the sequential, resumable driver
instead of allowing independent heavy modules to overlap:

```bash
bash scripts/check_j1.sh
```

The McL target follows the same resource contract with its own
sequential driver:

```bash
bash scripts/check_mcl.sh
```

The He target has its own driver, which also scans for proof escape
hatches and runs the axiom audit. Its certificate bins are Fi22-class in
memory (one 1M-lookup bin peaks near 16 GiB of kernel memory), so a
24 GiB development host cannot check this layer; it was run on a
16-vCPU/128 GiB host:

```bash
bash scripts/check_he.sh
```

Minimal public API and axiom-dependency check:

```lean
import FiniteSimpleGroups

#print axioms Sporadic.simple_M11
#print axioms Sporadic.simple_M12
#print axioms Sporadic.simple_M22
#print axioms Sporadic.simple_M23
#print axioms Sporadic.simple_M24
#print axioms Sporadic.simple_HS
#print axioms Sporadic.simple_J2
#print axioms Sporadic.simple_U33
#print axioms Sporadic.simple_J1
#print axioms Sporadic.simple_L211
#print axioms Sporadic.simple_He
#print axioms Sporadic.simple_S44
```

## Layout

```text
FiniteSimpleGroups.lean
FiniteSimpleGroups/Sporadic/M11.lean
FiniteSimpleGroups/Sporadic/M11/
FiniteSimpleGroups/Sporadic/M12.lean
FiniteSimpleGroups/Sporadic/M12/
FiniteSimpleGroups/Sporadic/M22.lean
FiniteSimpleGroups/Sporadic/M22/          (includes the PSL(3,4) layer in L34/)
FiniteSimpleGroups/Sporadic/M23.lean
FiniteSimpleGroups/Sporadic/M23/
FiniteSimpleGroups/Sporadic/M24.lean
FiniteSimpleGroups/Sporadic/M24/
FiniteSimpleGroups/Sporadic/HS.lean
FiniteSimpleGroups/Sporadic/HS/
FiniteSimpleGroups/Sporadic/J2.lean
FiniteSimpleGroups/Sporadic/J2/           (includes the PSU(3,3) layer in U33/)
FiniteSimpleGroups/Sporadic/J1.lean
FiniteSimpleGroups/Sporadic/J1/           (includes the PSL(2,11) layer in L211/)
FiniteSimpleGroups/Sporadic/McL.lean
FiniteSimpleGroups/Sporadic/McL/          (includes the PSU(4,3) layer in U43/)
FiniteSimpleGroups/Sporadic/He.lean
FiniteSimpleGroups/Sporadic/He/           (includes the Sp(4,4) layer in the S0* modules)
FiniteSimpleGroupsLean4Web/               (standalone single-file versions)
scripts/build_m23.py                      (M23 certificate generator)
scripts/build_m24.py                      (M24 certificate generator)
scripts/build_hs.py                       (HS certificate generator)
scripts/build_u33.py                      (U3(3) certificate generator)
scripts/build_j2.py                       (J2 certificate generator)
scripts/build_l211.py                     (PSL(2,11) certificate generator)
scripts/build_j1.py                       (J1 certificate generator)
scripts/build_u43.py                      (U4(3) certificate generator)
scripts/build_mcl.py                      (McL certificate generator)
scripts/he_coset_enum.py                  (He: Todd-Coxeter from the presentation)
scripts/build_he.py                       (He certificate generator)
scripts/build_he_s0.py                    (Sp(4,4) layer certificate generator)
scripts/build_lean4web.py                 (Lean4Web single-file assembler)
lakefile.lean
lake-manifest.json
lean-toolchain
```

`FiniteSimpleGroups/Sporadic/<G>/README.md` records the generators,
certificate policy, and external-data provenance for each group.

## Lean4Web

Standalone single-file versions (outside the Lake build):

* `FiniteSimpleGroupsLean4Web/M11Lean4Web.lean` — `M11` (order and simplicity).
* `FiniteSimpleGroupsLean4Web/M12Lean4Web.lean` — `M12`, including the full
  `M11` proof it depends on.
* `FiniteSimpleGroupsLean4Web/M22Lean4Web.lean` — `M22`, self-contained,
  including the `PSL(3,4)` simplicity layer.
* `FiniteSimpleGroupsLean4Web/M23Lean4Web.lean` — `M23`, self-contained,
  including the full `M22` layer it depends on.
* `FiniteSimpleGroupsLean4Web/M24Lean4Web.lean` — `M24`, self-contained,
  including the full `M22` and `M23` layers it depends on.
* `FiniteSimpleGroupsLean4Web/HSLean4Web.lean` — `HS`, self-contained,
  including the full `M22` layer it depends on.
* `FiniteSimpleGroupsLean4Web/J2Lean4Web.lean` — `J2`, self-contained,
  including the `PSU(3,3)` simplicity layer (independent of the Mathieu
  tower).
* `FiniteSimpleGroupsLean4Web/J1Lean4Web.lean` — `J1`, self-contained,
  including the `PSL(2,11)` simplicity layer (independent of the Mathieu
  tower).

Open in Lean4Web:
[M11Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM11Lean4Web.lean) ·
[M12Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM12Lean4Web.lean) ·
[M22Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM22Lean4Web.lean) ·
[M23Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM23Lean4Web.lean) ·
[M24Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM24Lean4Web.lean) ·
[HSLean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FHSLean4Web.lean) ·
[J2Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FJ2Lean4Web.lean) ·
[J1Lean4Web.lean](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FJ1Lean4Web.lean)

(The `M12`/`M22`/`M23`/`M24`/`HS`/`J2`/`J1` files are large; the Lean4Web server may need a while, and
very heavy certificates may exceed its time limits — the authoritative check
is `lake build`.)

## AI Usage Disclosure

* `M11`: developed with assistance from OpenAI Codex (GPT-5.5, xhigh reasoning) and ChatGPT 5.5 Pro.
* `M12`, `M22`, `M23`, `M24`, `HS`, `J2`, `J1`, `McL`, `He`, `PSL(3,4)`, `PSU(3,3)`, `PSL(2,11)`, `PSU(4,3)`, and `Sp(4,4)`: developed with assistance from Claude Code (Fable 5, 1M context, high reasoning).
* The J1 memory-sharding, sequential verification driver, and trust-audit
  refactor were developed with OpenAI Codex.

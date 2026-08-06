# FiniteSimpleGroups

Lean 4 / Mathlib formalizations of concrete finite simple groups. Each group is
built as an explicit subgroup of `Equiv.Perm (Fin n)`, and both its order and
its simplicity are proved inside Lean from kernel-checked certificates.

```lean
import FiniteSimpleGroups

#check Sporadic.card_He     -- Nat.card He.HeSubgroup = 4030387200
#check Sporadic.simple_He   -- IsSimpleGroup He.HeSubgroup
```

## Results

Every group `G` in the tables exposes `Sporadic.card_G` and
`Sporadic.simple_G`. All of these theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound` — no `sorry`, no extra `axiom`, no
`native_decide`.

### Sporadic groups

| Group | Order | Verified |
| --- | --- | --- |
| `M11` | 7920 | `lake build` |
| `M12` | 95040 | `lake build` |
| `M22` | 443520 | `lake build` |
| `M23` | 10200960 | `lake build` |
| `M24` | 244823040 | `lake build` |
| `HS` | 44352000 | `lake build` |
| `J2` | 604800 | `lake build` |
| `J1` | 175560 | 2026-07-25 · `check_j1.sh` [^j1] |
| `McL` | 898128000 | 2026-07-26 · `check_mcl.sh` |
| `Co3` | 495766656000 | 2026-07-27 · `check_co3.sh` |
| `Suz` | 448345497600 | 2026-07-28 · `check_suz.sh` |
| `Co2` | 42305421312000 | 2026-08-01 · `check_co2.sh` |
| `Fi22` | 64561751654400 | 2026-08-02 · `check_fi22.sh` |
| `He` | 4030387200 | 2026-08-03 · `check_he.sh` |

[^j1]: The `J1` run was resumable and in the current workspace, not from a
fresh checkout; the clean-from-empty check is not yet recorded. It is the
only entry here not backed by a clean run.

### Groups of Lie type

Formalized because they appear as point stabilizers or tower layers, but each
is a complete result in its own right.

| Group | Order | Appears as | Verified |
| --- | --- | --- | --- |
| `PSL(2,11)` | 660 | point stabilizer of `J1` | `lake build` |
| `PSU(3,3)` | 6048 | point stabilizer of `J2` | `lake build` |
| `PSL(3,4)` [^l34] | 20160 | point stabilizer of `M22` | `lake build` |
| `U4(2)` | 25920 | base of the unitary tower | 2026-07-28 · `check_u42.sh` |
| `Sp(4,4)` | 979200 | index 2 in the `S4(4):2` stabilizer of `He` | 2026-08-03 · `check_he.sh` |
| `PSU(4,3)` | 3265920 | point stabilizer of `McL` | 2026-07-26 |
| `U5(2)` | 13685760 | second unitary layer | 2026-07-31 · `check_u52.sh` |
| `G2(4)` | 251596800 | point stabilizer of `Suz` | 2026-07-28 · `check_g24.sh` |
| `U6(2)` | 9196830720 | top of the unitary tower, toward `Co2` | 2026-07-31 · `check_u62.sh` |

[^l34]: `PSL(3,4)` is the one irregular name: `Sporadic.L34.simple_L34` and
`M22PointStabilizer.card_L34`.

Cyclic groups `C_p` and alternating groups `A_n` (`n ≥ 5`) already have the
basic results in Mathlib and are not mirrored here.

## Trust model

The external generators (Python) are untrusted preprocessing tools. They
search for candidate words, tables, graph data, propagation traces, and shard
boundaries, but neither their implementation nor their assertions are premises
of a Lean theorem. The generated certificate data is committed as Lean source,
and Lean independently checks every property the order and simplicity theorems
need. Incorrect or incomplete data is rejected during elaboration or kernel
checking. **Python is not needed to check the committed proofs.**

Finite certificate computations use kernel-checked `decide` or `decide
+kernel`; the latter is kernel-checked reduction and adds no axioms. Generated
Lean source is separately scanned for proof escape hatches, and the public
theorems receive an axiom-whitelist audit.

Large finite checks may be split into separately compiled shards. **Sharding
is exhaustive, not sampling:** Lean checks the target predicate on every
element of each shard, proves the shards cover the full finite domain, and
derives the original unsharded theorem inside Lean. Sharding changes
compilation order and peak memory only; it does not move verification outside
the Lean kernel.

## Build

```bash
lake build
```

The heavy targets have their own sequential, resumable drivers, which also run
the escape-hatch scan and the axiom audit:

| Driver | Note |
| --- | --- |
| `scripts/check_j1.sh` | fits a 24 GiB machine |
| `scripts/check_mcl.sh` | fits a 24 GiB machine |
| `scripts/check_co3.sh`, `check_suz.sh`, `check_g24.sh` | |
| `scripts/check_u42.sh`, `check_u52.sh`, `check_u62.sh` | |
| `scripts/check_co2.sh`, `check_fi22.sh`, `check_he.sh` | need a 128 GiB host — single bins peak near 16 GiB of kernel memory |

Axiom-dependency check:

```lean
import FiniteSimpleGroups

#print axioms Sporadic.simple_M11
#print axioms Sporadic.simple_He
-- … and likewise for every group in the tables above
```

## Layout

```text
FiniteSimpleGroups.lean
FiniteSimpleGroups/Sporadic/<G>.lean       public statements for group <G>
FiniteSimpleGroups/Sporadic/<G>/           its certificate and proof modules
FiniteSimpleGroups/Sporadic/Unitary/       the U4(2) → U5(2) → U6(2) tower
FiniteSimpleGroupsLean4Web/                standalone single-file versions
scripts/build_<g>.py                       certificate generators (untrusted)
scripts/check_<g>.sh                       verification drivers
docs/architecture.md                       how the proofs work
```

Some stabilizer layers live inside their parent: `PSL(3,4)` in `M22/L34/`,
`PSU(3,3)` in `J2/U33/`, `PSL(2,11)` in `J1/L211/`, `PSU(4,3)` in `McL/U43/`,
and `Sp(4,4)` in the `He/S0*` modules.

`FiniteSimpleGroups/Sporadic/<G>/README.md` records the generators,
certificate policy, and external-data provenance for each group.
[`docs/architecture.md`](docs/architecture.md) explains how the orders and
simplicity proofs are actually built, and records the verification runs.

## Lean4Web

Standalone single-file versions, outside the Lake build — each is
self-contained, including any layers it depends on:

[M11](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM11Lean4Web.lean) ·
[M12](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM12Lean4Web.lean) ·
[M22](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM22Lean4Web.lean) ·
[M23](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM23Lean4Web.lean) ·
[M24](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FM24Lean4Web.lean) ·
[HS](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FHSLean4Web.lean) ·
[J2](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FJ2Lean4Web.lean) ·
[J1](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FJ1Lean4Web.lean) ·
[McL](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FMcLLean4Web.lean) ·
[Co3](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FCo3Lean4Web.lean) ·
[Suz](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FSuzLean4Web.lean) ·
[G2(4)](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ffinite-simple-groups-lean%2Fmain%2FFiniteSimpleGroupsLean4Web%2FG24Lean4Web.lean)

The larger files may exceed the Lean4Web server's time limits — the
authoritative check is `lake build`.

## AI Usage Disclosure

* `M11`: developed with assistance from OpenAI Codex (GPT-5.5, xhigh reasoning) and ChatGPT 5.5 Pro.
* `M12`, `M22`, `M23`, `M24`, `HS`, `J2`, `J1`, `McL`, `He`, `PSL(3,4)`, `PSU(3,3)`, `PSL(2,11)`, `PSU(4,3)`, and `Sp(4,4)`: developed with assistance from Claude Code (Fable 5, 1M context, high reasoning).
* The J1 memory-sharding, sequential verification driver, and trust-audit
  refactor were developed with OpenAI Codex.

## License

Apache License 2.0 — see [LICENSE](LICENSE).

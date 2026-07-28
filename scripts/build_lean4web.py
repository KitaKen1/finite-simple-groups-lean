#!/usr/bin/env python3
"""Assemble the standalone Lean4Web single-file versions.

Each Lean4Web file is the concatenation of the library source files in
dependency order, with the per-file copyright headers and in-repo imports
stripped, and the union of the Mathlib imports hoisted to the top — the
same format as the existing `M22Lean4Web.lean`.
"""

import re
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SRC = REPO / "FiniteSimpleGroups" / "Sporadic"
OUT = REPO / "FiniteSimpleGroupsLean4Web"
J1_GRAPH_SHARD_PATHS = sorted(
    (SRC / "J1" / "Certificates" / "GraphShards").glob("Shard*.lean"),
    key=lambda path: int(path.stem[5:]),
)
J1_GRAPH_SHARDS = [
    str(path.relative_to(SRC)) for path in J1_GRAPH_SHARD_PATHS
]


def shard_list(*parts):
    paths = sorted(
        (SRC.joinpath(*parts)).glob("Shard*.lean"),
        key=lambda path: int(path.stem[5:]),
    )
    return [str(path.relative_to(SRC)) for path in paths]

M22_MODULES = [
    "M22/Basic.lean",
    "M22/Permutations.lean",
    "M22/GeneratedSubgroup.lean",
    "M22/Certificates/Words.lean",
    "M22/Certificates/SteinerSystem.lean",
    "M22/Certificates/StabilizerChain.lean",
    "M22/Certificates/ChainOrbits.lean",
    "M22/Certificates/FinalStabilizer.lean",
    "M22/Certificates/LastPoint.lean",
    "M22/Cardinality.lean",
    "M22/L34/Basic.lean",
    "M22/L34/Words.lean",
    "M22/L34/Transitivity.lean",
    "M22/L34/Elations.lean",
    "M22/L34/Cardinality.lean",
    "M22/L34/Simplicity.lean",
    "M22/PointStabilizer21.lean",
    "M22/Simplicity.lean",
    "M22/Statement.lean",
]

M23_MODULES = [
    "M23/Basic.lean",
    "M23/Permutations.lean",
    "M23/GeneratedSubgroup.lean",
    "M23/Certificates/Words.lean",
    "M23/Certificates/SteinerSystem.lean",
    "M23/Certificates/StabilizerChain.lean",
    "M23/Certificates/ChainOrbits.lean",
    "M23/Certificates/FinalStabilizer.lean",
    "M23/Cardinality.lean",
    "M23/PointStabilizer22.lean",
    "M23/Simplicity.lean",
    "M23/Statement.lean",
]

HS_MODULES = [
    "HS/Basic.lean",
    "HS/Permutations.lean",
    "HS/GeneratedSubgroup.lean",
    "HS/Certificates/Words.lean",
    "HS/Certificates/Graph.lean",
    "HS/Certificates/StabilizerChain.lean",
    "HS/Certificates/ChainOrbits.lean",
    "HS/Certificates/FinalStabilizer.lean",
    "HS/Cardinality.lean",
    "HS/BlockPermHom.lean",
    "HS/PointStabilizer.lean",
    "HS/Simplicity.lean",
    "HS/Statement.lean",
]

J2_MODULES = [
    "HS/Basic.lean",
    "J2/U33/Basic.lean",
    "J2/U33/Words.lean",
    "J2/U33/Transitivity.lean",
    "J2/U33/Transvections.lean",
    "J2/U33/Cardinality.lean",
    "J2/U33/Simplicity.lean",
    "J2/Permutations.lean",
    "J2/GeneratedSubgroup.lean",
    "J2/Certificates/Words.lean",
    "J2/Certificates/Graph.lean",
    "J2/Certificates/StabilizerChain.lean",
    "J2/Certificates/ChainOrbits.lean",
    "J2/Certificates/FinalStabilizer.lean",
    "J2/Cardinality.lean",
    "J2/Certificates/Families.lean",
    "J2/FamilyHom.lean",
    "J2/PointStabilizer.lean",
    "J2/Simplicity.lean",
    "J2/Statement.lean",
]

J1_MODULES = [
    "J1/Basic.lean",
    "J1/L211/Basic.lean",
    "J1/L211/Words.lean",
    "J1/L211/Transitivity.lean",
    "J1/L211/Unipotents.lean",
    "J1/L211/Cardinality.lean",
    "J1/L211/Simplicity.lean",
    "J1/Permutations.lean",
    "J1/GeneratedSubgroup.lean",
    "J1/Certificates/Words.lean",
    "J1/Certificates/GraphData.lean",
    *J1_GRAPH_SHARDS,
    "J1/Certificates/Graph.lean",
    "J1/Certificates/StabilizerChain.lean",
    "J1/Certificates/ChainOrbits.lean",
    "J1/Certificates/FinalStabilizer.lean",
    "J1/Certificates/Families.lean",
    "J1/FamilyHom.lean",
    "J1/Cardinality.lean",
    "J1/PointStabilizer.lean",
    "J1/Simplicity.lean",
    "J1/Statement.lean",
]

M24_MODULES = [
    "M24/Basic.lean",
    "M24/Permutations.lean",
    "M24/GeneratedSubgroup.lean",
    "M24/Certificates/Words.lean",
    "M24/Certificates/SteinerSystem.lean",
    "M24/Certificates/StabilizerChain.lean",
    "M24/Certificates/ChainOrbits.lean",
    "M24/Certificates/FinalStabilizer.lean",
    "M24/Cardinality.lean",
    "M24/PointStabilizer23.lean",
    "M24/Simplicity.lean",
    "M24/Statement.lean",
]


def chunk_list(*parts):
    paths = sorted(
        (SRC.joinpath(*parts)).glob("Chunk*.lean"),
        key=lambda path: int(path.stem[5:]),
    )
    return [str(path.relative_to(SRC)) for path in paths]


def co3_modules():
    return [
        "Co3/Permutations.lean",
        "Co3/DescData.lean",
        *shard_list("Co3", "DescShards"),
        "Co3/GraphPres.lean",
        "Co3/GeneratedSubgroup.lean",
        "Co3/Words.lean",
        *chunk_list("Co3", "TailChunks"),
        "Co3/TailCert.lean",
        "Co3/Residual.lean",
        "Co3/Restrict.lean",
        "Co3/ChainOrbits.lean",
        "Co3/Cardinality.lean",
        "Co3/Simplicity.lean",
        "Co3/Statement.lean",
    ]


def mcl_modules():
    return [
        "McL/U43/Basic.lean",
        "McL/U43/Words.lean",
        "McL/U43/GQData.lean",
        *shard_list("McL", "U43", "GQShards"),
        "McL/U43/GQGraph.lean",
        "McL/U43/Transitivity.lean",
        "McL/U43/TransvData.lean",
        "McL/U43/TransvDataI.lean",
        "McL/U43/TransvDataB.lean",
        "McL/U43/TransvTables.lean",
        "McL/U43/TransvCertsA.lean",
        "McL/U43/TransvCertsB.lean",
        *shard_list("McL", "U43", "TransvShards"),
        "McL/U43/TransvAssembly.lean",
        "McL/U43/Cardinality.lean",
        "McL/U43/Simplicity.lean",
        "McL/Permutations.lean",
        "McL/GeneratedSubgroup.lean",
        "McL/Certificates/Words.lean",
        "McL/Certificates/Families.lean",
        *shard_list("McL", "Certificates", "FamilyIdxShards"),
        "McL/Certificates/FamilyIdx.lean",
        "McL/Certificates/GraphRows.lean",
        "McL/Certificates/GraphNodupA.lean",
        "McL/Certificates/GraphNodupB.lean",
        "McL/Certificates/GraphData.lean",
        *shard_list("McL", "Certificates", "GraphShards"),
        "McL/Certificates/Graph.lean",
        "McL/Certificates/StabilizerChain.lean",
        "McL/Certificates/ChainOrbits.lean",
        "McL/Certificates/EdgeParityData.lean",
        *shard_list("McL", "Certificates", "EdgeShards"),
        "McL/Certificates/EdgeCounts.lean",
        "McL/Certificates/SignPowFour.lean",
        "McL/Certificates/EdgeAction.lean",
        "McL/Certificates/FinalStabilizer.lean",
        "McL/FamilyHomDefs.lean",
        *shard_list("McL", "FamilyHomShards"),
        "McL/FamilyHom.lean",
        "McL/Cardinality.lean",
        "McL/PointStabilizer.lean",
        "McL/Simplicity.lean",
        "McL/Statement.lean",
    ]


def strip_module(path):
    """Return (mathlib_imports, body) of a library file."""
    text = (SRC / path).read_text()
    # drop the leading copyright block comment
    m = re.match(r"/-\n.*?-/\n", text, re.S)
    if m and "Copyright" in m.group(0):
        text = text[m.end():]
    imports = re.findall(r"^import (Mathlib\.[^\s]+)$", text, re.M)
    body = re.sub(r"^import [^\n]+\n", "", text, flags=re.M)
    return imports, body.strip("\n")


def assemble(modules, description, prints, outname):
    imports = []
    parts = []
    for mod in modules:
        mod_imports, body = strip_module(mod)
        for imp in mod_imports:
            if imp not in imports:
                imports.append(imp)
        banner = ("/-\n"
                  + "-" * 70 + "\n"
                  + f"Source: FiniteSimpleGroups/Sporadic/{mod}\n"
                  + "-" * 70 + "\n-/")
        parts.append(banner + "\n" + body)
    header = f"""/-
Lean4Web complete single-file version of the FiniteSimpleGroups {description}

Paste this whole file into a Lean4Web environment with mathlib.

AI usage: Developed with assistance from Claude Code (Fable 5, 1M context, high reasoning).

The final `#print axioms` commands should not show `sorryAx`.
Standard mathlib/classical axioms such as `propext`, `Classical.choice`,
and `Quot.sound` may appear.
-/

"""
    header += "\n".join(f"import {imp}" for imp in imports) + "\n\n"
    tail = "\n\n" + "\n".join(f"#print axioms {p}" for p in prints) + "\n"
    (OUT / outname).write_text(header + "\n\n".join(parts) + tail)
    print("wrote", OUT / outname)


def g24_modules():
    ghat_shards = sorted(
        (SRC / "G24" / "GhatPres").glob("Shard*.lean"),
        key=lambda path: int(path.stem[5:]),
    )
    graph_shards = sorted(
        (SRC / "G24" / "GraphShards").glob("Shard*.lean"),
        key=lambda path: int(path.stem[5:]),
    )
    return [
        "McL/Certificates/SignPowFour.lean",
        "G24/Permutations.lean",
        "G24/GraphRows.lean",
        "G24/GraphNodupA.lean",
        "G24/GraphNodupB.lean",
        "G24/GraphData.lean",
        *[str(s.relative_to(SRC)) for s in graph_shards],
        "G24/Graph.lean",
        "G24/Words.lean",
        "G24/ChainWords.lean",
        "G24/Residual.lean",
        "G24/GeneratedSubgroup.lean",
        "G24/Pins.lean",
        "G24/Bridge.lean",
        "G24/FamData.lean",
        "G24/FamOrder.lean",
        "G24/GhatData.lean",
        "G24/FamTabsA.lean",
        "G24/FamTabsB.lean",
        "G24/FamTabsC.lean",
        "G24/FamTabsD.lean",
        "G24/FamTabsE.lean",
        "G24/FamPerms.lean",
        "G24/FamMapsCore.lean",
        "G24/FamMapsA.lean",
        "G24/FamMapsB.lean",
        "G24/FamMapsC.lean",
        "G24/FamMapsD.lean",
        "G24/FamMapsE.lean",
        "G24/DWord.lean",
        "G24/FamLinked.lean",
        "G24/HJGraph.lean",
        "G24/HJPins.lean",
        "G24/HJTailPerms.lean",
        "G24/HJTail0.lean",
        "G24/HJTail1.lean",
        "G24/HJTail2.lean",
        "G24/HJTail3.lean",
        "G24/HJTail4.lean",
        "G24/HJTail5.lean",
        "G24/HJTail6.lean",
        "G24/HJTail7.lean",
        "G24/HJDead.lean",
        "G24/HJAssembly.lean",
        *[str(s.relative_to(SRC)) for s in ghat_shards],
        "G24/OmegaData.lean",
        "G24/ChainWords315.lean",
        "G24/AutHJ.lean",
        "G24/StabDescent.lean",
        "G24/Cardinality.lean",
        "G24/Simplicity.lean",
        "G24/Statement.lean",
    ]


def main():
    assemble(
        M22_MODULES + M23_MODULES,
        """M23 proof.

It contains the full M22 layer it depends on (including the PSL(3,4)
simplicity proof), the M23 construction, |M23| = 10200960, and
IsSimpleGroup M23.""",
        ["Sporadic.card_M22", "Sporadic.simple_M22",
         "Sporadic.card_M23", "Sporadic.simple_M23"],
        "M23Lean4Web.lean")
    assemble(
        M22_MODULES + M23_MODULES + M24_MODULES,
        """M24 proof.

It contains the full M22 and M23 layers it depends on (including the
PSL(3,4) simplicity proof), the M24 construction, |M24| = 244823040, and
IsSimpleGroup M24.""",
        ["Sporadic.card_M22", "Sporadic.simple_M22",
         "Sporadic.card_M23", "Sporadic.simple_M23",
         "Sporadic.card_M24", "Sporadic.simple_M24"],
        "M24Lean4Web.lean")
    assemble(
        M22_MODULES + HS_MODULES,
        """HS (Higman-Sims) proof.

It contains the full M22 layer it depends on (including the PSL(3,4)
simplicity proof), the Higman-Sims graph construction, |HS| = 44352000,
and IsSimpleGroup HS.""",
        ["Sporadic.card_M22", "Sporadic.simple_M22",
         "Sporadic.card_HS", "Sporadic.simple_HS"],
        "HSLean4Web.lean")
    assemble(
        J2_MODULES,
        """J2 (Hall-Janko) proof.

It is self-contained (J2 does not depend on the Mathieu layers): the
PSU(3,3) layer with its Iwasawa-style simplicity proof, the Hall-Janko
graph construction, |J2| = 604800, |U3(3)| = 6048, IsSimpleGroup U33,
and IsSimpleGroup J2.""",
        ["Sporadic.card_U33", "Sporadic.simple_U33",
         "Sporadic.card_J2", "Sporadic.simple_J2"],
        "J2Lean4Web.lean")
    if not all((SRC / m).exists() for m in J1_MODULES):
        print("skipping J1Lean4Web.lean (J1 sources incomplete)")
        return
    assemble(
        J1_MODULES,
        """J1 (Janko) proof.

It is self-contained (J1 does not depend on the Mathieu layers): the
PSL(2,11) layer with its Iwasawa-style simplicity proof, the Livingstone
graph construction, |J1| = 175560, |L2(11)| = 660, IsSimpleGroup L211,
and IsSimpleGroup J1.""",
        ["Sporadic.card_L211", "Sporadic.simple_L211",
         "Sporadic.card_J1", "Sporadic.simple_J1"],
        "J1Lean4Web.lean")
    mcl = mcl_modules()
    if not all((SRC / m).exists() for m in mcl):
        print("skipping McLLean4Web.lean (McL sources incomplete)")
        return
    assemble(
        mcl,
        """McL (McLaughlin) proof.

It is self-contained (McL does not depend on the Mathieu layers): the
PSU(4,3) layer with its rank-3 Iwasawa-style simplicity proof, the
McLaughlin graph construction on 112 lines + 162 hemisystems + *, the
edge-parity certificate that cuts Aut = McL:2 down to McL,
|McL| = 898128000, |U4(3)| = 3265920, IsSimpleGroup U43, and
IsSimpleGroup McL.""",
        ["Sporadic.card_U43", "Sporadic.simple_U43",
         "Sporadic.card_McL", "Sporadic.simple_McL"],
        "McLLean4Web.lean")
    co3 = mcl + co3_modules()
    if not all((SRC / m).exists() for m in co3):
        print("skipping Co3Lean4Web.lean (Co3 sources incomplete)")
        return
    assemble(
        co3,
        """Co3 (third Conway group) proof.

It contains the full McL and PSU(4,3) layers it depends on, the
two-graph construction over the McLaughlin graph on 276 points, the
descendant-graph certificates, the 1027-letter outer-completion word,
|Co3| = 495766656000, and IsSimpleGroup Co3.""",
        ["Sporadic.card_U43", "Sporadic.simple_U43",
         "Sporadic.card_McL", "Sporadic.simple_McL",
         "Sporadic.card_Co3", "Sporadic.simple_Co3"],
        "Co3Lean4Web.lean")
    g24 = g24_modules()
    if not all((SRC / m).exists() for m in g24):
        print("skipping G24Lean4Web.lean (G24 sources incomplete)")
        return
    assemble(
        J2_MODULES + g24,
        """G2(4) (exceptional group of Lie type) proof.

It contains the full J2 and PSU(3,3) layers it depends on, the
416-point rank-3 graph construction, the 1365 long-root subgroup
family with its bitmask membership certificates and sign separation
(the fourth parity mechanism of the project: the outer field
automorphism acts oddly on the family), the Hall-Janko descent
bounding the point stabilizer, |G2(4)| = 251596800, and
IsSimpleGroup G2(4).""",
        ["Sporadic.card_U33", "Sporadic.simple_U33",
         "Sporadic.card_J2", "Sporadic.simple_J2",
         "Sporadic.card_G24", "Sporadic.simple_G24"],
        "G24Lean4Web.lean")
    suz = [
        "Suz/SuzMask.lean",
        *sorted(str(p.relative_to(SRC)) for p in
                (SRC / "Suz" / "Symm").glob("Shard*.lean")),
        "Suz/SymmA.lean",
        "Suz/PermSuza.lean",
        "Suz/PermSuzb.lean",
        "Suz/PermSuzc.lean",
        "Suz/PermSuzd.lean",
        "Suz/PermSuze.lean",
        "Suz/PermSuzf.lean",
        "Suz/MaskCore.lean",
        *sorted(str(p.relative_to(SRC)) for p in
                (SRC / "Suz" / "Transport").glob("*.lean")),
        "Suz/Preserves.lean",
        "Suz/Words.lean",
        "Suz/ChainLevel0.lean",
        "Suz/ChainStab416.lean",
        "Suz/ChainStabFam.lean",
        "Suz/BetaData.lean",
        "Suz/SuzGroup.lean",
        "Suz/SuzDWord.lean",
        "Suz/SuzSign.lean",
        "Suz/SuzResidual.lean",
        "G24/AutG416.lean",
        "Suz/RhoData.lean",
        *sorted(str(p.relative_to(SRC)) for p in
                (SRC / "Suz" / "Bridge416Shards").glob("*.lean")),
        "Suz/Bridge416.lean",
        *sorted(str(p.relative_to(SRC)) for p in
                (SRC / "Suz" / "BetaTransport").glob("*.lean")),
        "Suz/BetaPres.lean",
        "Suz/SuzDescent.lean",
        "Suz/SuzCardinality.lean",
        "Suz/SuzSimplicity.lean",
        "Suz/Statement.lean",
    ]
    if not all((SRC / m).exists() for m in suz):
        print("skipping SuzLean4Web.lean (Suz sources incomplete)")
        return
    assemble(
        J2_MODULES + g24 + suz,
        """Suz (Suzuki sporadic group) proof.

It contains the full J2, PSU(3,3), and G2(4) layers it depends on,
the bitmask Suzuki graph on 1782 points (infinity + the 416-point
G2(4) orbit + the 1365 long-root family), the mask-transport
preservation certificates, the vertex-parity separation (members are
even, the outer witness is odd), |Suz| = 448345497600, and
IsSimpleGroup Suz.""",
        ["Sporadic.card_U33", "Sporadic.simple_U33",
         "Sporadic.card_J2", "Sporadic.simple_J2",
         "Sporadic.card_G24", "Sporadic.simple_G24",
         "Sporadic.card_Suz", "Sporadic.simple_Suz"],
        "SuzLean4Web.lean")


if __name__ == "__main__":
    main()

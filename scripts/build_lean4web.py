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


if __name__ == "__main__":
    main()

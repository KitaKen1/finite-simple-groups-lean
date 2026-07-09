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


if __name__ == "__main__":
    main()

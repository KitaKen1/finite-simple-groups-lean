/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: M11 with OpenAI Codex (GPT-5.5, xhigh reasoning)
and ChatGPT 5.5 Pro; M12, M22, M23, M24, HS, J2, J1, McL, PSL(3,4),
PSU(3,3), PSL(2,11), and PSU(4,3) with Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.M11
import FiniteSimpleGroups.Sporadic.M12
import FiniteSimpleGroups.Sporadic.M22
import FiniteSimpleGroups.Sporadic.M23
import FiniteSimpleGroups.Sporadic.M24
import FiniteSimpleGroups.Sporadic.HS
import FiniteSimpleGroups.Sporadic.J2
import FiniteSimpleGroups.Sporadic.J1
import FiniteSimpleGroups.Sporadic.McL
import FiniteSimpleGroups.Sporadic.Co3
import FiniteSimpleGroups.Sporadic.Co2
import FiniteSimpleGroups.Sporadic.Fi22
import FiniteSimpleGroups.Sporadic.He

/-!
# Finite simple groups

This library collects Lean/mathlib formalizations of concrete finite simple
groups.  It includes Mathieu's sporadic groups `M11`, `M12`, `M22`, `M23`,
`M24`, the Higman-Sims group `HS`, the Janko groups `J2` and `J1`, the
McLaughlin group `McL`, Conway's groups `Co3` and `Co2`, the Fischer group
`Fi22`, and the Held group `He`
(each with order and simplicity statements),
together with the certificate-driven copies of `PSL(3,4)`, `PSU(3,3)`,
`PSL(2,11)`, `PSU(4,3)`, and `Sp(4,4)` used as the point stabilizers of
`M22`, `J2`, `J1`, `McL`, and `He`.  The refactored J1 sources are awaiting
the full clean sequential verification recorded in
`FiniteSimpleGroups/Sporadic/J1/README.md`.
-/

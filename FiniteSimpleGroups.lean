/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: M11 with OpenAI Codex (GPT-5.5, xhigh reasoning)
and ChatGPT 5.5 Pro; M12, M22, M23, M24, and PSL(3,4) with
Claude Code (Fable 5, 1M context, high reasoning).
-/
import FiniteSimpleGroups.Sporadic.M11
import FiniteSimpleGroups.Sporadic.M12
import FiniteSimpleGroups.Sporadic.M22
import FiniteSimpleGroups.Sporadic.M23
import FiniteSimpleGroups.Sporadic.M24

/-!
# Finite simple groups

This library collects Lean/mathlib formalizations of concrete finite simple
groups.  The completed entries are Mathieu's sporadic groups `M11`, `M12`,
`M22`, `M23`, and `M24` (each with its order and simplicity), together with
the certificate-driven copy of `PSL(3,4)` used as the point stabilizer of
`M22`.
-/

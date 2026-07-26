#!/usr/bin/env python3
"""Part 4 of the Co3 generator: the residual (final-stabilizer) tree.

Reuses the McL propagation-tree builder to emit the FOUR-way version:
a degree-275 permutation preserving the McLaughlin neighbour map and
fixing the base pointwise is the identity, the inner involution, or one
of the two outer completions -- with no exclusion hypotheses.  For Co3
the outer completions are genuine members, so this bound is exact and
gives the tail of size 4.

Also emits the restriction glue: a 276-point member of the infinity
stabilizer restricts to a 275-point neighbour-preserving permutation,
and equals the lift of its restriction.
"""

NV = 275


def leaf_ending_4way(perm, ident, t_lift, tau, hname, indent):
    lines = []
    if perm == ident:
        target, wrap = "tailComp0", "exact Or.inl heq"
    elif perm == t_lift:
        target, wrap = "tailComp1", "exact Or.inr (Or.inl heq)"
    elif perm == tau:
        target, wrap = ("McLCertificates.EdgeParity.outerComp0",
                        "exact Or.inr (Or.inr (Or.inl heq))")
    else:
        target, wrap = ("McLCertificates.EdgeParity.outerComp1",
                        "exact Or.inr (Or.inr (Or.inr heq))")
    lines.append(f"{indent}have heq : π = {target} := by")
    lines.append(f"{indent}  apply Equiv.ext")
    lines.append(f"{indent}  intro x")
    lines.append(f"{indent}  fin_cases x")
    for x in range(NV):
        lines.append(f"{indent}  · exact {hname[x][0]}.trans (by decide)")
    lines.append(f"{indent}{wrap}")
    return lines


def render(proof, out):
    for item in proof:
        if isinstance(item, str):
            out.append(item)
        else:
            indent, branches = item
            for b in branches:
                out.append(f"{indent}·")
                sub = []
                render(b, sub)
                out.extend(sub)


def gen_residual(co3dir, header, tree, ident, t_lift, tau, base):
    lemmas, proof0, leaves = tree
    for (perm, proof, indent, hname) in leaves:
        proof.extend(leaf_ending_4way(perm, ident, t_lift, tau, hname,
                                      indent))
    body_lines = []
    render(proof0, body_lines)
    body = "\n".join(body_lines)
    base_hyps = " ".join(f"(h{v} : π {v} = {v})" for v in base)
    text = f"""{header}import FiniteSimpleGroups.Sporadic.McL.Certificates.EdgeParityData

/-!
# The four-way residual certificate

A degree-275 permutation preserving the McLaughlin neighbour map and
fixing the base pointwise is one of exactly four completions: the
identity, the inner involution, or the two outer completions.  In Co3
all four are realized, so the stabilizer-chain tail has size exactly 4.

All propagation steps are Lean-checked `decide` certificates generated
by `scripts/build_co3.py` (tree machinery shared with the McL layer).
-/

namespace Sporadic
namespace Co3Residual

open McLCertificates.Graph

-- The propagation step certificates unfold the 275-entry table.
set_option maxRecDepth 200000
set_option Elab.async false

/-- Residual element 0 (the identity). -/
def tailComp0 : Perm275 :=
  1

/-- Residual element 1 (the inner involution). -/
def tailComp1 : Perm275 :=
  McLCertificates.EdgeParity.tailPerm1

{chr(10).join(lemmas)}
set_option maxHeartbeats 409600000 in
-- The four-leaf forced propagation is elaboration-heavy.
/--
Any degree-275 permutation that preserves the neighbour map and fixes
the base pointwise is one of the four completions.
-/
theorem fixed_base_cases4 (π : Perm275)
    (hpres : PreservesNbrs π)
    {base_hyps} :
    π = tailComp0 ∨ π = tailComp1 ∨
      π = McLCertificates.EdgeParity.outerComp0 ∨
      π = McLCertificates.EdgeParity.outerComp1 := by
{body}

end Co3Residual
end Sporadic
"""
    (co3dir / "Residual.lean").write_text(text)


def gen_restrict(co3dir, header):
    text = f"""{header}import FiniteSimpleGroups.Sporadic.Co3.TailCert
import FiniteSimpleGroups.Sporadic.Co3.Residual

/-!
# Restriction of infinity-fixing members to 275 points

A member of Co3 fixing `inf` preserves the Boolean adjacency (via the
two-graph), hence restricts to a neighbour-preserving permutation of
the McLaughlin graph; the member is the lift of its restriction.  The
residual certificate then pins base-fixing members to the four
completions, whose lifts are `1`, the lifted involution, `tauC`, and
`tauC⁻¹`.
-/

namespace Sporadic
namespace Co3Restrict

open Co3Perm Co3Desc Co3Group Co3Tail McLCertificates.Graph

/-- Members fixing `inf` map the initial segment to itself. -/
theorem below_mem {{g : Equiv.Perm (Fin 276)}} (hfix : g inf = inf)
    (v : Fin 276) (hv : v.val < 275) : (g v).val < 275 := by
  rcases Nat.lt_or_ge (g v).val 275 with h | h
  · exact h
  · exfalso
    have h276 := (g v).isLt
    have hgv : g v = inf := Fin.ext (by
      have : (inf : Fin 276).val = 275 := rfl
      omega)
    have := g.injective (hgv.trans hfix.symm)
    rw [this] at hv
    have : (inf : Fin 276).val = 275 := rfl
    omega

/-- The 275-point restriction of an infinity-fixing permutation. -/
def restr (g : Equiv.Perm (Fin 276)) (hfix : g inf = inf) : Perm275 where
  toFun x := ⟨(g ⟨x.val, by omega⟩).val,
    below_mem hfix ⟨x.val, by omega⟩ x.isLt⟩
  invFun x := ⟨(g⁻¹ ⟨x.val, by omega⟩).val, by
    have hfix' : g⁻¹ inf = inf := (Equiv.symm_apply_eq g).mpr hfix.symm
    exact below_mem hfix' ⟨x.val, by omega⟩ x.isLt⟩
  left_inv x := by
    apply Fin.ext
    show ((g⁻¹ ⟨(g ⟨x.val, _⟩).val, _⟩ : Fin 276)).val = x.val
    have hmk : (⟨(g ⟨x.val, by omega⟩ : Fin 276).val, by
        have := (g ⟨x.val, by omega⟩ : Fin 276).isLt
        omega⟩ : Fin 276) = g ⟨x.val, by omega⟩ := Fin.ext rfl
    rw [hmk]
    simp
  right_inv x := by
    apply Fin.ext
    show ((g ⟨(g⁻¹ ⟨x.val, _⟩).val, _⟩ : Fin 276)).val = x.val
    have hmk : (⟨(g⁻¹ ⟨x.val, by omega⟩ : Fin 276).val, by
        have := (g⁻¹ ⟨x.val, by omega⟩ : Fin 276).isLt
        omega⟩ : Fin 276) = g⁻¹ ⟨x.val, by omega⟩ := Fin.ext rfl
    rw [hmk]
    simp

/-- A member is the lift of its restriction. -/
theorem lift_restr (g : Equiv.Perm (Fin 276)) (hfix : g inf = inf) :
    liftHom (restr g hfix) = g := by
  apply Equiv.ext
  intro v
  by_cases hv : v.val < 275
  · rw [lift_apply_below (restr g hfix) v hv]
    apply Fin.ext
    show ((restr g hfix) ⟨v.val, hv⟩ : Fin 275).val = (g v).val
    show (g ⟨v.val, _⟩ : Fin 276).val = (g v).val
    congr 1
  · have h275 : (inf : Fin 276).val = 275 := rfl
    have hveq : v = inf := Fin.ext (by omega)
    subst hveq
    rw [lift_fixes_inf, hfix]

/-- Restrictions of two-graph preservers preserve the neighbour map. -/
theorem restr_preserves {{g : Equiv.Perm (Fin 276)}}
    (hg : PreservesTwoG g) (hfix : g inf = inf) :
    PreservesNbrs (restr g hfix) := by
  have hadj : ∀ q r : Fin 276, adjB (g q) (g r) = adjB q r := by
    intro q r
    rw [adjB_eq_twoG_inf q r, adjB_eq_twoG_inf (g q) (g r)]
    have h := hg q r inf
    rw [hfix] at h
    exact h
  intro v
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hv6lt : (⟨v.val, by omega⟩ : Fin 276).val < 275 := v.isLt
    have hu6lt : (⟨u.val, by omega⟩ : Fin 276).val < 275 := u.isLt
    have hu' : adjB (⟨v.val, by omega⟩ : Fin 276) ⟨u.val, by omega⟩ =
        true := by
      rw [adjB_below (⟨v.val, by omega⟩ : Fin 276)
        (⟨u.val, by omega⟩ : Fin 276) hv6lt hu6lt]
      simp only [decide_eq_true_eq]
      have hveq : (⟨(⟨v.val, by omega⟩ : Fin 276).val, hv6lt⟩ :
          Fin 275) = v := Fin.ext rfl
      have hueq : (⟨(⟨u.val, by omega⟩ : Fin 276).val, hu6lt⟩ :
          Fin 275) = u := Fin.ext rfl
      rw [hveq, hueq]
      exact mem_nbrs_iff.mp hu
    have himg := hadj (⟨v.val, by omega⟩ : Fin 276) ⟨u.val, by omega⟩
    rw [hu'] at himg
    have hgv : (g (⟨v.val, by omega⟩ : Fin 276)).val < 275 :=
      below_mem hfix (⟨v.val, by omega⟩ : Fin 276) hv6lt
    have hgu : (g (⟨u.val, by omega⟩ : Fin 276)).val < 275 :=
      below_mem hfix (⟨u.val, by omega⟩ : Fin 276) hu6lt
    rw [adjB_below (g (⟨v.val, by omega⟩ : Fin 276))
      (g (⟨u.val, by omega⟩ : Fin 276)) hgv hgu] at himg
    simp only [decide_eq_true_eq] at himg
    apply mem_nbrs_iff.mpr
    have hrv : ((restr g hfix) v : Fin 275) =
        ⟨(g (⟨v.val, by omega⟩ : Fin 276)).val, hgv⟩ := Fin.ext rfl
    have hru : ((restr g hfix) u : Fin 275) =
        ⟨(g (⟨u.val, by omega⟩ : Fin 276)).val, hgu⟩ := Fin.ext rfl
    rw [hrv, hru]
    exact himg
  · rw [Finset.card_image_of_injective _ (restr g hfix).injective]
    rw [nbrs_card_all v, nbrs_card_all ((restr g hfix) v)]

end Co3Restrict
end Sporadic
"""
    (co3dir / "Restrict.lean").write_text(text)

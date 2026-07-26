/-
Copyright (c) 2026 Kenta.
Authors: Kenta
AI usage: Developed with assistance from Claude Code (Fable 5, 1M context,
high reasoning).
-/
import FiniteSimpleGroups.Sporadic.Co3.Restrict
import FiniteSimpleGroups.Sporadic.McL.Certificates.ChainOrbits

/-!
# Orbit equalities for the Co3 stabilizer chain

The chain runs along the base `inf, 274, 0, 1, 6, 4` (the McL base
shifted into `Fin 276` after the new point) with orbit sizes
`276, 275, 112, 30, 54, 9`.  Lower bounds: level 0 uses the fresh
276-point orbit words; levels 1-5 lift the verified McL chain words
through `liftHom`.  Upper bounds: members fixing `inf` restrict to
neighbour-preserving permutations of the McLaughlin graph, so the
verified McL pins (`pin_orb30` etc.) bound each orbit.
-/

-- Membership tests against the 275-entry neighbour table unfold deep.
set_option maxRecDepth 400000

namespace Sporadic
namespace Co3Chain

open Co3Perm Co3Desc Co3Group Co3Tail Co3Restrict
open McLCertificates McLCertificates.Graph McLCertificates.StabilizerChain

/-- The Co3 group as a type. -/
abbrev Co3 : Type := Co3Subgroup

/-- The base points inside `Fin 276`. -/
abbrev i274 : Fin 276 := ⟨274, by omega⟩
abbrev i0 : Fin 276 := ⟨0, by omega⟩
abbrev i1 : Fin 276 := ⟨1, by omega⟩
abbrev i6 : Fin 276 := ⟨6, by omega⟩
abbrev i4 : Fin 276 := ⟨4, by omega⟩

theorem i274_lt : (i274 : Fin 276).val < 275 := by decide
theorem i0_lt : (i0 : Fin 276).val < 275 := by decide
theorem i1_lt : (i1 : Fin 276).val < 275 := by decide
theorem i6_lt : (i6 : Fin 276).val < 275 := by decide
theorem i4_lt : (i4 : Fin 276).val < 275 := by decide

/-! ## Bridges between 275-point and 276-point values -/

theorem lift_fix_point (p : Perm275) {v : Fin 276} (hv : v.val < 275)
    (h : p ⟨v.val, hv⟩ = ⟨v.val, hv⟩) : liftHom p v = v := by
  rw [lift_apply_below p v hv]
  apply Fin.ext
  show (p ⟨v.val, hv⟩).val = v.val
  rw [h]

theorem lift_map_point (p : Perm275) {v w : Fin 276} (hv : v.val < 275)
    (hw : w.val < 275) (h : p ⟨v.val, hv⟩ = ⟨w.val, hw⟩) :
    liftHom p v = w := by
  rw [lift_apply_below p v hv]
  apply Fin.ext
  show (p ⟨v.val, hv⟩).val = w.val
  rw [h]

theorem restr_fix {g : Equiv.Perm (Fin 276)} (hfix : g inf = inf)
    {v : Fin 276} (hv : v.val < 275) (h : g v = v) :
    restr g hfix ⟨v.val, hv⟩ = ⟨v.val, hv⟩ := by
  apply Fin.ext
  show (g ⟨(⟨v.val, hv⟩ : Fin 275).val, _⟩ : Fin 276).val = v.val
  have hveq : (⟨(⟨v.val, hv⟩ : Fin 275).val, by omega⟩ : Fin 276) = v :=
    Fin.ext rfl
  rw [hveq, h]

theorem restr_val {g : Equiv.Perm (Fin 276)} (hfix : g inf = inf)
    {v : Fin 276} (hv : v.val < 275) :
    (g v).val = (restr g hfix ⟨v.val, hv⟩).val := by
  show (g v).val = (g ⟨(⟨v.val, hv⟩ : Fin 275).val, _⟩ : Fin 276).val
  have hveq : (⟨(⟨v.val, hv⟩ : Fin 275).val, by omega⟩ : Fin 276) = v :=
    Fin.ext rfl
  rw [hveq]

set_option maxHeartbeats 25600000 in
-- 276-point identification of the lift with its table; kernel-checked.
/-- The lifted outer completion is the `tauC` table. -/
theorem lift_outer0 : liftHom McLCertificates.EdgeParity.outerComp0 = tauC := by
  apply Equiv.ext
  intro v
  by_cases hv : v.val < 275
  · rw [lift_apply_below _ v hv]
    revert hv
    revert v
    decide +kernel
  · have h275 : (inf : Fin 276).val = 275 := rfl
    have hveq : v = inf := Fin.ext (by omega)
    subst hveq
    rw [lift_fixes_inf]
    decide

/-- The lifted inner involution equals `tauC * tauC`. -/
theorem lift_tail_eq : liftHom McLCertificates.EdgeParity.tailPerm1 =
    tauC * tauC := by
  rw [← lift_outer0, ← map_mul]
  congr 1
  exact McLCertificates.EdgeParity.outerComp0_sq.symm

/-- The lifted inner involution lies in Co3. -/
theorem lift_tail_mem :
    liftHom McLCertificates.EdgeParity.tailPerm1 ∈ Co3Subgroup := by
  rw [lift_tail_eq]
  exact Subgroup.mul_mem _ tauC_mem tauC_mem

theorem tauC_inv_mem : tauC⁻¹ ∈ Co3Subgroup :=
  Subgroup.inv_mem _ tauC_mem

/-! ## Level 0: the orbit of `inf` is everything -/

/-- A word as a Co3 element. -/
def wordEl (w : Co3Words.Word) : Co3 :=
  ⟨Co3Words.Word.eval w, Co3Words.Word.eval_mem w⟩

theorem orbit_inf_eq_univ :
    MulAction.orbit Co3 (inf : Fin 276) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    refine ⟨wordEl (Co3Words.orbitInfWord x), ?_⟩
    simpa [wordEl, Subgroup.smul_def, Equiv.Perm.smul_def] using
      Co3Words.orbitInfWord_maps_all x

theorem orbit_inf_ncard :
    (MulAction.orbit Co3 (inf : Fin 276)).ncard = 276 := by
  rw [orbit_inf_eq_univ, Set.ncard_univ]
  simp

/-! ## The lifted stabilizer elements -/

/-- Lift an McL word evaluation into Co3. -/
def liftEl (w : Word) : Co3 :=
  ⟨liftHom (Word.eval w), lift_mem (Word.eval_mem_McLSubgroup w)⟩

theorem liftEl_fixes_inf (w : Word) : (liftEl w).1 inf = inf :=
  lift_fixes_inf (Word.eval w)

/-! ## Level 1: the stabilizer of `inf` moving `274` over the segment -/

abbrev CStab1 : Type :=
  MulAction.stabilizer Co3 (inf : Fin 276)

/-- The below-275 segment of `Fin 276`. -/
def belowSet : Finset (Fin 276) :=
  Finset.univ.filter (fun v => v.val < 275)

theorem belowSet_card : belowSet.card = 275 := by
  decide

def stab1Element (x : Fin 275) : CStab1 :=
  ⟨liftEl (levelOneWord x), by
    rw [MulAction.mem_stabilizer_iff]
    exact liftEl_fixes_inf (levelOneWord x)⟩

theorem stab1_orbit_eq :
    MulAction.orbit CStab1 (i274 : Fin 276) = ↑belowSet := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfix : g.1.1 inf = inf := by
      have h := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1 i274 = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hx : (g.1.1 i274).val < 275 := below_mem hfix i274 i274_lt
    rw [hmap] at hx
    simp [belowSet, hx]
  · intro hx
    have hx' : x.val < 275 := by
      simpa [belowSet] using hx
    refine ⟨stab1Element ⟨x.val, hx'⟩, ?_⟩
    show (stab1Element ⟨x.val, hx'⟩).1.1 i274 = x
    show (liftEl (levelOneWord ⟨x.val, hx'⟩)).1 i274 = x
    apply lift_map_point _ i274_lt hx'
    have h274 : (⟨(i274 : Fin 276).val, i274_lt⟩ : Fin 275) =
        (274 : Fin 275) := rfl
    rw [h274]
    exact levelOneWord_maps_star_all ⟨x.val, hx'⟩

theorem stab1_orbit_ncard :
    (MulAction.orbit CStab1 (i274 : Fin 276)).ncard = 275 := by
  rw [stab1_orbit_eq, Set.ncard_coe_finset, belowSet_card]

/-! ## The under-permutation of a tower element, and its restriction -/

/-- Push a 275-point set up to `Fin 276`. -/
def upSet (s : Finset (Fin 275)) : Finset (Fin 276) :=
  s.image (fun x => (⟨x.val, by omega⟩ : Fin 276))

theorem upSet_card (s : Finset (Fin 275)) : (upSet s).card = s.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  have h := congrArg Fin.val hab
  dsimp only at h
  exact Fin.ext h

theorem mem_upSet {s : Finset (Fin 275)} {v : Fin 276} :
    v ∈ upSet s ↔ ∃ hv : v.val < 275, (⟨v.val, hv⟩ : Fin 275) ∈ s := by
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a.isLt, by simpa using ha⟩
  · rintro ⟨hv, hmem⟩
    exact Finset.mem_image.mpr ⟨⟨v.val, hv⟩, hmem, Fin.ext rfl⟩

/-! ## Level 2: the stabilizer of `inf, 274` moving `0` over the lines -/

abbrev CStab2 : Type :=
  MulAction.stabilizer CStab1 (i274 : Fin 276)

def stab2Element (x : Fin 275) (hx : x ∈ nbrs 274) : CStab2 :=
  ⟨⟨liftEl (levelTwoWord x), by
      rw [MulAction.mem_stabilizer_iff]
      exact liftEl_fixes_inf (levelTwoWord x)⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (liftEl (levelTwoWord x)).1 i274 = i274
    apply lift_fix_point _ i274_lt
    have h274 : (⟨(i274 : Fin 276).val, i274_lt⟩ : Fin 275) =
        (274 : Fin 275) := rfl
    rw [h274]
    exact levelTwoWord_fixes_star_all x hx⟩

theorem stab2_orbit_eq :
    MulAction.orbit CStab2 (i0 : Fin 276) = ↑(upSet (nbrs 274)) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfixInf : g.1.1.1 inf = inf := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix274 : g.1.1.1 i274 = i274 := by
      have h := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1 i0 = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs (restr g.1.1.1 hfixInf) :=
      restr_preserves (co3_preserves_twoG g.1.1.1 g.1.1.2) hfixInf
    have hfix274' : restr g.1.1.1 hfixInf (274 : Fin 275) =
        (274 : Fin 275) := restr_fix hfixInf i274_lt hfix274
    have hval : (g.1.1.1 i0).val =
        (restr g.1.1.1 hfixInf ⟨(i0 : Fin 276).val, i0_lt⟩).val :=
      restr_val hfixInf i0_lt
    have hmem : restr g.1.1.1 hfixInf (0 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map _ hpres hfix274' (by decide)
    apply Finset.mem_coe.mpr
    apply mem_upSet.mpr
    have hlt : (g.1.1.1 i0).val < 275 := below_mem hfixInf i0 i0_lt
    rw [hmap] at hlt hval
    refine ⟨hlt, ?_⟩
    have hcast : (⟨x.val, hlt⟩ : Fin 275) =
        restr g.1.1.1 hfixInf (0 : Fin 275) := by
      apply Fin.ext
      exact hval
    rw [hcast]
    exact hmem
  · intro hx
    obtain ⟨hlt, hmem⟩ := mem_upSet.mp (Finset.mem_coe.mp hx)
    refine ⟨stab2Element ⟨x.val, hlt⟩ hmem, ?_⟩
    show (liftEl (levelTwoWord ⟨x.val, hlt⟩)).1 i0 = x
    apply lift_map_point _ i0_lt hlt
    have h0 : (⟨(i0 : Fin 276).val, i0_lt⟩ : Fin 275) =
        (0 : Fin 275) := rfl
    rw [h0]
    exact levelTwoWord_maps_0_all ⟨x.val, hlt⟩ hmem

theorem stab2_orbit_ncard :
    (MulAction.orbit CStab2 (i0 : Fin 276)).ncard = 112 := by
  rw [stab2_orbit_eq, Set.ncard_coe_finset, upSet_card,
    nbrs_card_all]

/-! ## Level 3: the stabilizer of `inf, 274, 0` moving `1` -/

abbrev CStab3 : Type :=
  MulAction.stabilizer CStab2 (i0 : Fin 276)

def stab3Element (x : Fin 275) (hx : x ∈ orb30Set) : CStab3 :=
  ⟨⟨⟨liftEl (levelThreeWord x), by
        rw [MulAction.mem_stabilizer_iff]
        exact liftEl_fixes_inf (levelThreeWord x)⟩, by
      rw [MulAction.mem_stabilizer_iff]
      show (liftEl (levelThreeWord x)).1 i274 = i274
      apply lift_fix_point _ i274_lt
      exact (levelThreeWord_fixes_all x hx).1⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (liftEl (levelThreeWord x)).1 i0 = i0
    apply lift_fix_point _ i0_lt
    exact (levelThreeWord_fixes_all x hx).2⟩

theorem stab3_orbit_eq :
    MulAction.orbit CStab3 (i1 : Fin 276) = ↑(upSet orb30Set) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfixInf : g.1.1.1.1 inf = inf := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix274 : g.1.1.1.1 i274 = i274 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1 i0 = i0 := by
      have h := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1 i1 = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs (restr g.1.1.1.1 hfixInf) :=
      restr_preserves (co3_preserves_twoG _ g.1.1.1.2) hfixInf
    have hfix274' : restr g.1.1.1.1 hfixInf (274 : Fin 275) =
        (274 : Fin 275) := restr_fix hfixInf i274_lt hfix274
    have hfix0' : restr g.1.1.1.1 hfixInf (0 : Fin 275) =
        (0 : Fin 275) := restr_fix hfixInf i0_lt hfix0
    have h274m : restr g.1.1.1.1 hfixInf (1 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map _ hpres hfix274' (by decide)
    have h0m : restr g.1.1.1.1 hfixInf (1 : Fin 275) ∈ nbrs 0 :=
      mem_nbrs_map _ hpres hfix0' (by decide)
    have hpin : restr g.1.1.1.1 hfixInf (1 : Fin 275) ∈ orb30Set :=
      pin_orb30 _ h274m h0m
    have hlt : (g.1.1.1.1 i1).val < 275 := below_mem hfixInf i1 i1_lt
    have hval : (g.1.1.1.1 i1).val =
        (restr g.1.1.1.1 hfixInf ⟨(i1 : Fin 276).val, i1_lt⟩).val :=
      restr_val hfixInf i1_lt
    rw [hmap] at hlt hval
    apply Finset.mem_coe.mpr
    apply mem_upSet.mpr
    refine ⟨hlt, ?_⟩
    have hcast : (⟨x.val, hlt⟩ : Fin 275) =
        restr g.1.1.1.1 hfixInf (1 : Fin 275) := Fin.ext hval
    rw [hcast]
    exact hpin
  · intro hx
    obtain ⟨hlt, hmem⟩ := mem_upSet.mp (Finset.mem_coe.mp hx)
    refine ⟨stab3Element ⟨x.val, hlt⟩ hmem, ?_⟩
    show (liftEl (levelThreeWord ⟨x.val, hlt⟩)).1 i1 = x
    apply lift_map_point _ i1_lt hlt
    exact levelThreeWord_maps_all ⟨x.val, hlt⟩ hmem

theorem stab3_orbit_ncard :
    (MulAction.orbit CStab3 (i1 : Fin 276)).ncard = 30 := by
  rw [stab3_orbit_eq, Set.ncard_coe_finset, upSet_card]
  decide

/-! ## Level 4: the stabilizer of `inf, 274, 0, 1` moving `6` -/

abbrev CStab4 : Type :=
  MulAction.stabilizer CStab3 (i1 : Fin 276)

def stab4Element (x : Fin 275) (hx : x ∈ orb54Set) : CStab4 :=
  ⟨⟨⟨⟨liftEl (levelFourWord x), by
          rw [MulAction.mem_stabilizer_iff]
          exact liftEl_fixes_inf (levelFourWord x)⟩, by
        rw [MulAction.mem_stabilizer_iff]
        show (liftEl (levelFourWord x)).1 i274 = i274
        apply lift_fix_point _ i274_lt
        exact (levelFourWord_fixes_all x hx).1⟩, by
      rw [MulAction.mem_stabilizer_iff]
      show (liftEl (levelFourWord x)).1 i0 = i0
      apply lift_fix_point _ i0_lt
      exact (levelFourWord_fixes_all x hx).2.1⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (liftEl (levelFourWord x)).1 i1 = i1
    apply lift_fix_point _ i1_lt
    exact (levelFourWord_fixes_all x hx).2.2⟩

theorem stab4_orbit_eq :
    MulAction.orbit CStab4 (i6 : Fin 276) = ↑(upSet orb54Set) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfixInf : g.1.1.1.1.1 inf = inf := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix274 : g.1.1.1.1.1 i274 = i274 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1.1 i0 = i0 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1.1 i1 = i1 := by
      have h := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1.1 i6 = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs (restr g.1.1.1.1.1 hfixInf) :=
      restr_preserves (co3_preserves_twoG _ g.1.1.1.1.2) hfixInf
    have hfix274' : restr g.1.1.1.1.1 hfixInf (274 : Fin 275) =
        (274 : Fin 275) := restr_fix hfixInf i274_lt hfix274
    have hfix0' : restr g.1.1.1.1.1 hfixInf (0 : Fin 275) =
        (0 : Fin 275) := restr_fix hfixInf i0_lt hfix0
    have hfix1' : restr g.1.1.1.1.1 hfixInf (1 : Fin 275) =
        (1 : Fin 275) := restr_fix hfixInf i1_lt hfix1
    have h274m : restr g.1.1.1.1.1 hfixInf (6 : Fin 275) ∈ nbrs 274 :=
      mem_nbrs_map _ hpres hfix274' (by decide)
    have h0m : restr g.1.1.1.1.1 hfixInf (6 : Fin 275) ∉ nbrs 0 :=
      not_mem_nbrs_map _ hpres hfix0' (by decide)
    have h1m : restr g.1.1.1.1.1 hfixInf (6 : Fin 275) ∉ nbrs 1 :=
      not_mem_nbrs_map _ hpres hfix1' (by decide)
    have hpin : restr g.1.1.1.1.1 hfixInf (6 : Fin 275) ∈ orb54Set :=
      pin_orb54 _ h274m h0m h1m
    have hlt : (g.1.1.1.1.1 i6).val < 275 :=
      below_mem hfixInf i6 i6_lt
    have hval : (g.1.1.1.1.1 i6).val =
        (restr g.1.1.1.1.1 hfixInf
          ⟨(i6 : Fin 276).val, i6_lt⟩).val :=
      restr_val hfixInf i6_lt
    rw [hmap] at hlt hval
    apply Finset.mem_coe.mpr
    apply mem_upSet.mpr
    refine ⟨hlt, ?_⟩
    have hcast : (⟨x.val, hlt⟩ : Fin 275) =
        restr g.1.1.1.1.1 hfixInf (6 : Fin 275) := Fin.ext hval
    rw [hcast]
    exact hpin
  · intro hx
    obtain ⟨hlt, hmem⟩ := mem_upSet.mp (Finset.mem_coe.mp hx)
    refine ⟨stab4Element ⟨x.val, hlt⟩ hmem, ?_⟩
    show (liftEl (levelFourWord ⟨x.val, hlt⟩)).1 i6 = x
    apply lift_map_point _ i6_lt hlt
    exact levelFourWord_maps_all ⟨x.val, hlt⟩ hmem

theorem stab4_orbit_ncard :
    (MulAction.orbit CStab4 (i6 : Fin 276)).ncard = 54 := by
  rw [stab4_orbit_eq, Set.ncard_coe_finset, upSet_card]
  decide

/-! ## Level 5: the stabilizer of `inf, 274, 0, 1, 6` moving `4` -/

abbrev CStab5 : Type :=
  MulAction.stabilizer CStab4 (i6 : Fin 276)

def stab5Element (x : Fin 275) (hx : x ∈ orb9Set) : CStab5 :=
  ⟨⟨⟨⟨⟨liftEl (levelFiveWord x), by
            rw [MulAction.mem_stabilizer_iff]
            exact liftEl_fixes_inf (levelFiveWord x)⟩, by
          rw [MulAction.mem_stabilizer_iff]
          show (liftEl (levelFiveWord x)).1 i274 = i274
          apply lift_fix_point _ i274_lt
          exact (levelFiveWord_fixes_all x hx).1⟩, by
        rw [MulAction.mem_stabilizer_iff]
        show (liftEl (levelFiveWord x)).1 i0 = i0
        apply lift_fix_point _ i0_lt
        exact (levelFiveWord_fixes_all x hx).2.1⟩, by
      rw [MulAction.mem_stabilizer_iff]
      show (liftEl (levelFiveWord x)).1 i1 = i1
      apply lift_fix_point _ i1_lt
      exact (levelFiveWord_fixes_all x hx).2.2.1⟩, by
    rw [MulAction.mem_stabilizer_iff]
    show (liftEl (levelFiveWord x)).1 i6 = i6
    apply lift_fix_point _ i6_lt
    exact (levelFiveWord_fixes_all x hx).2.2.2⟩

theorem stab5_orbit_eq :
    MulAction.orbit CStab5 (i4 : Fin 276) = ↑(upSet orb9Set) := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    have hfixInf : g.1.1.1.1.1.1 inf = inf := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix274 : g.1.1.1.1.1.1 i274 = i274 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix0 : g.1.1.1.1.1.1 i0 = i0 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix1 : g.1.1.1.1.1.1 i1 = i1 := by
      have h := MulAction.mem_stabilizer_iff.mp g.1.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hfix6 : g.1.1.1.1.1.1 i6 = i6 := by
      have h := MulAction.mem_stabilizer_iff.mp g.2
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using h
    have hmap : g.1.1.1.1.1.1 i4 = x := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    have hpres : PreservesNbrs (restr g.1.1.1.1.1.1 hfixInf) :=
      restr_preserves (co3_preserves_twoG _ g.1.1.1.1.1.2) hfixInf
    have hfix274' : restr g.1.1.1.1.1.1 hfixInf (274 : Fin 275) =
        (274 : Fin 275) := restr_fix hfixInf i274_lt hfix274
    have hfix0' : restr g.1.1.1.1.1.1 hfixInf (0 : Fin 275) =
        (0 : Fin 275) := restr_fix hfixInf i0_lt hfix0
    have hfix1' : restr g.1.1.1.1.1.1 hfixInf (1 : Fin 275) =
        (1 : Fin 275) := restr_fix hfixInf i1_lt hfix1
    have hfix6' : restr g.1.1.1.1.1.1 hfixInf (6 : Fin 275) =
        (6 : Fin 275) := restr_fix hfixInf i6_lt hfix6
    have h274m : restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) ∈
        nbrs 274 := mem_nbrs_map _ hpres hfix274' (by decide)
    have h0m : restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) ∈
        nbrs 0 := mem_nbrs_map _ hpres hfix0' (by decide)
    have h1m : restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) ∉
        nbrs 1 := not_mem_nbrs_map _ hpres hfix1' (by decide)
    have h6m : restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) ∈
        nbrs 6 := mem_nbrs_map _ hpres hfix6' (by decide)
    have hpin : restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) ∈
        orb9Set := pin_orb9 _ h274m h0m h6m h1m
    have hlt : (g.1.1.1.1.1.1 i4).val < 275 :=
      below_mem hfixInf i4 i4_lt
    have hval : (g.1.1.1.1.1.1 i4).val =
        (restr g.1.1.1.1.1.1 hfixInf
          ⟨(i4 : Fin 276).val, i4_lt⟩).val :=
      restr_val hfixInf i4_lt
    rw [hmap] at hlt hval
    apply Finset.mem_coe.mpr
    apply mem_upSet.mpr
    refine ⟨hlt, ?_⟩
    have hcast : (⟨x.val, hlt⟩ : Fin 275) =
        restr g.1.1.1.1.1.1 hfixInf (4 : Fin 275) := Fin.ext hval
    rw [hcast]
    exact hpin
  · intro hx
    obtain ⟨hlt, hmem⟩ := mem_upSet.mp (Finset.mem_coe.mp hx)
    refine ⟨stab5Element ⟨x.val, hlt⟩ hmem, ?_⟩
    show (liftEl (levelFiveWord ⟨x.val, hlt⟩)).1 i4 = x
    apply lift_map_point _ i4_lt hlt
    exact levelFiveWord_maps_all ⟨x.val, hlt⟩ hmem

theorem stab5_orbit_ncard :
    (MulAction.orbit CStab5 (i4 : Fin 276)).ncard = 9 := by
  rw [stab5_orbit_eq, Set.ncard_coe_finset, upSet_card]
  decide

end Co3Chain
end Sporadic
